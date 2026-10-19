#!/usr/bin/env python3
"""Interleaved before/after compiler latency with identical verified artifacts."""
import argparse
import hashlib
import json
from pathlib import Path
import platform
import random
import shutil
import statistics
import tempfile

from bench_memory import ROOT, digest, invoke
from bench_process import run_measured
from bench_tools import CORPUS_VERSION, SEED, artifacts, corpus, verify_build_output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--baseline', required=True)
    parser.add_argument('--candidate', required=True)
    parser.add_argument('--samples', type=int, default=15)
    parser.add_argument('--warmups', type=int, default=3)
    parser.add_argument('--json', type=Path, required=True)
    args = parser.parse_args()
    if args.samples < 3 or args.warmups < 1:
        parser.error('need at least three samples and one warmup')
    compilers = {}
    for role, value in [('baseline', args.baseline), ('candidate', args.candidate)]:
        resolved = shutil.which(value)
        if not resolved:
            parser.error('compiler not found: ' + value)
        compilers[role] = Path(resolved).resolve()
    report = {'compilers': {role: {'path': str(path), 'sha256': digest(path)}
                            for role, path in compilers.items()},
              'platform': platform.platform(), 'machine': platform.machine(),
              'llvm_version': invoke(['llvm-config', '--version'], ROOT).decode().strip(),
              'corpus_version': CORPUS_VERSION, 'samples': args.samples, 'warmups': args.warmups,
              'scope': 'Whole fresh compiler process; build includes optimization, object emission, and linking.',
              'rss_scope': 'Per-child OS wait4 high-water RSS; may include waited-for descendants, not summed simultaneous process memory.',
              'build_provenance': 'Supplied binaries must use matching C compiler, flags, and runtime headers; these cannot be inferred from an executable.',
              'policy': 'Warm filesystem, no cache flushing; randomized task order and alternating compiler order within pairs; validation outside timings; no performance pass/fail threshold.',
              'corpora': [], 'results': []}
    with tempfile.TemporaryDirectory(prefix='still-paired-bench-') as directory:
        root = Path(directory)
        configurations = {}
        for name, count, depth, managed in [('small', 12, 0, False), ('large', 256, 0, False),
                                            ('generic_depth_16', 64, 16, False),
                                            ('managed_declarations', 64, 0, True)]:
            text, expected = corpus(count, depth, managed)
            source = root / f'{name}.wky'
            source.write_text(text)
            work = root / name
            work.mkdir()
            exe = work / 'program'
            verified = []
            for compiler in compilers.values():
                assert not invoke([compiler, '--check', '-O3', source], work)
                formatted = invoke([compiler, '--format', source], work)
                output = invoke([compiler, '-O3', '--emit-hash', source, '-o', exe], work)
                verify_build_output(output, digest(work / 'output.bc'), exe)
                assert invoke([exe, str(SEED)], work) == expected
                verified.append((formatted, artifacts(work)))
            assert verified[0] == verified[1], f'{name}: formatter or emitted artifacts differ'
            configurations[name] = source, work, exe, expected, verified[0]
            report['corpora'].append({'name': name, 'source_sha256': hashlib.sha256(text.encode()).hexdigest(),
                                      'source_bytes': len(text.encode()), 'functions': count,
                                      'generic_depth': depth, 'managed': managed,
                                      'artifact_sha256': verified[0][1]})
        measurements = {(name, phase): {role: [] for role in compilers}
                        for name in configurations for phase in ('check', 'format', 'build')}
        randomizer = random.Random(128071)
        first_order = {key: randomizer.randrange(2) for key in measurements}
        for round_index in range(args.warmups + args.samples):
            tasks = list(measurements)
            randomizer.shuffle(tasks)
            for key in tasks:
                name, phase = key
                source, work, exe, expected, (formatted, fixed_artifacts) = configurations[name]
                roles = list(compilers)
                if (round_index + first_order[key]) % 2:
                    roles.reverse()
                for role in roles:
                    compiler = compilers[role]
                    command = ([compiler, '--format', source] if phase == 'format' else
                               [compiler, '--check', '-O3', source] if phase == 'check' else
                               [compiler, '-O3', '--emit-hash', source, '-o', exe])
                    output, sample = run_measured(command, work)
                    if phase == 'format':
                        assert output == formatted
                    elif phase == 'build':
                        verify_build_output(output, fixed_artifacts['output.bc'], exe)
                        assert artifacts(work) == fixed_artifacts
                        assert invoke([exe, str(SEED)], work) == expected
                    else:
                        assert not output
                    if round_index >= args.warmups:
                        measurements[key][role].append(sample)
        for (name, phase), values in measurements.items():
            record = {'corpus': name, 'phase': phase, 'measurements': {}}
            for role, samples in values.items():
                durations = [sample['elapsed_ms'] for sample in samples]
                median = statistics.median(durations)
                mad = statistics.median(abs(value - median) for value in durations)
                record['measurements'][role] = {'samples': samples, 'median_ms': median, 'mad_ms': mad,
                                                'warnings': [message for condition, message in
                                                             [(median < 50, 'process duration below 50 ms'),
                                                              (mad / median > .05, 'MAD exceeds 5%')]
                                                             if condition]}
            before = record['measurements']['baseline']['median_ms']
            after = record['measurements']['candidate']['median_ms']
            record['candidate_over_baseline'] = after / before
            report['results'].append(record)
            print(f'{name:22} {phase:6} {before:9.3f} -> {after:9.3f} ms  ratio {after/before:.3f}', flush=True)
    args.json.parent.mkdir(parents=True, exist_ok=True)
    args.json.write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    main()
