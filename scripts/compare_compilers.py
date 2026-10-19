#!/usr/bin/env python3
"""Compare diagnostics and emitted artifacts across two compiler builds.

This supplements the independent runtime/IR contracts in test.py. It is useful
for structural refactors where even a behavior-preserving optimizer change is
unexpected. Both compilers use the same source path, flags, and working directory.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import shutil
import tempfile

from test_support import invoke, load_case

ROOT = Path(__file__).resolve().parents[1]
ARTIFACTS = ('output.ll', 'output.bc', 'output.o')


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compare(task):
    source, spec, optimization, baseline, candidate = task
    record = {'test': str(source.relative_to(ROOT)), 'optimization': optimization}
    with tempfile.TemporaryDirectory(prefix='still-compare-') as directory:
        work = Path(directory)
        snapshots = []
        for compiler in (baseline, candidate):
            # Remove declared outputs between builds to catch missing emission.
            for name in ARTIFACTS:
                (work / name).unlink(missing_ok=True)
            result = invoke([compiler, f'-O{optimization}', *spec['flags'],
                             source, '-c'], work, spec.get('compile_timeout', 60))
            snapshots.append({'status': result.returncode, 'stdout': result.stdout,
                              'stderr': result.stderr,
                              'artifacts': {name: digest(work / name) for name in ARTIFACTS
                                            if (work / name).is_file()}})
        expected_status = 1 if spec['kind'] == 'reject' else 0
        differences = [key for key in snapshots[0] if snapshots[0][key] != snapshots[1][key]]
        if snapshots[0]['status'] != expected_status:
            differences.append('baseline status differs from the test contract')
        if expected_status == 0 and set(snapshots[0]['artifacts']) != set(ARTIFACTS):
            differences.append('baseline is missing a declared artifact')
        record.update(status='FAIL' if differences else 'PASS', differences=differences,
                      baseline_status=snapshots[0]['status'], candidate_status=snapshots[1]['status'],
                      artifacts=snapshots[1]['artifacts'])
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--baseline', required=True)
    parser.add_argument('--candidate', required=True)
    parser.add_argument('--jobs', type=int, default=4)
    parser.add_argument('--filter', default='')
    parser.add_argument('--json', type=Path, required=True)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('--jobs must be positive')
    compilers = []
    for value in (args.baseline, args.candidate):
        path = shutil.which(value)
        if not path:
            parser.error('compiler not found: ' + value)
        compilers.append(Path(path).resolve())
    tasks = []
    for source in sorted((ROOT / 'tests').rglob('*.wky')):
        if 'lib' in source.relative_to(ROOT / 'tests').parts or args.filter not in str(source):
            continue
        spec = load_case(source)
        if spec is None:
            continue
        for optimization in spec['optimizations']:
            tasks.append((source, spec, optimization, *compilers))
    if not tasks:
        parser.error('no test cases selected')
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        results = list(pool.map(compare, tasks))
    counts = dict(Counter(record['status'] for record in results))
    report = {'baseline': str(compilers[0]), 'baseline_sha256': digest(compilers[0]),
              'candidate': str(compilers[1]), 'candidate_sha256': digest(compilers[1]),
              'scope': 'Exact diagnostics, exit status, LLVM IR, bitcode, and object bytes; runtime contracts run separately.',
              'counts': counts, 'results': results}
    args.json.parent.mkdir(parents=True, exist_ok=True)
    args.json.write_text(json.dumps(report, indent=2) + '\n')
    for result in results:
        if result['status'] == 'FAIL':
            print(result['test'], f"O{result['optimization']}", ', '.join(result['differences']))
    print(counts, flush=True)
    return int(bool(counts.get('FAIL')))


if __name__ == '__main__':
    raise SystemExit(main())
