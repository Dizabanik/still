#!/usr/bin/env python3
"""Check local manual links and Whisky examples. Run from any directory."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / 'docs'
EXAMPLE = re.compile(r'(?:^<!-- (run|reject|fragment)(?:: ([^\n]*?))? -->\n)?'
                     r'^```wky\n(.*?)^```$', re.M | re.S)


@lru_cache(maxsize=None)
def headings(page):
    titles = re.findall(r'^#+ (.+)$', page.read_text(), re.M)
    return {re.sub(r'[^\w -]', '', title.lower()).replace(' ', '-') for title in titles}


def check_links():
    """Follow inline links from the contents, including links in the generated index."""
    pending = [DOCS / 'README.md']
    seen = set()
    errors = []
    while pending:
        page = pending.pop()
        if page in seen:
            continue
        seen.add(page)
        prose = re.sub(r'^```.*?^```$', '', page.read_text(), flags=re.M | re.S)
        for url in re.findall(r'\]\(([^()\s]+)\)', prose):
            if ':' in url:
                continue
            path, _, anchor = url.partition('#')
            dest = (page.parent / path).resolve() if path else page
            if not dest.exists():
                errors.append(f'{page.relative_to(ROOT)} links to missing {url}')
            elif dest.suffix == '.md':
                if anchor and anchor not in headings(dest):
                    errors.append(f'{page.relative_to(ROOT)} links to missing heading {url}')
                if DOCS in dest.parents:
                    pending.append(dest)
    for orphan in sorted(set(DOCS.rglob('*.md')) - seen):
        errors.append(f'Unreachable from the manual index: {orphan.relative_to(ROOT)}')
    if errors:
        raise SystemExit('\n'.join(errors))
    print(f'{len(seen)} manual pages linked')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--still', type=Path, default=ROOT / 'build-cmake' / 'still')
    parser.add_argument('--filter', default='')
    parser.add_argument('--torch', action='store_true', help='include LibTorch programs')
    args = parser.parse_args()
    check_links()
    still = args.still.resolve()
    cases = []
    skipped = 0
    for page in sorted(DOCS.rglob('*.md')):
        if args.filter not in str(page.relative_to(DOCS)):
            continue
        body = page.read_text()
        for match in EXAMPLE.finditer(body):
            mode, expected, code = match.groups()
            if mode == 'fragment' or ('import torch' in code and not args.torch):
                skipped += 1
                continue
            line = body.count('\n', 0, match.start(3)) + 1
            cases.append((f'{page.relative_to(ROOT)}:{line}', mode, expected, code))

    def check(case):
        label, mode, expected, code = case
        with tempfile.TemporaryDirectory(prefix='whisky-doc-') as tmp:
            src = Path(tmp) / 'example.wky'
            exe = Path(tmp) / 'example'
            src.write_text(code)
            flags = ['-o', exe] if mode == 'run' else ['--check']
            try:
                result = subprocess.run([still, '--no-vc-cache', *flags, src],
                                        cwd=tmp, capture_output=True, text=True, timeout=60)
                if mode == 'reject':
                    if result.returncode == 1 and expected and expected in result.stderr:
                        return
                elif not result.returncode:
                    if mode != 'run':
                        return
                    result = subprocess.run([exe], cwd=tmp, capture_output=True, text=True, timeout=60)
                    if result.returncode == 0 and result.stdout == (expected or '').replace('\\n', '\n') + '\n':
                        return
                return f'{label} {mode or "check"} {expected!r}, status {result.returncode}\n{result.stdout}{result.stderr}'
            except subprocess.TimeoutExpired:
                return f'{label} timed out'

    with ThreadPoolExecutor(max_workers=4) as pool:
        failures = [err for err in pool.map(check, cases) if err]
    print(''.join(failures))
    print(f'{len(cases)} examples, {len(failures)} failures, {skipped} skipped')
    raise SystemExit(bool(failures) or not cases)


if __name__ == '__main__':
    main()
