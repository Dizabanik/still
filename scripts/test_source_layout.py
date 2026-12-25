#!/usr/bin/env python3
"""Check source-manifest coverage and compiler stage dependency boundaries."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
INCLUDE = re.compile(r'^\s*#\s*include\s*[<"]([^>"]+)[>"]', re.M)


RETIRED_SOURCES = {'src/backend/wky_vcc.c'}


def main():
    sources = [line.strip() for line in (ROOT / 'src/sources.list').read_text().splitlines()
               if line.strip() and not line.lstrip().startswith('#')]
    assert sources == sorted(set(sources)), 'source manifest must be sorted and contain no duplicates'
    assert not (set(sources) & RETIRED_SOURCES), ('retired source must stay excluded from build manifest', set(sources) & RETIRED_SOURCES)
    actual = {str(path.relative_to(ROOT)) for path in (ROOT / 'src').rglob('*.c')
              if 'runtime' not in path.relative_to(ROOT / 'src').parts}
    assert set(sources) == (actual - RETIRED_SOURCES), ('source manifest mismatch', (actual - RETIRED_SOURCES) - set(sources), set(sources) - (actual - RETIRED_SOURCES))
    assert all(Path(name).suffix == '.c' and '..' not in Path(name).parts for name in sources)
    for path in (ROOT / 'src').rglob('*'):
        if path.suffix not in {'.c', '.h'}:
            continue
        for header in INCLUDE.findall(path.read_text()):
            assert not header.endswith('.c'), (path, 'include a header instead of an implementation', header)
            if path.is_relative_to(ROOT / 'src/frontend') or path.is_relative_to(ROOT / 'src/support'):
                assert not header.startswith(('backend/', 'llvm-c/')), (path, 'frontend/support backend dependency', header)
                assert header != 'still/compiler.h', (path, 'frontend/support compiler dependency')
            if path.is_relative_to(ROOT / 'src/runtime'):
                assert not header.startswith(('still/', 'backend/', 'frontend/')), (path, 'runtime compiler dependency', header)
    print(f'Verified {len(sources)} compiler sources and stage dependency boundaries.')


if __name__ == '__main__':
    main()
