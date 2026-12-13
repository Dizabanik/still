#!/usr/bin/env python3
"""Check arena alignment, zeroing, stable addresses, growth, and overflow."""
from pathlib import Path
import sys
import tempfile

from test_support import invoke

compiler = str(Path(sys.argv[1]).resolve())
with tempfile.TemporaryDirectory(prefix='still-arena-') as work:
    result = invoke([compiler], work)
    assert result.returncode == 0 and result.stdout == b'ok\n' and not result.stderr, result
    result = invoke([compiler, 'overflow'], work)
    assert result.returncode == 1 and not result.stdout, result
    assert result.stderr == b'still: allocation size overflow\n', result
print('Verified compiler arena contracts under ASan/UBSan.')
