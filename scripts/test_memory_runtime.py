#!/usr/bin/env python3
"""Require a checked abort, never a segmentation fault, for each bad access."""
import argparse
import os
import signal
import subprocess
import sys

p = argparse.ArgumentParser()
p.add_argument('binary')
a = p.parse_args()
cases = {'valid': None, 'value': None, 'tagged': None, 'resource': None,
         'lifecycle_resize': None,
         'resource_stale_address': 'stale reference',
         'resource_pin': 'invalidation during stable',
         'resource_stale_pin': 'stale reference',
         'resource_not_adopted': 'requires an adopted resource',
         'resource_clone': 'cannot clone an opaque resource',
         'resource_drop_reentry': 'reentrant ownership mutation',
         'resource_value_reentry': 'reentrant ownership mutation',
         'resource_store_reentry': 'invalidation during stable',
         'resource_shrink_reentry': 'reentrant ownership mutation',
         'value_drop_pinned': 'invalidation during stable',
         'value_store_pinned': 'invalidation during stable',
         'value_take_pinned': 'invalidation during stable',
         'value_duplicate': 'owner must be moved',
         'value_stale': 'stale reference',
         'nested': None, 'nested_pinned': 'invalidation during stable',
         'nested_replace_pinned': 'invalidation during stable',
         'nested_parent_pinned': 'invalidation during stable',
         'nested_resize_pinned': 'invalidation during stable',
         'nested_cycle': 'ownership cycle', 'nested_remove': 'remove requires an arena',
         'nested_stale': 'stale reference', 'nested_write_stale': 'stale reference',
         'bounds': 'index out of bounds',
         'view_bounds': 'index out of bounds',
         'view_outside': 'managed slot outside reference bounds',
         'view_stale': 'stale reference',
         'overflow': 'index out of bounds', 'negative': 'index out of bounds',
         'slice': 'slice out of bounds', 'pinned': 'invalidation during stable',
         'resize_pinned': 'invalidation during stable', 'resize_stale': 'stale reference',
         'stale': 'stale reference', 'reuse': 'stale reference',
         'arena_pinned': 'arena invalidation', 'region_pinned': 'arena invalidation',
         'stack_views': None,
         'stack_invalidate_pinned': 'invalidation during stable',
         'stack_child_invalidate_pinned': 'invalidation during stable',
         'stack_range_pinned': 'invalidation during stable',
         'stack_overlap_pinned': 'invalidation during stable',
         'stack_subview_oob': 'stack subobject out of bounds',
         'stack_resize': 'operation unavailable for stack reference',
         'stack_clone': 'operation unavailable for stack reference',
         'stack_remove': 'remove requires an arena'}
for name, message in cases.items():
    result = subprocess.run([a.binary, name], capture_output=True, timeout=20,
                            env={**os.environ, 'ASAN_OPTIONS':
                                 f'detect_leaks={int(sys.platform != "darwin")}:abort_on_error=1'})
    if message is None:
        assert result.returncode == 0 and result.stdout == b'memory runtime: verified\n' and not result.stderr, result
    else:
        assert result.returncode == -signal.SIGABRT, (name, result)
        assert result.stderr == f'Whisky memory trap: {message}'.encode() or (
            result.stderr.startswith(b'Whisky memory trap: ') and message.encode() in result.stderr
            and b'Sanitizer' not in result.stderr), (name, result)
    print('PASS', name)
