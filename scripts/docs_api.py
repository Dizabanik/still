#!/usr/bin/env python3
"""Build the manual's declaration index from the Whisky library sources."""
import argparse
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'docs' / 'api'
GUIDES = {
    'library/allocators': 'alloc.allocator alloc.arena alloc.fmt_alloc alloc.vec_buf core.cursor',
    'library/collections': 'std.vec std.algo std.map std.set std.ordered_map std.ordered_set '
                           'std.collection_key std.collection_index',
    'library/data': 'std.text std.path std.json std.math std.fs std.fs_cap core.numeric core.bits',
    'library/services': 'std.net std.http std.encoding std.log std.os std.random std.time',
    'library/processes': 'std.process',
    'library/streams': 'std.io core.fmt core.mem',
    'sequences/iterators': 'std.iter',
    'tools/testing': 'core.testing',
    'verification/loops': 'core.proof',
    'concurrency/intro': 'std.sync std.thread',
    'concurrency/checks': 'std.atomic std.concurrent',
}
# The library puts declarations on their own lines. Match the signature up
# to the body, preserving contract clauses and attributes on preceding lines.
DECL = re.compile(
    r'^(?P<attrs>(?:[ \t]*@\w+(?:\([^\n)]*\))?\s+)*)[ \t]*'
    r'(?:(?P<func>(?:pub\s+(?:unsafe\s+)?|spec\s+|proof\s+)fn\b[^{};]+)\{'
    r'|(?P<impl>impl\b[^{}]+)\{'
    r'|(?P<type>pub\s+(?:(?:unique|view)\s+)?(?:enum|struct|interface)\b[^{};]+)\{(?P<body>[^{}]*)\}'
    r'|(?P<const>pub\s+const\b[^;]+;))', re.M)


def clean(text):
    return ' '.join(text.split()).replace('( ', '(').replace(' )', ')')


def render(src, name):
    rel = src.relative_to(ROOT).as_posix()
    guide = next((p for p, modules in GUIDES.items() if name in modules.split()), None)
    if name.startswith('collections.'):
        guide = 'library/collections'
    if name.startswith('std.simd.'):
        guide = 'performance/simd'
    if guide is None:
        raise ValueError(f'Choose a guide for {name}')
    lines = [f'# `{name}`', '', f'[Library index](README.md) · [Guide](../{guide}.md) · '
             f'[Source](../../{rel})', '']
    if name == 'core.proof':
        lines += ['These are proof declarations. They have no runtime entry points.', '']
    else:
        lines += [f'`import {name};`', '']
    code = re.sub(r'//[^\n]*', '', src.read_text())
    matches = list(DECL.finditer(code))
    # Fields of a private record aren't part of the module's public API.
    remainder = re.sub(r'^struct\b[^{}]*\{[^{}]*\}', '', DECL.sub('', code), flags=re.M)
    if re.search(r'\bpub\s', remainder):
        raise ValueError(f'Unindexed public declaration in {src}')
    groups = {}
    impl = None
    for m in matches:
        if m['impl']:
            impl = clean(m['impl'])
            continue
        signature = clean(m['attrs'] + (m['type'] or m['func'] or m['const']))
        if m['type']:
            group = 'Types'
            if 'struct ' in signature:
                members = ' '.join(re.findall(r'\bpub\s+[^;]+;', m['body']))
            else:
                members = m['body']
            if members.strip():
                signature += ' { ' + clean(members) + ' }'
        elif m['const']:
            group = 'Constants'
        elif code[code.rfind('\n', 0, m.start('func')) + 1:m.start('func')].startswith((' ', '\t')):
            if not impl:
                raise ValueError(f'Unknown receiver for {signature}')
            group = f'`{impl}`'
        else:
            group = 'Functions'
        number = code.count('\n', 0, m.start()) + 1
        groups.setdefault(group, []).append(f'- [`{signature}`](../../{rel}#L{number})')
    for title, items in groups.items():
        lines.extend([f'## {title}', '', *items, ''])
    return '\n'.join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    pages = {}
    index = ['# Library declarations', '',
             'Choose a module to see the signatures, then follow any declaration to its implementation. '
             'Only public record fields are shown. A type with no listed fields can still own storage.',
             '', 'See [imports and native dependencies](../library/README.md) for how to use these modules. '
             'The compiler also provides [built-ins](../language/builtins.md).', '']
    for group in ('core', 'alloc', 'collections', 'std'):
        index.extend([f'## `{group}`', ''])
        for src in sorted((ROOT / 'lib' / group).rglob('*.wky')):
            name = '.'.join(src.relative_to(ROOT / 'lib').with_suffix('').parts)
            pages[name + '.md'] = render(src, name)
            index.append(f'- [`{name}`]({name}.md)')
        index.append('')
    pages['README.md'] = '\n'.join(index)
    if not args.check:
        OUT.mkdir(exist_ok=True)
    for name, body in pages.items():
        path = OUT / name
        if args.check:
            if not path.exists() or path.read_text() != body:
                raise SystemExit(f'Stale {path}. Run python3 scripts/docs_api.py')
        else:
            path.write_text(body)
    extra = {p.name for p in OUT.glob('*.md')} - pages.keys()
    if extra:
        raise SystemExit(f'Review obsolete API pages: {sorted(extra)}')
    print(f'{len(pages) - 1} modules indexed')


if __name__ == '__main__':
    main()
