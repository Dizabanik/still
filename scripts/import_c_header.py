#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Generate Whisky bindings for selected C-linkage functions and data records."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from cpp_class_bindings import ClassBindings


GENERATOR_VERSION = "3"
IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z_0-9]*")
RESERVED = frozenset("""
    fn let const extern asm mut enum pub match pure struct impl orbit brew sip drip drop
    set batch defer filter dregs press alias grind import sizeof return if else while for
    break continue switch case default in true false void bool char i8 i16 i32 i64 u8 u16
    u32 u64 f16 bf16 f32 f64 float double int str main
""".split())
RECORD_KINDS = {"RecordDecl", "CXXRecordDecl"}
QUALIFIERS = re.compile(r"\b(const|volatile|restrict|__restrict|__restrict__)\b")
STD_INTEGER_ALIASES = re.compile(r"std::(u?int(?:8|16|32|64|_least\d+|_fast\d+|ptr|max)_t|size_t|ptrdiff_t)")
CALLBACK = re.compile(r"([^()]+?)\s*\(\s*\*\s*\)\s*\(([^()]*)\)")
RETURNS_CALLBACK = re.compile(r"([^()]+?)\s*\(\s*\*\s*\((.*)\)\s*\)\s*\(([^()]*)\)")
CALLBACK_SCALARS = {"bool", "char", "i8", "u8", "i16", "u16", "i32", "u32", "i64", "u64", "f32", "f64"}
SAFE_BYTE_INTEGERS = {"bool", "char", "i8", "u8", "i16", "u16", "i32", "u32", "i64", "u64"}
ATTR_BLOCK = re.compile(r"__attribute__\s*\(\(\s*([^)]*)\)\)")
NONDEFAULT_CC = re.compile(
    r"\b(stdcall|fastcall|thiscall|vectorcall|regparm|sysv_abi|ms_abi|"
    r"preserve_most|preserve_all|preserve_none|swiftcall|swiftasynccall|"
    r"aarch64_vector_pcs|aarch64_sve_pcs|intel_ocl_bicc)\b"
)
MS_CC_KEYWORDS = re.compile(r"\b(__stdcall|__fastcall|__thiscall|__vectorcall)\b")
FLEX_ARRAY = re.compile(r"\[\s*\]$")
TYPE_SPEC_RE = re.compile(r"[A-Za-z_][A-Za-z_0-9: \t<>,*&+-]*")
UINT64_MAX = (1 << 64) - 1
SIGN64_BIT = 1 << 63
HALF64_BIT = 1 << 62


def clang_call(command, *args, allow_stderr=False, **kwargs):
    result = subprocess.run([*command, *args], text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, timeout=60, **kwargs)
    if result.returncode:
        raise ValueError(result.stderr.strip() or "Clang failed")
    return result.stdout if not allow_stderr else (result.stdout, result.stderr)


def collect_transitive_headers(command, header_path):
    """Collect the root header and all transitive includes resolved by Clang."""
    stdout = clang_call(command, "-M", "-MT", "wky", str(header_path.resolve()))
    joined = stdout.replace("\\\n", " ")
    _, sep, rhs = joined.partition(":")
    if not sep:
        return [str(header_path.resolve())]
    deps = []
    token = []
    escaped = False
    for ch in rhs:
        if escaped:
            token.append(ch)
            escaped = False
        elif ch == "\\":
            escaped = True
        elif ch.isspace():
            if token:
                deps.append("".join(token))
                token = []
        else:
            token.append(ch)
    if token:
        deps.append("".join(token))
    resolved = []
    seen = set()
    for path_str in [str(header_path.resolve()), *deps]:
        try:
            real = str(Path(path_str).resolve())
        except OSError:
            real = path_str
        if real not in seen:
            seen.add(real)
            resolved.append(real)
    return sorted(resolved)


def compute_cache_key(meta, transitive_headers):
    digest = hashlib.sha256()
    digest.update(json.dumps(meta, sort_keys=True).encode("utf-8"))
    for path_str in transitive_headers:
        digest.update(b"\0")
        digest.update(path_str.encode("utf-8"))
        digest.update(b"\0")
        try:
            digest.update(hashlib.sha256(Path(path_str).read_bytes()).digest())
        except OSError:
            digest.update(b"<missing>")
    return digest.hexdigest()


def clang_metadata(command, header_path, language, args):
    version_out = subprocess.run([command[0], "--version"], text=True, stdout=subprocess.PIPE,
                                 stderr=subprocess.PIPE, timeout=15)
    version = version_out.stdout.splitlines()[0] if version_out.returncode == 0 and version_out.stdout else ""
    triple_out = subprocess.run([*command, "-dumpmachine"], text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, timeout=15)
    triple = triple_out.stdout.strip() if triple_out.returncode == 0 else ""
    return {
        "generator": "still-import-header",
        "generator_version": GENERATOR_VERSION,
        "compiler": command[0],
        "compiler_version": version,
        "target": triple,
        "language": language,
        "standard": "c++17" if language == "c++" else "c17",
        "header": str(header_path.resolve()),
        "include_dirs": [str(Path(path).resolve()) for path in args.I],
        "defines": list(args.D),
        "cpp_errors": args.cpp_errors if args.classes else None,
        "functions": list(args.function),
        "records": list(args.record),
        "enums": list(args.enums),
        "classes": list(args.classes),
    }


def has_nondefault_cc(spelling):
    if MS_CC_KEYWORDS.search(spelling):
        return True
    for match in ATTR_BLOCK.finditer(spelling):
        if NONDEFAULT_CC.search(match[1]):
            return True
    return False


def ast_has_nondefault_cc(node):
    if not isinstance(node, dict):
        return False
    if node.get("kind") == "FunctionProtoType" and node.get("cc") not in (None, "cdecl"):
        return True
    t = node.get("type")
    if isinstance(t, dict):
        for key in ("qualType", "desugaredQualType"):
            if key in t and has_nondefault_cc(t[key]):
                return True
    for child in node.get("inner", []):
        if ast_has_nondefault_cc(child):
            return True
    return False


def symbol_name(name):
    if not IDENTIFIER.fullmatch(name) or name in RESERVED or name.startswith("__wky_"):
        raise ValueError(f"{name!r} cannot be used as a Whisky declaration name")
    return name


def scalar_types(macros):
    sizes = dict(re.findall(r"^#define __SIZEOF_(\w+)__ (\d+)$", macros, re.M))
    result = {"void": "void", "_Bool": "bool", "bool": "bool", "float": "f32", "double": "f64",
              "char": "u8" if "#define __CHAR_UNSIGNED__ " in macros else "i8"}
    for spelling, length in (("char", 1), ("short", int(sizes["SHORT"])),
                             ("int", int(sizes["INT"])), ("long", int(sizes["LONG"])),
                             ("long long", int(sizes["LONG_LONG"]))):
        if length not in (1, 2, 4, 8):
            continue
        result[f"signed {spelling}"] = f"i{length * 8}"
        result[f"unsigned {spelling}"] = f"u{length * 8}"
        if spelling != "char":
            result[spelling] = result[f"signed {spelling}"]
            if spelling != "int":
                result[f"{spelling} int"] = result[spelling]
                result[f"unsigned {spelling} int"] = result[f"unsigned {spelling}"]
                result[f"signed {spelling} int"] = result[spelling]
    return result


def tag_id(node, target_kind="RecordType"):
    for child in node.get("inner", []):
        if child.get("kind") == target_kind:
            return child["decl"]["id"]
        if child.get("kind") in {"ElaboratedType", "TypedefType"}:
            found = tag_id(child, target_kind)
            if found:
                return found
    return None


def parse_record_layouts(text):
    """Parse Clang's -fdump-record-layouts-simple output keyed by C type name."""
    layouts = {}
    current = None
    for line in text.splitlines():
        m_type = re.match(r"^Type:\s+(.+?)\s*$", line)
        if m_type:
            current = {"name": m_type[1], "size_bits": 0, "align_bits": 8, "offsets": [], "bitfields": []}
            layouts[m_type[1]] = current
            continue
        if current is None:
            continue
        m_size = re.match(r"^\s*Size:(\d+)\s*$", line)
        if m_size:
            current["size_bits"] = int(m_size[1])
            continue
        m_align = re.match(r"^\s*Alignment:(\d+)\s*$", line)
        if m_align:
            current["align_bits"] = int(m_align[1])
            continue
        m_offs = re.match(r"^\s*FieldOffsets:\s*\[([^\]]*)\]", line)
        if m_offs:
            items = m_offs[1].strip()
            current["offsets"] = [int(x.strip()) for x in items.split(",") if x.strip()]
            continue
        m_bf = re.search(
            r"<CGBitFieldInfo\s+Offset:(\d+)\s+Size:(\d+)\s+IsSigned:(\d+)\s+StorageSize:(\d+)\s+StorageOffset:(\d+)",
            line,
        )
        if m_bf:
            current["bitfields"].append({
                "offset": int(m_bf[1]),
                "size": int(m_bf[2]),
                "is_signed": int(m_bf[3]) != 0,
                "storage_size": int(m_bf[4]),
                "storage_offset": int(m_bf[5]),
            })
    return layouts


def record_needs_layout_probe(node):
    if node.get("tagUsed") == "union":
        return True
    for child in node.get("inner", []):
        kind = child.get("kind")
        if kind == "AlignedAttr":
            return True
        if kind == "FieldDecl":
            if child.get("isBitfield"):
                return True
            if any(sub.get("kind") == "AlignedAttr" for sub in child.get("inner", [])):
                return True
    return False


def constant_expr_int(node):
    if node.get("kind") == "ConstantExpr" and "value" in node:
        return int(node["value"], 0)
    for child in node.get("inner", []):
        found = constant_expr_int(child)
        if found is not None:
            return found
    return None


def int_literal_for_type(value, wky_type):
    if wky_type == "u64" and value >= (1 << 63):
        return f"(u64)({value - SIGN64_BIT}) + (u64){SIGN64_BIT}"
    return str(value)


def emit_byte_read(offset, byte_count, little_endian):
    terms = []
    for i in range(byte_count):
        shift = (i * 8) if little_endian else ((byte_count - 1 - i) * 8)
        terms.append(f"(((u64)self._storage[{offset + i}]) << {shift})")
    return " | ".join(terms) if terms else "(u64)0"


def emit_byte_write_lines(offset, byte_count, little_endian, expr="raw"):
    lines = []
    for i in range(byte_count):
        shift = (i * 8) if little_endian else ((byte_count - 1 - i) * 8)
        lines.append(f"        self._storage[{offset + i}] = (u8)(({expr} >> {shift}) & (u64)255);")
    return lines


def emit_signed_decode_lines(bits_expr, size, wky_type):
    if size == 1:
        return [f"        return ({bits_expr} != 0) ? ({wky_type})-1 : ({wky_type})0;"]
    sign_bit = 1 << (size - 1)
    if size == 64:
        return [
            f"        if (({bits_expr} & (u64){SIGN64_BIT}) != 0) {{",
            f"            return ({wky_type})(((i64)({bits_expr} - (u64){SIGN64_BIT}) - (i64){HALF64_BIT}) - (i64){HALF64_BIT});",
            "        }",
            f"        return ({wky_type})(i64){bits_expr};",
        ]
    if size == 63:
        return [
            f"        i64 s = (i64){bits_expr};",
            f"        if (({bits_expr} & (u64){sign_bit}) != 0) {{ s = (s - (i64){HALF64_BIT}) - (i64){HALF64_BIT}; }}",
            f"        return ({wky_type})s;",
        ]
    span = 1 << size
    return [
        f"        i64 s = (i64){bits_expr};",
        f"        if (({bits_expr} & (u64){sign_bit}) != 0) {{ s -= (i64){span}; }}",
        f"        return ({wky_type})s;",
    ]


def emit_signed_encode_lines(value_expr, mask):
    mask_expr = f"(u64){UINT64_MAX}" if mask == UINT64_MAX else f"(u64){mask}"
    return [
        f"        i64 s = (i64){value_expr};",
        "        u64 bits = 0;",
        f"        if (s < 0) {{ bits = ((u64)((s + (i64){HALF64_BIT}) + (i64){HALF64_BIT})) + (u64){SIGN64_BIT}; }}",
        "        else { bits = (u64)s; }",
        f"        bits &= {mask_expr};",
    ]


def field_bit_width(field_node):
    for child in field_node.get("inner", []):
        val = constant_expr_int(child)
        if val is not None:
            return val
    return None


def bitfield_methods(name, wky_type, info, little_endian):
    offset = info["offset"]
    size = info["size"]
    is_signed = info["is_signed"]
    storage_size = info["storage_size"]
    storage_offset = info["storage_offset"]
    if size <= 0 or size > 64 or storage_size not in (8, 16, 32, 64):
        raise ValueError(f"bit-field {name!r} uses unsupported width {size} / storage {storage_size}")
    byte_count = storage_size // 8
    mask = (1 << size) - 1
    mask_expr = f"(u64){UINT64_MAX}" if mask == UINT64_MAX else f"(u64){mask}"
    read_expr = emit_byte_read(storage_offset, byte_count, little_endian)
    getter_lines = [
        f"    pub fn {wky_type} get_{name}(self*) {{",
        f"        u64 raw = {read_expr};",
        f"        u64 bits = (raw >> {offset}) & {mask_expr};",
    ]
    if wky_type == "bool":
        getter_lines.append("        return bits != 0;")
    elif is_signed:
        getter_lines.extend(emit_signed_decode_lines("bits", size, wky_type))
    else:
        getter_lines.append(f"        return ({wky_type})bits;")
    getter_lines.append("    }")

    setter_lines = [
        f"    pub fn void set_{name}(self*, {wky_type} value) {{",
        f"        u64 raw = {read_expr};",
    ]
    if wky_type == "bool":
        setter_lines.append(f"        u64 bits = value ? (u64)1 : (u64)0;")
    elif is_signed:
        setter_lines.extend(emit_signed_encode_lines("value", mask))
    else:
        setter_lines.append(f"        u64 bits = ((u64)value) & {mask_expr};")
    if size == 64 and offset == 0:
        setter_lines.append("        raw = bits;")
    else:
        setter_lines.append(f"        raw = (raw & ~({mask_expr} << {offset})) | (bits << {offset});")
    setter_lines.extend(emit_byte_write_lines(storage_offset, byte_count, little_endian))
    setter_lines.append("    }")
    return [*getter_lines, *setter_lines]


def storage_field_methods(name, wky_type, byte_offset, scalar_sizes, little_endian):
    if wky_type in SAFE_BYTE_INTEGERS:
        byte_count = scalar_sizes[wky_type]
        read_expr = emit_byte_read(byte_offset, byte_count, little_endian)
        is_signed = wky_type.startswith("i")
        getter = [
            f"    pub fn {wky_type} get_{name}(self*) {{",
            f"        u64 raw = {read_expr};",
        ]
        if wky_type == "bool":
            getter.append("        return raw != 0;")
        elif is_signed:
            getter.extend(emit_signed_decode_lines("raw", byte_count * 8, wky_type))
        else:
            getter.append(f"        return ({wky_type})raw;")
        getter.append("    }")
        setter = [f"    pub fn void set_{name}(self*, {wky_type} value) {{"]
        if wky_type == "bool":
            setter.append("        u64 raw = value ? (u64)1 : (u64)0;")
        elif is_signed:
            mask = (1 << (byte_count * 8)) - 1
            setter.extend(emit_signed_encode_lines("value", mask))
            setter.append("        u64 raw = bits;")
        else:
            setter.append("        u64 raw = (u64)value;")
        setter.extend(emit_byte_write_lines(byte_offset, byte_count, little_endian))
        setter.append("    }")
        return [*getter, *setter]
    return [
        f"    pub unsafe fn {wky_type} get_{name}(self*) {{",
        f"        return *({wky_type}*)(void*)&self._storage[{byte_offset}];",
        "    }",
        f"    pub unsafe fn void set_{name}(self*, {wky_type} value) {{",
        f"        *({wky_type}*)(void*)&self._storage[{byte_offset}] = value;",
        "    }",
    ]


SCALAR_BYTE_SIZES = {
    "bool": 1, "char": 1, "i8": 1, "u8": 1,
    "i16": 2, "u16": 2, "i32": 4, "u32": 4,
    "i64": 8, "u64": 8,
}


class Header:
    def __init__(self, tree, scalars, cplusplus, command=None, header_path=None, little_endian=True):
        self.scalars = scalars
        self.cplusplus = cplusplus
        self.command = command
        self.header_path = header_path
        self.little_endian = little_endian
        self.records = {}
        self.record_probe_names = {}
        self.enums = {}
        self.enum_probe_names = {}
        self.enum_info_cache = {}
        self.layout_cache = {}
        self.aliases = {}
        self.functions = {}
        self.rendered = {}
        self.rendered_complete = set()
        self.rendered_enums = {}
        self.names = {}
        declarations = list(self.declarations(tree, not cplusplus))
        complete = {node["id"]: node for node, _ in declarations
                    if node["kind"] in RECORD_KINDS and node.get("completeDefinition")}
        complete_enums = {node["id"]: node for node, _ in declarations
                          if node["kind"] == "EnumDecl" and any(
                              c.get("kind") == "EnumConstantDecl" for c in node.get("inner", []))}
        for node, c_linkage in declarations:
            name = node.get("name")
            kind = node["kind"]
            if kind in RECORD_KINDS and name:
                tag = f'{node["tagUsed"]} {name}'
                if node["id"] in complete:
                    self.records[tag] = (node, name)
                elif node.get("tagUsed") in {"struct", "union"}:
                    self.records.setdefault(tag, (node, name))
                else:
                    continue
                self.records.setdefault(name, (node, name))
                self.record_probe_names.setdefault(node["id"], name if cplusplus else tag)
            elif kind == "EnumDecl" and name and node["id"] in complete_enums:
                tag = f"enum {name}"
                self.enums[tag] = (node, name)
                self.enums.setdefault(name, (node, name))
                self.enum_probe_names.setdefault(node["id"], name if cplusplus else tag)
            elif kind in {"TypedefDecl", "TypeAliasDecl"} and name:
                self.aliases[name] = node["type"]["qualType"]
                record = complete.get(tag_id(node, "RecordType"))
                if record:
                    emitted_name = record.get("name") or name
                    self.records[name] = (record, emitted_name)
                    if not record.get("name"):
                        self.records.setdefault(f'{record["tagUsed"]} {name}', (record, emitted_name))
                        self.record_probe_names.setdefault(record["id"], name)
                enum_node = complete_enums.get(tag_id(node, "EnumType"))
                if enum_node:
                    emitted_name = enum_node.get("name") or name
                    self.enums[name] = (enum_node, emitted_name)
                    if not enum_node.get("name"):
                        self.enums.setdefault(f"enum {name}", (enum_node, emitted_name))
                        self.enum_probe_names.setdefault(enum_node["id"], name)
            elif kind == "FunctionDecl" and c_linkage and name:
                self.functions[name] = node

    @staticmethod
    def declarations(tree, c_linkage):
        for node in tree.get("inner", []):
            if node["kind"] == "LinkageSpecDecl":
                yield from Header.declarations(node, node.get("language") == "C")
            elif node["kind"] != "NamespaceDecl" and not node.get("isImplicit"):
                yield node, c_linkage

    def probe_layouts(self, record_nodes):
        needed = []
        for node in record_nodes:
            probe_name = self.record_probe_names.get(node["id"])
            if probe_name and probe_name not in self.layout_cache:
                needed.append(probe_name)
        if not needed or not self.command or not self.header_path:
            return
        lines = [f"{name} __wky_layout_probe_{i};" for i, name in enumerate(dict.fromkeys(needed))]
        stdout = clang_call(
            self.command, "-emit-llvm", "-S", "-Xclang", "-fdump-record-layouts-simple",
            "-include", str(self.header_path.resolve()), "-o", "/dev/null", "-",
            input="\n".join(lines) + "\n",
        )
        self.layout_cache.update(parse_record_layouts(stdout))

    def probe_enums(self, enum_nodes):
        needed = []
        for node in enum_nodes:
            probe_name = self.enum_probe_names.get(node["id"])
            if probe_name and probe_name not in self.enum_info_cache:
                needed.append((probe_name, node))
        if not needed or not self.command or not self.header_path:
            return
        lines = []
        for i, (probe_name, _) in enumerate(needed):
            lines.append(f"typedef char __wky_esize_{i}[sizeof({probe_name})];")
            lines.append(f"enum {{ __wky_esign_{i} = (({probe_name})-1 < 0) ? 1 : 0 }};")
        dump = clang_call(
            self.command, "-fsyntax-only", "-Xclang", "-ast-dump=json",
            "-include", str(self.header_path.resolve()), "-",
            input="\n".join(lines) + "\n",
        )
        probe_tree = json.loads(dump)
        sizes = {}
        signs = {}
        for item in probe_tree.get("inner", []):
            name = item.get("name", "")
            if item.get("kind") == "TypedefDecl" and name.startswith("__wky_esize_"):
                idx = int(name.removeprefix("__wky_esize_"))
                m = re.search(r"\[(\d+)\]", item["type"]["qualType"])
                if m:
                    sizes[idx] = int(m[1])
            elif item.get("kind") == "EnumDecl":
                for c in item.get("inner", []):
                    cname = c.get("name", "")
                    if c.get("kind") == "EnumConstantDecl" and cname.startswith("__wky_esign_"):
                        idx = int(cname.removeprefix("__wky_esign_"))
                        val = constant_expr_int(c)
                        if val is not None:
                            signs[idx] = val != 0
        for i, (probe_name, _) in enumerate(needed):
            if i in sizes and i in signs:
                self.enum_info_cache[probe_name] = (sizes[i], signs[i])

    def render_enum(self, node, name):
        identity = node["id"]
        if identity in self.rendered_enums:
            return self.rendered_enums[identity][0]
        if name in self.names and self.names[name] != identity:
            raise ValueError(f"multiple declarations map to {name!r}")
        symbol_name(name)
        self.names[name] = identity
        fixed = node.get("fixedUnderlyingType")
        if fixed:
            underlying = self.whisky_type(fixed.get("desugaredQualType", fixed["qualType"]))
        else:
            self.probe_enums([node])
            probe_name = self.enum_probe_names.get(identity)
            if probe_name not in self.enum_info_cache:
                raise ValueError(f"enum {name!r}: could not determine target representation")
            size_bytes, is_signed = self.enum_info_cache[probe_name]
            if size_bytes not in (1, 2, 4, 8):
                raise ValueError(f"enum {name!r}: unsupported size {size_bytes}")
            underlying = f"{'i' if is_signed else 'u'}{size_bytes * 8}"
        lines = [f"pub alias {name} = {underlying};"]
        prev = -1
        for child in node.get("inner", []):
            if child.get("kind") != "EnumConstantDecl":
                continue
            cname = child.get("name")
            if not cname:
                continue
            symbol_name(cname)
            val = constant_expr_int(child)
            if val is None:
                val = prev + 1
            prev = val
            lines.append(f"pub const {name} {cname} = {int_literal_for_type(val, underlying)};")
        self.rendered_enums[identity] = (name, "\n".join(lines))
        return name

    def whisky_type(self, spelling, active=(), indirect=False):
        if has_nondefault_cc(spelling):
            raise ValueError(f"{spelling!r}: nondefault calling convention is not supported")
        spelling = " ".join(QUALIFIERS.sub("", spelling).split())
        callback = CALLBACK.fullmatch(spelling)
        if callback:
            result = self.whisky_type(callback[1], active)
            parameters = callback[2].strip()
            if not parameters and not self.cplusplus:
                raise ValueError(f"{spelling!r}: expected a callback prototype")
            if "..." in parameters:
                raise ValueError(f"{spelling!r}: variadic callbacks require a fixed-signature adapter")
            args = [] if parameters in {"", "void"} else [
                self.whisky_type(parameter, active) for parameter in parameters.split(",")
            ]
            for value in [result, *args]:
                if value == "void" or value in CALLBACK_SCALARS or value.endswith("*"):
                    continue
                if value.startswith("callback<") or value in self.rendered_complete:
                    continue
                if value in {ename for ename, _ in self.rendered_enums.values()}:
                    # Enum alias resolves to its underlying integer scalar.
                    continue
                raise ValueError(
                    f"{spelling!r}: callback requires C scalars, C pointers, callbacks or complete @c_layout records"
                )
            if len(args) > 16 or "void" in args:
                raise ValueError(f"{spelling!r}: unsupported callback parameters")
            return f"callback<{', '.join([result, *args])}>"
        if FLEX_ARRAY.search(spelling):
            raise ValueError(f"flexible array type {spelling!r} is not supported")
        dimensions = re.fullmatch(r"(.+?)\s*((?:\[\d+\])+)", spelling)
        if dimensions:
            prefix = dimensions[2]
            if any(not 0 < int(n) <= 2**31 - 1 for n in re.findall(r"\d+", prefix)):
                raise ValueError(f"unsupported fixed array {spelling!r}")
            return prefix + self.whisky_type(dimensions[1], active)
        if spelling.endswith("*"):
            return self.whisky_type(spelling[:-1].strip(), active, indirect=True) + "*"
        if spelling in self.enums:
            enum_node, name = self.enums[spelling]
            return self.render_enum(enum_node, name)
        if spelling in self.records:
            record, name = self.records[spelling]
            canonical = self.records.get(f'{record["tagUsed"]} {record.get("name")}', (record, name))
            if not canonical[0].get("completeDefinition") and not indirect:
                raise ValueError(f"{name}: opaque C struct requires a pointer")
            return self.record(*canonical)
        if spelling in self.scalars:
            return self.scalars[spelling]
        # Standard C++ integer aliases reuse the corresponding C typedefs.
        standard = STD_INTEGER_ALIASES.fullmatch(spelling)
        alias = standard[1] if standard else spelling
        if alias in self.aliases and alias not in active:
            return self.whisky_type(self.aliases[alias], (*active, alias), indirect)
        raise ValueError(f"unsupported C type {spelling!r}")

    def spelled_type(self, node):
        spelling = node["type"]["qualType"]
        if ast_has_nondefault_cc(node):
            raise ValueError(f"{spelling!r}: nondefault calling convention is not supported")
        try:
            return self.whisky_type(spelling)
        except ValueError as err:
            if "nondefault calling convention" in str(err) or "variadic callbacks" in str(err) or "flexible array" in str(err):
                raise
            canonical = node["type"].get("desugaredQualType")
            if canonical and canonical != spelling and "(" not in spelling:
                return self.whisky_type(canonical)
            raise

    def record(self, node, name):
        identity = node["id"]
        if identity in self.rendered:
            return self.rendered[identity][0]
        if name in self.names and self.names[name] != identity:
            raise ValueError(f"multiple records map to {name!r}")
        symbol_name(name)
        self.names[name] = identity
        self.rendered[identity] = (name, None)
        is_union = node["tagUsed"] == "union"
        if not node.get("completeDefinition"):
            if is_union:
                raise ValueError(f"{name}: opaque C union requires a complete definition")
            self.rendered[identity] = (name, f"@c_layout pub struct {name};")
            return name
        if node["tagUsed"] not in {"struct", "union"} or (
            node["kind"] == "CXXRecordDecl" and not node.get("definitionData", {}).get("isPOD")
        ):
            raise ValueError(f"{name}: expected a plain C struct/union or a C++ POD record")
        packed = False
        has_align_attr = False
        has_bitfield = False
        has_field_align = False
        field_nodes = []
        for child in node.get("inner", []):
            kind = child["kind"]
            if kind == "PackedAttr":
                packed = True
            elif kind == "AlignedAttr":
                has_align_attr = True
            elif kind == "FieldDecl":
                if child.get("isBitfield"):
                    has_bitfield = True
                else:
                    if not child.get("name"):
                        raise ValueError(f"{name}: anonymous non-bitfield members are not supported")
                    q = child.get("type", {}).get("qualType", "")
                    dq = child.get("type", {}).get("desugaredQualType", "")
                    if FLEX_ARRAY.search(q.strip()) or FLEX_ARRAY.search(dq.strip()):
                        raise ValueError(f"{name}: flexible array member {child['name']!r} is not supported")
                    for sub in child.get("inner", []):
                        if sub.get("kind") == "AlignedAttr":
                            has_field_align = True
                        elif sub.get("kind") != "WarnUnusedResultAttr":
                            raise ValueError(f"{name}: unsupported attribute {sub['kind']} on field {child['name']!r}")
                field_nodes.append(child)
            elif not child.get("isImplicit"):
                raise ValueError(f"{name}: unsupported record declaration {kind}")
        if not field_nodes:
            raise ValueError(f"{name}: empty records cannot be imported")

        # Validate & render non-bitfield member types before layout generation.
        use_storage = has_bitfield or has_field_align
        if use_storage and is_union:
            raise ValueError(f"{name}: bit-field or field-aligned unions are not supported")

        align_bytes = 0
        layout = None
        if is_union or has_align_attr or use_storage:
            self.probe_layouts([node])
            probe_name = self.record_probe_names.get(identity)
            layout = self.layout_cache.get(probe_name)
            if not layout:
                raise ValueError(f"{name}: could not query Clang target layout for {probe_name!r}")
            align_bytes = layout["align_bits"] // 8

        attrs = ["@c_layout"]
        if is_union:
            attrs.append("@c_union")
        if packed:
            attrs.append("@packed")
        if align_bytes > 1 and (has_align_attr or use_storage):
            attrs.append(f"@align({align_bytes})")

        if use_storage:
            size_bytes = layout["size_bits"] // 8
            if size_bytes <= 0:
                raise ValueError(f"{name}: empty storage layout")
            if len(layout["offsets"]) != len(field_nodes):
                raise ValueError(f"{name}: field offset count mismatch from Clang")
            bf_index = 0
            methods = []
            used_methods = set()
            for fidx, child in enumerate(field_nodes):
                fname = child.get("name")
                if child.get("isBitfield"):
                    width = field_bit_width(child)
                    if width is None or width < 0:
                        raise ValueError(f"{name}: could not evaluate bit-field width")
                    if width == 0:
                        continue
                    if bf_index >= len(layout["bitfields"]):
                        raise ValueError(f"{name}: bit-field layout mismatch from Clang")
                    info = layout["bitfields"][bf_index]
                    bf_index += 1
                    if not fname:
                        continue
                    safe_name = symbol_name(fname)
                    ft = self.spelled_type(child)
                    if f"get_{safe_name}" in used_methods or f"set_{safe_name}" in used_methods:
                        raise ValueError(f"{name}: duplicate accessor name for field {safe_name!r}")
                    used_methods.update((f"get_{safe_name}", f"set_{safe_name}"))
                    methods.extend(bitfield_methods(safe_name, ft, info, self.little_endian))
                else:
                    safe_name = symbol_name(fname)
                    ft = self.spelled_type(child)
                    byte_off = layout["offsets"][fidx] // 8
                    if f"get_{safe_name}" in used_methods or f"set_{safe_name}" in used_methods:
                        raise ValueError(f"{name}: duplicate accessor name for field {safe_name!r}")
                    used_methods.update((f"get_{safe_name}", f"set_{safe_name}"))
                    methods.extend(storage_field_methods(safe_name, ft, byte_off, SCALAR_BYTE_SIZES, self.little_endian))
            parts = [
                f"{' '.join(attrs)} pub struct {name} {{",
                f"    pub [{size_bytes}]u8 _storage;",
                "}",
            ]
            if methods:
                parts.extend([f"impl {name} {{", *methods, "}"])
            declaration = "\n".join(parts)
            self.rendered[identity] = (name, declaration)
            self.rendered_complete.add(name)
            return name

        fields = []
        methods = []
        for child in field_nodes:
            fname = symbol_name(child["name"])
            field_type = self.spelled_type(child)
            fields.append(f"    pub {field_type} {fname};")
            if is_union:
                methods.append(f"    pub unsafe fn {field_type} get_{fname}(self*) {{ return self.{fname}; }}")
                methods.append(f"    pub unsafe fn void set_{fname}(self*, {field_type} value) {{ self.{fname} = value; }}")
        parts = [f"{' '.join(attrs)} pub struct {name} {{", *fields, "}"]
        if is_union and methods:
            parts.extend([f"impl {name} {{", *methods, "}"])
        declaration = "\n".join(parts)
        self.rendered[identity] = (name, declaration)
        self.rendered_complete.add(name)
        return name

    def function(self, name):
        symbol_name(name)
        if name not in self.functions:
            raise ValueError(f"no global C-linkage function named {name!r}")
        node = self.functions[name]
        if node.get("storageClass") == "static" or node.get("inline") or node.get("variadic"):
            raise ValueError(f"{name}: expected a fixed-signature external function")
        if any(child["kind"].endswith("Attr") for child in node.get("inner", [])):
            raise ValueError(f"{name}: function attributes require a manual binding")
        if ast_has_nondefault_cc(node):
            raise ValueError(f"{name}: nondefault calling convention is not supported")
        signature = node["type"]["qualType"]
        # Clang supplies each parameter as a separate ParmVarDecl. Its display
        # spelling can contain nested declarators for function pointer parameters.
        returned_callback = RETURNS_CALLBACK.fullmatch(signature)
        if returned_callback:
            result = self.whisky_type(f"{returned_callback[1]} (*)({returned_callback[3]})")
            formals = returned_callback[2]
        else:
            prototype = re.fullmatch(r"([^()]+?)\s*\((.*)\)(?: noexcept)?", signature)
            if not prototype:
                raise ValueError(f"{name}: expected an explicit C function prototype")
            result = self.whisky_type(prototype[1])
            formals = prototype[2]
        if not self.cplusplus and not formals:
            raise ValueError(f"{name}: expected an explicit C function prototype")
        parameters = [child for child in node.get("inner", []) if child["kind"] == "ParmVarDecl"]
        labels = {p["name"] for p in parameters if p.get("name")}
        arguments = []
        for i, parameter in enumerate(parameters):
            if any(child["kind"].endswith("Attr") for child in parameter.get("inner", [])):
                raise ValueError(f"{name}: parameter attributes require a manual binding")
            label = parameter.get("name")
            if not label or label in RESERVED:
                label = f"arg{i}"
                while label in labels:
                    label += "_"
                labels.add(label)
            arguments.append(f"{self.spelled_type(parameter)} {symbol_name(label)}")
        return f'extern "c" @c_abi fn {result} {name}({", ".join(arguments)});'

    def generate(self, functions, records, enums=()):
        for name in enums:
            enum_entry = self.enums.get(name)
            if not enum_entry:
                raise ValueError(f"no enum named {name!r}")
            self.render_enum(*enum_entry)
        for name in records:
            record = self.records.get(name)
            if not record:
                if name in self.aliases:
                    self.whisky_type(name, indirect=True)
                    continue
                raise ValueError(f"no record named {name!r}")
            self.whisky_type(name, indirect=True)
        signatures = [self.function(name) for name in dict.fromkeys(functions)]
        enum_decls = [declaration for _, declaration in self.rendered_enums.values()]
        declarations = [declaration for _, declaration in self.rendered.values()]
        return "\n\n".join(["// Generated by still-import-header.", *enum_decls, *declarations, *signatures]) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("header", type=Path)
    parser.add_argument("-o", "--output", type=Path)
    parser.add_argument("--function", action="append", default=[], metavar="NAME")
    parser.add_argument("--record", action="append", default=[], metavar="NAME")
    parser.add_argument("--enum", dest="enums", action="append", default=[], metavar="NAME")
    parser.add_argument("--class", dest="classes", action="append", default=[], metavar="QUALIFIED[=NAME]")
    parser.add_argument("--cpp-member", dest="cpp_members", action="append", default=[], metavar="CLASS::TEMPLATE<ARGS>[=NAME]")
    parser.add_argument("--cpp-function", dest="cpp_functions", action="append", default=[], metavar="QUALIFIED[=NAME]")
    parser.add_argument("--metadata", type=Path, help="write JSON build metadata describing toolchain and options")
    parser.add_argument("--cache-dir", type=Path, help="cache generated bindings and adapters keyed by transitive includes")
    outputs = parser.add_mutually_exclusive_group()
    outputs.add_argument("--cpp-object", type=Path, help="compile C++ class adapters to this object")
    outputs.add_argument("--cpp-bitcode", type=Path, help="compile C++ class adapters to LLVM bitcode")
    parser.add_argument("--cpp-errors", choices=("terminate", "result"), default="terminate")
    parser.add_argument("--language", choices=("c", "c++"))
    parser.add_argument("--clang", default=shutil.which("clang-21") or "clang")
    parser.add_argument("-I", action="append", default=[], metavar="DIRECTORY")
    parser.add_argument("-D", action="append", default=[], metavar="NAME[=VALUE]")
    args = parser.parse_args()
    if not (args.function or args.record or args.enums or args.classes or args.cpp_functions):
        parser.error("select at least one --function, --record, --enum, --class or --cpp-function")
    need_cpp_adapters = bool(args.classes or args.cpp_functions)
    language = args.language or ("c++" if need_cpp_adapters or args.header.suffix in {".hh", ".hpp", ".hxx"} else "c")
    native_output = args.cpp_object or args.cpp_bitcode
    if need_cpp_adapters and (language != "c++" or not native_output):
        parser.error("--class and --cpp-function require C++ mode and --cpp-object or --cpp-bitcode")
    if native_output and not need_cpp_adapters:
        parser.error("C++ adapter output requires --class or --cpp-function")
    paths = [path.resolve() for path in (args.header, args.output, native_output, args.metadata) if path]
    if len(set(paths)) != len(paths):
        parser.error("input, binding, object and metadata paths must be different")
    command = [args.clang, "-x", language, "-std=c++17" if language == "c++" else "-std=c17"]
    command += [f"-I{path}" for path in args.I] + [f"-D{macro}" for macro in args.D]
    try:
        cache_entry = None
        cache_key = None
        transitive_headers = None
        meta = None
        if args.cache_dir or args.metadata:
            transitive_headers = collect_transitive_headers(command, args.header)
            meta = clang_metadata(command, args.header, language, args)
            meta["cpp_members"] = list(args.cpp_members)
            meta["cpp_functions"] = list(args.cpp_functions)
            meta["transitive_headers"] = transitive_headers
            cache_key = compute_cache_key(meta, transitive_headers)
            meta["cache_key"] = cache_key
        if args.cache_dir:
            cache_entry = args.cache_dir.resolve() / cache_key
            cached_wky = cache_entry / "binding.wky"
            cached_native = cache_entry / ("native.bc" if args.cpp_bitcode else "native.o")
            if cached_wky.is_file() and (not native_output or cached_native.is_file()):
                if native_output:
                    shutil.copy2(cached_native, native_output)
                if args.metadata:
                    meta["cache_hit"] = True
                    args.metadata.write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
                cached_text = cached_wky.read_text(encoding="utf-8")
                if args.output:
                    args.output.write_text(cached_text, encoding="utf-8")
                else:
                    print(cached_text, end="")
                return
        selections = []
        requests = {}
        for selection in args.classes:
            qualified, separator, alias = selection.partition("=")
            qualified = qualified.strip().removeprefix("::")
            if not TYPE_SPEC_RE.fullmatch(qualified):
                raise ValueError(f"invalid C++ class selection {qualified!r}")
            if "<" in qualified:
                if not separator:
                    raise ValueError("a C++ template instance needs an explicit Whisky name")
                requests[f"wky_native_class_selection_{len(requests)}"] = qualified
            selections.append((qualified, alias if separator else qualified.split("::")[-1]))
        cpp_member_selections = []
        for selection in args.cpp_members:
            qualified, separator, alias = selection.partition("=")
            qualified = qualified.strip().removeprefix("::")
            if not TYPE_SPEC_RE.fullmatch(qualified) or "::" not in qualified:
                raise ValueError(f"invalid C++ template member selection {qualified!r}")
            if "<" in qualified and not separator:
                raise ValueError("a C++ template member needs an explicit Whisky name")
            cpp_member_selections.append((qualified, alias if separator else qualified.split("::")[-1]))
        cpp_fn_selections = []
        for selection in args.cpp_functions:
            qualified, separator, alias = selection.partition("=")
            qualified = qualified.strip().removeprefix("::")
            if not TYPE_SPEC_RE.fullmatch(qualified):
                raise ValueError(f"invalid C++ function selection {qualified!r}")
            if "<" in qualified and not separator:
                raise ValueError("a C++ template function needs an explicit Whisky name")
            cpp_fn_selections.append((qualified, alias if separator else qualified.split("::")[-1]))
        macros = clang_call(command, "-dM", "-E", "-", input="")
        little_endian = "__BYTE_ORDER__ __ORDER_BIG_ENDIAN__" not in macros
        ast_flags = ["-fsyntax-only", "-Xclang", "-ast-dump=json"]
        if requests:
            inspect = "\n".join(f"using {key} = ::{name};\nstatic_assert(sizeof({key}) > 0);"
                                for key, name in requests.items())
            dump = clang_call(command, *ast_flags, "-include", str(args.header.resolve()), "-", input=inspect)
        else:
            dump = clang_call(command, *ast_flags, str(args.header.resolve()))
        tree = json.loads(dump)
        header = Header(tree, scalar_types(macros), language == "c++",
                        command=command, header_path=args.header, little_endian=little_endian)
        output = header.generate(args.function, args.record, args.enums)
        if need_cpp_adapters:
            if len({qualified for qualified, _ in selections}) != len(selections):
                raise ValueError("select each C++ class type once")
            bindings = ClassBindings(tree, header, symbol_name, args.cpp_errors, requests, selections,
                                     command=command, header_path=args.header,
                                     member_selections=cpp_member_selections,
                                     fn_selections=cpp_fn_selections)
            for qualified, alias in selections:
                bindings.add_class(qualified, alias)
            for qualified, alias in cpp_fn_selections:
                bindings.add_free_function(qualified, alias)
            bindings.validate_producers()
            # Use the same forced include, flags, and language as the AST
            # extraction. The wrappers see the real class definitions.
            with tempfile.TemporaryDirectory(prefix="still-cpp-", dir=native_output.resolve().parent) as tmp:
                obj = Path(tmp) / "classes"
                code = "\n\n".join(bindings.native) + "\n"
                emission = ["-emit-llvm"] if args.cpp_bitcode else []
                clang_call(command, "-include", str(args.header.resolve()), "-O3", "-fPIC",
                           *emission, "-c", "-", "-o", str(obj), input=code)
                obj.replace(native_output)
            output += "\n" + "\n".join(bindings.declarations)
        if cache_entry:
            cache_entry.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.TemporaryDirectory(prefix="still-cache-", dir=cache_entry.parent) as ctmp:
                staging = Path(ctmp) / "entry"
                staging.mkdir()
                (staging / "binding.wky").write_text(output, encoding="utf-8")
                if native_output:
                    shutil.copy2(native_output, staging / ("native.bc" if args.cpp_bitcode else "native.o"))
                if meta is not None:
                    (staging / "metadata.json").write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
                try:
                    if not cache_entry.exists():
                        staging.rename(cache_entry)
                except OSError:
                    # Another parallel build populated the identical content-addressed entry.
                    pass
        if args.metadata:
            meta["cache_hit"] = False
            args.metadata.write_text(json.dumps(meta, indent=2) + "\n", encoding="utf-8")
        if args.output:
            args.output.write_text(output, encoding="utf-8")
        else:
            print(output, end="")
    except (OSError, ValueError, subprocess.TimeoutExpired) as error:
        parser.exit(1, f"still-import-header: {error}\n")


if __name__ == "__main__":
    main()
