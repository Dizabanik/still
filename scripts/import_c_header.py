#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Generate Whisky bindings for selected C-linkage functions and data records."""
import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from cpp_class_bindings import ClassBindings


IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z_0-9]*")
RESERVED = frozenset("""
    fn let const extern asm mut enum pub match pure struct impl orbit brew sip drip drop
    set batch defer filter dregs press alias grind import sizeof return if else while for
    break continue switch case default in true false void bool char i8 i16 i32 i64 u8 u16
    u32 u64 f16 bf16 f32 f64 float double int str main
""".split())
RECORD_KINDS = {"RecordDecl", "CXXRecordDecl"}
QUALIFIERS = re.compile(r"\b(const|restrict|__restrict|__restrict__)\b")
STD_INTEGER_ALIASES = re.compile(r"std::(u?int(?:8|16|32|64|_least\d+|_fast\d+|ptr|max)_t|size_t|ptrdiff_t)")
CALLBACK = re.compile(r"([^()]+?)\s*\(\s*\*\s*\)\s*\(([^()]*)\)")
RETURNS_CALLBACK = re.compile(r"([^()]+?)\s*\(\s*\*\s*\((.*)\)\s*\)\s*\(([^()]*)\)")
CALLBACK_SCALARS = {"i32", "u32", "i64", "u64", "f32", "f64"}


def clang_call(command, *args, **kwargs):
    result = subprocess.run([*command, *args], text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, timeout=60, **kwargs)
    if result.returncode:
        raise ValueError(result.stderr.strip() or "Clang failed")
    return result.stdout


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


def tag_id(node):
    for child in node.get("inner", []):
        if child.get("kind") == "RecordType":
            return child["decl"]["id"]
        if child.get("kind") in {"ElaboratedType", "TypedefType"}:
            found = tag_id(child)
            if found:
                return found
    return None


class Header:
    def __init__(self, tree, scalars, cplusplus):
        self.scalars = scalars
        self.cplusplus = cplusplus
        self.records = {}
        self.aliases = {}
        self.functions = {}
        self.rendered = {}
        self.names = {}
        declarations = list(self.declarations(tree, not cplusplus))
        complete = {node["id"]: node for node, _ in declarations
                    if node["kind"] in RECORD_KINDS and node.get("completeDefinition")}
        for node, c_linkage in declarations:
            name = node.get("name")
            kind = node["kind"]
            if kind in RECORD_KINDS and name:
                tag = f'{node["tagUsed"]} {name}'
                if node["id"] in complete:
                    self.records[tag] = (node, name)
                elif node.get("tagUsed") == "struct":
                    self.records.setdefault(tag, (node, name))
                else:
                    continue
                self.records.setdefault(name, (node, name))
            elif kind in {"TypedefDecl", "TypeAliasDecl"} and name:
                self.aliases[name] = node["type"]["qualType"]
                record = complete.get(tag_id(node))
                if record:
                    emitted_name = record.get("name") or name
                    self.records[name] = (record, emitted_name)
                    if not record.get("name"):
                        self.records.setdefault(f"struct {name}", (record, emitted_name))
            elif kind == "FunctionDecl" and c_linkage and name:
                self.functions[name] = node

    @staticmethod
    def declarations(tree, c_linkage):
        for node in tree.get("inner", []):
            if node["kind"] == "LinkageSpecDecl":
                yield from Header.declarations(node, node.get("language") == "C")
            elif node["kind"] != "NamespaceDecl" and not node.get("isImplicit"):
                yield node, c_linkage

    def whisky_type(self, spelling, active=(), indirect=False):
        spelling = " ".join(QUALIFIERS.sub("", spelling).split())
        callback = CALLBACK.fullmatch(spelling)
        if callback:
            result = self.whisky_type(callback[1], active)
            parameters = callback[2].strip()
            if not parameters and not self.cplusplus:
                raise ValueError(f"{spelling!r}: expected a callback prototype")
            args = [] if parameters in {"", "void"} else [
                self.whisky_type(parameter, active) for parameter in parameters.split(",")
            ]
            for value in [result, *args]:
                if value not in CALLBACK_SCALARS and not value.endswith("*") and value != "void":
                    raise ValueError(f"{spelling!r}: callback requires C pointers or 32/64-bit C scalars")
            if len(args) > 16 or "void" in args:
                raise ValueError(f"{spelling!r}: unsupported callback parameters")
            return f"callback<{', '.join([result, *args])}>"
        dimensions = re.fullmatch(r"(.+?)\s*((?:\[\d+\])+)", spelling)
        if dimensions:
            prefix = dimensions[2]
            if any(not 0 < int(n) <= 2**31 - 1 for n in re.findall(r"\d+", prefix)):
                raise ValueError(f"unsupported fixed array {spelling!r}")
            return prefix + self.whisky_type(dimensions[1], active)
        if spelling.endswith("*"):
            return self.whisky_type(spelling[:-1].strip(), active, indirect=True) + "*"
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
        try:
            return self.whisky_type(spelling)
        except ValueError:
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
        if not node.get("completeDefinition") and node["tagUsed"] == "struct":
            self.rendered[identity] = (name, f"@c_layout pub struct {name};")
            return name
        if node["tagUsed"] != "struct" or (node["kind"] == "CXXRecordDecl"
                                           and not node.get("definitionData", {}).get("isPOD")):
            raise ValueError(f"{name}: expected a plain C struct or a C++ POD struct")
        packed = False
        fields = []
        for child in node.get("inner", []):
            kind = child["kind"]
            if kind == "PackedAttr":
                packed = True
            elif kind == "FieldDecl":
                if not child.get("name") or child.get("isBitfield") or child.get("inner"):
                    raise ValueError(f"{name}: fields must be named and have ordinary layout")
                field_type = self.spelled_type(child)
                fields.append(f"    pub {field_type} {symbol_name(child['name'])};")
            elif not child.get("isImplicit"):
                raise ValueError(f"{name}: unsupported record declaration {kind}")
        if not fields:
            raise ValueError(f"{name}: empty records cannot be imported")
        attributes = "@c_layout @packed" if packed else "@c_layout"
        declaration = "\n".join([f"{attributes} pub struct {name} {{", *fields, "}"])
        self.rendered[identity] = (name, declaration)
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

    def generate(self, functions, records):
        for name in records:
            record = self.records.get(name)
            if not record:
                if name in self.aliases:
                    self.whisky_type(name, indirect=True)
                    continue
                raise ValueError(f"no record named {name!r}")
            self.whisky_type(name, indirect=True)
        signatures = [self.function(name) for name in dict.fromkeys(functions)]
        declarations = [declaration for _, declaration in self.rendered.values()]
        return "\n\n".join(["// Generated by still-import-header.", *declarations, *signatures]) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("header", type=Path)
    parser.add_argument("-o", "--output", type=Path)
    parser.add_argument("--function", action="append", default=[], metavar="NAME")
    parser.add_argument("--record", action="append", default=[], metavar="NAME")
    parser.add_argument("--class", dest="classes", action="append", default=[], metavar="QUALIFIED[=NAME]")
    outputs = parser.add_mutually_exclusive_group()
    outputs.add_argument("--cpp-object", type=Path, help="compile C++ class adapters to this object")
    outputs.add_argument("--cpp-bitcode", type=Path, help="compile C++ class adapters to LLVM bitcode")
    parser.add_argument("--cpp-errors", choices=("terminate", "result"), default="terminate")
    parser.add_argument("--language", choices=("c", "c++"))
    parser.add_argument("--clang", default=shutil.which("clang-21") or "clang")
    parser.add_argument("-I", action="append", default=[], metavar="DIRECTORY")
    parser.add_argument("-D", action="append", default=[], metavar="NAME[=VALUE]")
    args = parser.parse_args()
    if not (args.function or args.record or args.classes):
        parser.error("select at least one --function, --record or --class")
    language = args.language or ("c++" if args.classes or args.header.suffix in {".hh", ".hpp", ".hxx"} else "c")
    native_output = args.cpp_object or args.cpp_bitcode
    if args.classes and (language != "c++" or not native_output):
        parser.error("--class requires C++ mode and --cpp-object or --cpp-bitcode")
    if native_output and not args.classes:
        parser.error("C++ adapter output requires --class")
    paths = [path.resolve() for path in (args.header, args.output, native_output) if path]
    if len(set(paths)) != len(paths):
        parser.error("input, binding and object paths must be different")
    command = [args.clang, "-x", language, "-std=c++17" if language == "c++" else "-std=c17"]
    command += [f"-I{path}" for path in args.I] + [f"-D{macro}" for macro in args.D]
    try:
        selections = []
        requests = {}
        type_spelling = re.compile(r"[A-Za-z_][A-Za-z_0-9: \t<>,*&+-]*")
        for selection in args.classes:
            qualified, separator, alias = selection.partition("=")
            qualified = qualified.strip().removeprefix("::")
            if not type_spelling.fullmatch(qualified):
                raise ValueError(f"invalid C++ class selection {qualified!r}")
            if "<" in qualified:
                if not separator:
                    raise ValueError("a C++ template instance needs an explicit Whisky name")
                requests[f"wky_native_class_selection_{len(requests)}"] = qualified
            selections.append((qualified,alias if separator else qualified.split("::")[-1]))
        macros = clang_call(command, "-dM", "-E", "-", input="")
        ast_flags = ["-fsyntax-only", "-Xclang", "-ast-dump=json"]
        if requests:
            inspect = "\n".join(f"using {key} = ::{name};\nstatic_assert(sizeof({key}) > 0);"
                                for key, name in requests.items())
            dump = clang_call(command,*ast_flags,"-include",str(args.header.resolve()),"-",input=inspect)
        else:
            dump = clang_call(command,*ast_flags,str(args.header.resolve()))
        tree = json.loads(dump)
        header = Header(tree, scalar_types(macros), language == "c++")
        output = header.generate(args.function, args.record)
        if args.classes:
            if len({qualified for qualified, _ in selections}) != len(selections):
                raise ValueError("select each C++ class type once")
            bindings = ClassBindings(tree, header, symbol_name, args.cpp_errors, requests, selections)
            for qualified, alias in selections:
                bindings.add_class(qualified,alias)
            bindings.validate_producers()
            # Use the same forced include, flags, and language as the AST
            # extraction. The wrappers see the real class definitions.
            with tempfile.TemporaryDirectory(prefix="still-cpp-", dir=native_output.resolve().parent) as tmp:
                obj = Path(tmp) / "classes"
                code = "\n\n".join(bindings.native) + "\n"
                emission = ["-emit-llvm"] if args.cpp_bitcode else []
                clang_call(command, "-include", str(args.header.resolve()), "-O3", "-fPIC",
                           *emission,"-c", "-", "-o", str(obj), input=code)
                obj.replace(native_output)
            output += "\n" + "\n".join(bindings.declarations)
        if args.output:
            args.output.write_text(output, encoding="utf-8")
        else:
            print(output, end="")
    except (OSError, ValueError, subprocess.TimeoutExpired) as error:
        parser.exit(1, f"still-import-header: {error}\n")


if __name__ == "__main__":
    main()
