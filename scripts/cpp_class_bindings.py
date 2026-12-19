# SPDX-License-Identifier: Apache-2.0
"""Generate C++ adapters and Whisky declarations for owning class bindings."""
import hashlib
import json
import re
import subprocess
from dataclasses import dataclass


IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z_0-9]*")
METHOD_TYPE = re.compile(r"(.+?)\s*\([^()]*\)( const)?(?: noexcept)?")
PROMOTED = {"bool": ("int", "i32"), "i8": ("int", "i32"), "u8": ("unsigned int", "u32"),
            "i16": ("int", "i32"), "u16": ("unsigned int", "u32")}
CLASS_REFERENCE = re.compile(r"(const )?([^&]+?)\s*&")


@dataclass(frozen=True)
class Parameter:
    native: str
    whisky: str
    reference: str = ""
    by_value: bool = False
    move_constructible: bool = False
    alias: str = ""
    ref_qualified: str = ""

    def transport(self):
        if self.reference:
            return self.reference + "*", "void*"
        if self.by_value:
            return "void*", "void*"
        return PROMOTED.get(self.whisky, (self.native, self.whisky))

    def argument(self, index):
        if self.reference:
            return f"*a{index}"
        if self.by_value:
            if self.move_constructible:
                return f"std::move(*static_cast<{self.native} *>(a{index}))"
            return f"*static_cast<{self.native} *>(a{index})"
        return f"static_cast<{self.native}>(a{index})"


@dataclass(frozen=True)
class RefReturn:
    qualified: str
    alias: str
    native: str
    is_const: bool

    @property
    def wrapper_name(self):
        return f"Const{self.alias}Ref" if self.is_const else f"{self.alias}Ref"


def qualified_classes(tree, scope=()):
    for node in tree.get("inner", []):
        name = node.get("name")
        if not name or node.get("isImplicit"):
            continue
        path = (*scope, name)
        if node["kind"] == "NamespaceDecl":
            yield from qualified_classes(node, path)
        elif node["kind"] == "CXXRecordDecl" and node.get("completeDefinition"):
            yield "::".join(path), (node, "::" + "::".join(path))


def qualified_functions(tree, scope=()):
    result = {}
    def walk(node, path):
        for child in node.get("inner", []):
            if child.get("isImplicit"):
                continue
            kind = child["kind"]
            if kind == "NamespaceDecl" and child.get("name"):
                walk(child, (*path, child["name"]))
            elif kind == "LinkageSpecDecl":
                walk(child, path)
            elif kind == "FunctionDecl" and child.get("name"):
                key = "::".join((*path, child["name"]))
                result.setdefault(key, []).append(child)
    walk(tree, scope)
    return result


def public_members(record):
    public = record.get("tagUsed") == "struct"
    for node in record.get("inner", []):
        if node["kind"] == "AccessSpecDecl":
            public = node["access"] == "public"
        elif public and not node.get("isImplicit"):
            yield node


def specialized_classes(tree, requests):
    """Resolve the actual record chosen by Clang for each synthetic alias."""
    if not requests:
        return
    records = {}
    aliases = {}
    pending = [tree]
    while pending:
        node = pending.pop()
        kind = node.get("kind")
        if kind in {"ClassTemplateSpecializationDecl", "CXXRecordDecl"} and node.get("completeDefinition"):
            records[node["id"]] = node
        if kind == "TypeAliasDecl" and node.get("name") in requests:
            aliases[node["name"]] = node
        pending.extend(node.get("inner", []))
    for key, qualified in requests.items():
        pending = list(aliases.get(key, {}).get("inner", []))
        while pending:
            node = pending.pop()
            if node.get("kind") == "RecordType" and node.get("decl", {}).get("id") in records:
                yield qualified, (records[node["decl"]["id"]], "::" + qualified)
                break
            pending.extend(node.get("inner", []))


def _constant_expr_int(node):
    if node.get("kind") == "ConstantExpr" and "value" in node:
        return int(node["value"], 0)
    for child in node.get("inner", []):
        found = _constant_expr_int(child)
        if found is not None:
            return found
    return None


def probe_cpp_metadata(command, header_path, selected_qualified, member_requests, fn_requests):
    """Ask Clang for exact copy/move/trivial traits and template member/free signatures."""
    if not (selected_qualified or member_requests or fn_requests) or not command or not header_path:
        return {}, {}, {}
    lines = ["#include <type_traits>"]
    for i, qual in enumerate(selected_qualified):
        lines.append(
            f"enum {{ __wky_tr_copy_{i} = std::is_copy_constructible_v<::{qual}> ? 1 : 0, "
            f"__wky_tr_move_{i} = std::is_move_constructible_v<::{qual}> ? 1 : 0, "
            f"__wky_tr_triv_{i} = std::is_trivially_copyable_v<::{qual}> ? 1 : 0 }};"
        )
    for key, spec in member_requests.items():
        cls, _, member = spec.rpartition("::")
        if "<" in member:
            tname, targs = member.split("<", 1)
            expr = f"&::{cls}::template {tname}<{targs}"
        else:
            expr = f"&::{spec}"
        lines.append(f"constexpr auto {key} = {expr};")
    for key, spec in fn_requests.items():
        lines.append(f"constexpr auto {key} = &::{spec};")
    result = subprocess.run(
        [*command, "-fsyntax-only", "-Xclang", "-ast-dump=json",
         "-include", str(header_path.resolve()), "-"],
        text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=60,
        input="\n".join(lines) + "\n",
    )
    if result.returncode:
        raise ValueError(result.stderr.strip() or "Clang trait/template probe failed")
    probe = json.loads(result.stdout)
    traits = {qual: {"copy": False, "move": False, "trivial": False} for qual in selected_qualified}
    members = {}
    fns = {}
    for item in probe.get("inner", []):
        kind = item.get("kind")
        if kind == "EnumDecl":
            for c in item.get("inner", []):
                if c.get("kind") != "EnumConstantDecl":
                    continue
                cname = c.get("name", "")
                val = _constant_expr_int(c) or 0
                for label, field in (("__wky_tr_copy_", "copy"),
                                     ("__wky_tr_move_", "move"),
                                     ("__wky_tr_triv_", "trivial")):
                    if cname.startswith(label):
                        idx = int(cname.removeprefix(label))
                        traits[selected_qualified[idx]][field] = val != 0
        elif kind == "VarDecl":
            vname = item.get("name", "")
            if vname in member_requests:
                members[vname] = item["type"]
            elif vname in fn_requests:
                fns[vname] = item["type"]
    return traits, members, fns


def parse_member_ptr_type(type_desc):
    """Parse a Clang member-function-pointer or function-pointer type into a FunctionProto-like spelling."""
    qual = type_desc.get("desugaredQualType") or type_desc["qualType"]
    qual = qual.strip()
    m_mem = re.fullmatch(r"(.+?)\s*\(\s*[^()]*::\*\s*(?:const)?\s*\)\s*\((.*)\)( const)?(?: noexcept)?", qual)
    if m_mem:
        ret, params, is_const = m_mem[1].strip(), m_mem[2].strip(), bool(m_mem[3])
        return ret, [p.strip() for p in split_top_level(params) if p.strip()], is_const, False
    m_fn = re.fullmatch(r"(.+?)\s*\(\s*\*\s*(?:const)?\s*\)\s*\((.*)\)(?: noexcept)?", qual)
    if m_fn:
        ret, params = m_fn[1].strip(), m_fn[2].strip()
        return ret, [p.strip() for p in split_top_level(params) if p.strip()], False, True
    raise ValueError(f"unsupported template function signature {qual!r}")


def split_top_level(text):
    parts = []
    depth = 0
    start = 0
    for i, ch in enumerate(text):
        if ch in "<([":
            depth += 1
        elif ch in ">)]":
            depth -= 1
        elif ch == "," and depth == 0:
            parts.append(text[start:i])
            start = i + 1
    parts.append(text[start:])
    return parts


class ClassBindings:
    def __init__(self, tree, header, symbol_name, errors, template_requests, selections,
                 command=None, header_path=None, member_selections=(), fn_selections=()):
        self.classes = dict(qualified_classes(tree))
        self.classes.update(specialized_classes(tree, template_requests))
        self.free_functions = qualified_functions(tree)
        self.header = header
        self.symbol_name = symbol_name
        self.native = ["#include <utility>"]
        self.declarations = []
        self.bound_names = set()
        self.produced_names = set()
        self.selected = dict(selections)
        self.errors = errors
        self.result_types = set()
        self.ref_carrier_types = set()
        self.ref_wrapper_emitted = set()
        self.stale_trap_emitted = False
        self.command = command
        self.header_path = header_path
        self.member_selections = list(member_selections)
        self.fn_selections = list(fn_selections)
        self.member_requests = {}
        self.fn_requests = {}
        for i, (spec, _) in enumerate(self.member_selections):
            self.member_requests[f"__wky_mem_{i}"] = spec
        for i, (spec, _) in enumerate(self.fn_selections):
            if "<" in spec:
                self.fn_requests[f"__wky_fn_{i}"] = spec

        selected_list = [q for q, _ in selections]
        self.traits, self.member_types, self.fn_types = probe_cpp_metadata(
            command, header_path, selected_list, self.member_requests, self.fn_requests
        )
        if errors == "result":
            self.native.append("#include <new>")

        self.epoch_classes = set()
        self.needed_refs = {}  # qualified -> set of is_const (True/False)
        self._prescan_ref_usage()
        if self.epoch_classes:
            self._ensure_stale_trap()

    def _ensure_stale_trap(self):
        if self.stale_trap_emitted:
            return
        self.stale_trap_emitted = True
        self.native.append("#include <cstdio>\n#include <cstdlib>\n#include <memory>")
        self.native.append(
            'extern "C" void wky_cpp_trap_stale(void) noexcept {\n'
            '    std::fputs("Whisky: trap: stale C++ reference\\n", stderr);\n'
            '    std::abort();\n'
            '}'
        )
        self.declarations.append('extern "c" fn void wky_cpp_trap_stale();')

    def _prescan_ref_usage(self):
        for qualified, _ in self.selected.items():
            entry = self.classes.get(qualified)
            if not entry:
                continue
            record, native_type = entry
            members = list(public_members(record))
            for node, declaring_type in self.bindable_members(record, native_type, members):
                if node["kind"] != "CXXMethodDecl" or node.get("explicitlyDeleted"):
                    continue
                sig = METHOD_TYPE.fullmatch(node["type"]["qualType"])
                if not sig:
                    continue
                ref_ret = self.class_reference(sig[1], declaring_type)
                if ref_ret:
                    self.needed_refs.setdefault(ref_ret.qualified, set()).add(ref_ret.is_const)
                    if node.get("storageClass") != "static":
                        self.epoch_classes.add(qualified)
                    for child in node.get("inner", []):
                        if child["kind"] != "ParmVarDecl":
                            continue
                        src = child["type"].get("desugaredQualType", child["type"]["qualType"])
                        pref = CLASS_REFERENCE.fullmatch(src)
                        if pref:
                            sel = self.class_result(pref[2], declaring_type)
                            if sel:
                                self.epoch_classes.add(sel[0].removeprefix("::"))
        for spec, _ in self.fn_selections:
            if "<" in spec:
                continue
            decl_ctx = "::" + spec
            for node in self.free_functions.get(spec, []):
                sig = METHOD_TYPE.fullmatch(node["type"]["qualType"])
                if not sig:
                    continue
                ref_ret = self.class_reference(sig[1], decl_ctx)
                if ref_ret:
                    self.needed_refs.setdefault(ref_ret.qualified, set()).add(ref_ret.is_const)
                    for child in node.get("inner", []):
                        if child["kind"] != "ParmVarDecl":
                            continue
                        src = child["type"].get("desugaredQualType", child["type"]["qualType"])
                        pref = CLASS_REFERENCE.fullmatch(src)
                        if pref:
                            sel = self.class_result(pref[2], decl_ctx)
                            if sel:
                                self.epoch_classes.add(sel[0].removeprefix("::"))
        for i, (spec, _) in enumerate(self.member_selections):
            tinfo = self.member_types.get(f"__wky_mem_{i}")
            if not tinfo:
                continue
            cls, _, _ = spec.rpartition("::")
            ret, params, _, is_static = parse_member_ptr_type(tinfo)
            ref_ret = self.class_reference(ret, "::" + cls)
            if ref_ret:
                self.needed_refs.setdefault(ref_ret.qualified, set()).add(ref_ret.is_const)
                if not is_static:
                    self.epoch_classes.add(cls)
                for p in params:
                    pref = CLASS_REFERENCE.fullmatch(p)
                    if pref:
                        sel = self.class_result(pref[2], "::" + cls)
                        if sel:
                            self.epoch_classes.add(sel[0].removeprefix("::"))
        for i, (spec, _) in enumerate(self.fn_selections):
            if "<" not in spec:
                continue
            tinfo = self.fn_types.get(f"__wky_fn_{i}")
            if not tinfo:
                continue
            ret, params, _, _ = parse_member_ptr_type(tinfo)
            ref_ret = self.class_reference(ret, "::" + spec)
            if ref_ret:
                self.needed_refs.setdefault(ref_ret.qualified, set()).add(ref_ret.is_const)
                for p in params:
                    pref = CLASS_REFERENCE.fullmatch(p)
                    if pref:
                        sel = self.class_result(pref[2], "::" + spec)
                        if sel:
                            self.epoch_classes.add(sel[0].removeprefix("::"))

    def scalar(self, description):
        source = description.get("desugaredQualType", description["qualType"])
        source = " ".join(source.split())
        if source not in self.header.scalars:
            wky = self.header.whisky_type(source)
            if wky not in self.header.scalars.values():
                raise ValueError(f"unsupported C++ ABI type {source!r}")
        else:
            wky = self.header.scalars[source]
        # Clang's canonical scalar spelling preserves the type for overloads
        # such as long and long long which can share a Whisky representation.
        if source not in self.header.scalars and not self.safe_qualified(source):
            raise ValueError(f"unsupported C++ ABI type {source!r}")
        return source, wky

    @staticmethod
    def safe_qualified(name):
        return all(IDENTIFIER.fullmatch(part) for part in name.split("::"))

    def prefix(self, qualified, alias):
        digest = hashlib.sha256(f"{qualified}={alias}:{self.errors}".encode()).hexdigest()[:16]
        return "wky_cpp_" + digest

    def class_result(self, source, declaring_type):
        source = source.strip().removeprefix("::")
        # Clang can print a local leaf or an already qualified type.
        namespace, _, _ = declaring_type.removeprefix("::").rpartition("::")
        qualified = f"{namespace}::{source}" if namespace else source
        if qualified not in self.selected:
            qualified = source
        alias = self.selected.get(qualified)
        if alias is None:
            return None
        destroy = self.prefix(qualified, alias) + "_destroy"
        return "::" + qualified, alias, destroy

    def class_reference(self, source, declaring_type):
        source = " ".join(source.split())
        ref = CLASS_REFERENCE.fullmatch(source)
        if not ref:
            return None
        selected = self.class_result(ref[2], declaring_type)
        if not selected:
            return None
        native, alias, _ = selected
        return RefReturn(native.removeprefix("::"), alias, native, bool(ref[1]))

    def parameter(self, description, declaring_type):
        source = " ".join(description.get("desugaredQualType", description["qualType"]).split())
        ref = CLASS_REFERENCE.fullmatch(source)
        if ref:
            selected = self.class_result(ref[2], declaring_type)
            if selected:
                native, alias, _ = selected
                referent = (ref[1] or "") + native
                return Parameter(referent + "&", alias + "*", reference=referent,
                                 alias=alias, ref_qualified=native.removeprefix("::"))
        by_val = self.class_result(source, declaring_type)
        if by_val:
            native, alias, _ = by_val
            qual = native.removeprefix("::")
            tr = self.traits.get(qual, {"copy": False, "move": False})
            if not tr["move"] and not tr["copy"]:
                raise ValueError(f"parameter type {qual} is neither move- nor copy-constructible")
            return Parameter(native, alias, by_value=True,
                             move_constructible=tr["move"], alias=alias)
        return Parameter(*self.scalar(description))

    def describe(self, node, declaring_type):
        signature = METHOD_TYPE.fullmatch(node["type"]["qualType"])
        if not signature or node.get("explicitlyDeleted") or node.get("variadic"):
            raise ValueError(f"unsupported C++ signature {node['type']['qualType']!r}")
        ref_ret = self.class_reference(signature[1], declaring_type)
        owned = None if ref_ret else self.class_result(signature[1], declaring_type)
        if ref_ret:
            result = (("const " if ref_ret.is_const else "") + ref_ret.native + "&", ref_ret.wrapper_name)
        elif owned:
            result = owned[:2]
        else:
            result = self.scalar({"qualType": signature[1]})
        parameters = [self.parameter(child["type"], declaring_type) for child in node.get("inner", [])
                      if child["kind"] == "ParmVarDecl"]
        return result, parameters, bool(signature[2]), owned, ref_ret

    def _wrap_expr(self, alias, destroy, raw_expr):
        if self.selected_is_epoch(alias):
            return f"wky_wrap_{self._alias_prefix(alias)}({raw_expr})"
        return f"{alias}{{native_object: adopt_resource({raw_expr}, {destroy}_resource)}}"

    def _alias_prefix(self, alias):
        for qual, name in self.selected.items():
            if name == alias:
                return self.prefix(qual, alias)
        raise ValueError(f"unknown alias {alias!r}")

    def selected_is_epoch(self, alias):
        for qual, name in self.selected.items():
            if name == alias:
                return qual in self.epoch_classes
        return False

    def ref_carrier(self, prefix):
        name = f"{prefix}_ref_ret"
        if name not in self.ref_carrier_types:
            self.ref_carrier_types.add(name)
            self.native.append(f"struct {name} {{ void *ptr; int source; }};")
            self.declarations.append(f"@c_layout struct {name} {{ void* ptr; i32 source; }}")
        return name

    def add_class(self, qualified, alias):
        self.symbol_name(alias)
        if qualified not in self.classes:
            raise ValueError(f"no complete C++ class named {qualified!r}")
        if alias in self.bound_names or alias in self.header.names or alias in self.header.functions:
            raise ValueError(f"duplicate Whisky class name {alias!r}")
        self.bound_names.add(alias)
        record, native_type = self.classes[qualified]
        if record.get("definitionData", {}).get("isAbstract"):
            raise ValueError(f"{qualified}: an abstract class cannot be constructed")
        members = list(public_members(record))
        destructors = [item for item in record.get("inner", [])
                       if item["kind"] == "CXXDestructorDecl" and not item.get("isImplicit")]
        if destructors and (destructors[0] not in members or destructors[0].get("explicitlyDeleted")):
            raise ValueError(f"{qualified}: destructor must be public and available")
        prefix = self.prefix(qualified, alias)
        destroy = prefix + "_destroy"
        has_epoch = qualified in self.epoch_classes
        self.native.append(f'extern "C" void {destroy}(void *raw) noexcept {{\n'
                           f'    delete static_cast<{native_type} *>(raw);\n}}')
        declarations = [f'extern "c" fn void {destroy}(void* raw);']
        methods = []
        seen = {}
        if record.get("definitionData", {}).get("defaultCtor", {}).get("needsImplicit"):
            members.insert(0, {"kind": "CXXConstructorDecl", "type": {"qualType": "void ()"}})
        for node, declaring_type in self.bindable_members(record, native_type, members):
            kind = node["kind"]
            if kind not in {"CXXMethodDecl", "CXXConstructorDecl"} or node.get("explicitlyDeleted"):
                continue
            constructor = kind == "CXXConstructorDecl"
            name = "create" if constructor else node["name"]
            if not IDENTIFIER.fullmatch(name):
                continue
            try:
                self.symbol_name(name)
                result, args, is_const, owned, ref_ret = self.describe(node, declaring_type)
            except ValueError as error:
                # Keep the generated bindings usable for a class that also
                # exposes members with types outside the supported ABI.
                self.declarations.append(f"// Omitted {qualified}::{name}: {error}")
                continue
            static = constructor or node.get("storageClass") == "static"
            key = name, tuple(arg.whisky for arg in args)
            if key in seen:
                if seen[key] != is_const:
                    # Distinguish const vs non-const overloads (e.g. T& data() vs const T& data() const).
                    alt_name = f"{name}_const" if is_const else f"{name}_mut"
                    alt_key = alt_name, key[1]
                    if alt_key in seen:
                        raise ValueError(f"{qualified}::{name}: overloads share a Whisky signature")
                    orig_name = name
                    name = alt_name
                    key = alt_key
                else:
                    raise ValueError(f"{qualified}::{name}: overloads share a Whisky signature")
            else:
                orig_name = name
            seen[key] = is_const
            symbol = f"{prefix}_{len(seen)}"
            cxx_result, wky_result = result
            if ref_ret:
                carrier_ref = self.ref_carrier(prefix)
                native_result, ffi_result = carrier_ref, carrier_ref
            elif constructor or owned:
                native_result, ffi_result = "void*", "void*"
            else:
                native_result, ffi_result = PROMOTED.get(wky_result, (cxx_result, wky_result))
            managed_result = (alias, destroy) if constructor else owned[1:] if owned else None
            if managed_result:
                self.produced_names.add(managed_result[0])
            transport = [arg.transport() for arg in args]
            cxx_args = [f"{native} a{i}" for i, (native, _) in enumerate(transport)]
            ffi_parameters = [f"{ffi} a{i}" for i, (_, ffi) in enumerate(transport)]
            arguments = ", ".join(arg.argument(i) for i, arg in enumerate(args))
            native_args = cxx_args if static else ["void* raw", *cxx_args]
            ffi_args = ffi_parameters if static else ["void* raw", *ffi_parameters]
            carrier = self.result_carrier(prefix, native_result, ffi_result) if self.errors == "result" else None
            declarations.append(f'extern "c" fn {carrier or ffi_result} {symbol}({", ".join(ffi_args)});')
            self.native.append(self.adapter(symbol, native_type, declaring_type, orig_name, constructor, static,
                                            is_const, cxx_result, native_result, native_args, args, arguments,
                                            carrier, owned is not None, ref_ret is not None))
            methods.append(self.method(name, constructor, static, is_const, symbol, managed_result,
                                       ref_ret, wky_result, ffi_result, args, carrier, has_epoch))

        # Explicit concrete template member selections for this class.
        for i, (spec, m_alias) in enumerate(self.member_selections):
            cls, _, _ = spec.rpartition("::")
            if cls != qualified:
                continue
            tinfo = self.member_types.get(f"__wky_mem_{i}")
            if not tinfo:
                raise ValueError(f"failed to resolve template member {spec!r}")
            ret_s, param_ss, is_const, is_static = parse_member_ptr_type(tinfo)
            self.symbol_name(m_alias)
            ref_ret = self.class_reference(ret_s, "::" + qualified)
            owned = None if ref_ret else self.class_result(ret_s, "::" + qualified)
            if ref_ret:
                result = (("const " if ref_ret.is_const else "") + ref_ret.native + "&", ref_ret.wrapper_name)
            elif owned:
                result = owned[:2]
            else:
                result = self.scalar({"qualType": ret_s})
            args = [self.parameter({"qualType": p}, "::" + qualified) for p in param_ss]
            key = m_alias, tuple(arg.whisky for arg in args)
            if key in seen:
                raise ValueError(f"{qualified}::{m_alias}: overloads share a Whisky signature")
            seen[key] = is_const
            symbol = f"{prefix}_{len(seen)}"
            cxx_result, wky_result = result
            if ref_ret:
                carrier_ref = self.ref_carrier(prefix)
                native_result, ffi_result = carrier_ref, carrier_ref
            elif owned:
                native_result, ffi_result = "void*", "void*"
            else:
                native_result, ffi_result = PROMOTED.get(wky_result, (cxx_result, wky_result))
            managed_result = owned[1:] if owned else None
            if managed_result:
                self.produced_names.add(managed_result[0])
            transport = [arg.transport() for arg in args]
            cxx_args = [f"{native} a{j}" for j, (native, _) in enumerate(transport)]
            ffi_parameters = [f"{ffi} a{j}" for j, (_, ffi) in enumerate(transport)]
            arguments = ", ".join(arg.argument(j) for j, arg in enumerate(args))
            native_args = cxx_args if is_static else ["void* raw", *cxx_args]
            ffi_args = ffi_parameters if is_static else ["void* raw", *ffi_parameters]
            carrier = self.result_carrier(prefix, native_result, ffi_result) if self.errors == "result" else None
            declarations.append(f'extern "c" fn {carrier or ffi_result} {symbol}({", ".join(ffi_args)});')
            _, _, member_expr = spec.rpartition("::")
            target_expr = (f"&::{qualified}::template {member_expr}"
                           if "<" in member_expr else f"&::{spec}")
            self.native.append(self.adapter(symbol, native_type, "::" + qualified, m_alias, False, is_static,
                                            is_const, cxx_result, native_result, native_args, args, arguments,
                                            carrier, owned is not None, ref_ret is not None,
                                            explicit_target=target_expr))
            methods.append(self.method(m_alias, False, is_static, is_const, symbol, managed_result,
                                       ref_ret, wky_result, ffi_result, args, carrier, has_epoch))

        # Expose copy(self*) ONLY when the class has a public non-deleted copy constructor.
        if self.traits.get(qualified, {}).get("copy") and ("copy", ()) not in seen:
            copy_sym = f"{prefix}_copy"
            carrier = self.result_carrier(prefix, "void*", "void*") if self.errors == "result" else None
            declarations.append(f'extern "c" fn {carrier or "void*"} {copy_sym}(void* raw);')
            call = f"new {native_type}(*static_cast<const {native_type} *>(raw))"
            if carrier:
                body = (f"try {{ return {{0, {call}}}; }}\n"
                        "    catch (const std::bad_alloc&) { return {1, nullptr}; }\n"
                        "    catch (...) { return {2, nullptr}; }")
            else:
                body = f"return {call};"
            self.native.append(f'extern "C" {carrier or "void*"} {copy_sym}(void *raw) noexcept {{\n    {body}\n}}')
            methods.append(self.method("copy", False, False, True, copy_sym, (alias, destroy),
                                       None, alias, "void*", [], carrier, has_epoch))

        struct_fields = ["resource native_object;"]
        if has_epoch:
            struct_fields.append("owner<u64> ref_epoch;")
        wrap_fn = []
        if has_epoch:
            wrap_fn.append(
                f"fn {alias} wky_wrap_{prefix}(void* raw) {{\n"
                f"    owner<u64> epoch = own((u64)1);\n"
                f"    epoch[0] = 1;\n"
                f"    unsafe {{ return {alias}{{native_object: adopt_resource(raw, {destroy}_resource), ref_epoch: move(epoch)}}; }}\n"
                f"}}"
            )
        self.declarations.append("\n".join([
            *declarations, "",
            f"unsafe fn void {destroy}_resource(void* raw) {{ {destroy}(raw); }}",
            f"pub struct {alias} {{ {' '.join(struct_fields)} }}",
            *wrap_fn,
            f"impl {alias} {{", *methods, "}", ""
        ]))

        # Emit any requested Ref / ConstRef wrappers for this class.
        for is_const_ref in sorted(self.needed_refs.get(qualified, set())):
            self._emit_ref_wrapper(qualified, alias, record, native_type, prefix, is_const_ref)

    def _emit_ref_wrapper(self, qualified, alias, record, native_type, prefix, is_const_ref):
        key = (qualified, is_const_ref)
        if key in self.ref_wrapper_emitted:
            return
        self.ref_wrapper_emitted.add(key)
        wrapper = f"Const{alias}Ref" if is_const_ref else f"{alias}Ref"
        rprefix = f"{prefix}_{'cref' if is_const_ref else 'mref'}"
        declarations = []
        methods = []
        seen = {}
        members = list(public_members(record))
        for node, declaring_type in self.bindable_members(record, native_type, members):
            if node["kind"] != "CXXMethodDecl" or node.get("explicitlyDeleted"):
                continue
            if node.get("storageClass") == "static":
                continue
            name = node["name"]
            if not IDENTIFIER.fullmatch(name):
                continue
            try:
                self.symbol_name(name)
                result, args, is_const, owned, ref_ret = self.describe(node, declaring_type)
            except ValueError:
                continue
            if is_const_ref and not is_const:
                continue
            if ref_ret:
                continue
            if any(arg.reference for arg in args):
                continue
            mkey = name, tuple(arg.whisky for arg in args)
            if mkey in seen:
                continue
            seen[mkey] = is_const
            symbol = f"{rprefix}_{len(seen)}"
            cxx_result, wky_result = result
            native_result, ffi_result = ("void*", "void*") if owned else PROMOTED.get(
                wky_result, (cxx_result, wky_result))
            managed_result = owned[1:] if owned else None
            transport = [arg.transport() for arg in args]
            cxx_args = [f"{native} a{i}" for i, (native, _) in enumerate(transport)]
            ffi_parameters = [f"{ffi} a{i}" for i, (_, ffi) in enumerate(transport)]
            arguments = ", ".join(arg.argument(i) for i, arg in enumerate(args))
            carrier = self.result_carrier(rprefix, native_result, ffi_result) if self.errors == "result" else None
            declarations.append(f'extern "c" fn {carrier or ffi_result} {symbol}(void* raw{", " + ", ".join(ffi_parameters) if ffi_parameters else ""});')
            self.native.append(self.adapter(
                symbol, native_type, declaring_type, name, False, False, is_const,
                cxx_result, native_result, ["void* raw", *cxx_args], args, arguments,
                carrier, owned is not None, False,
            ))
            params = ["self*", *(f"{arg.whisky} a{i}" for i, arg in enumerate(args))]
            guard_prefix = (
                "ref<u64> origin = self.origin; "
                "if (origin[0] != self.epoch) { wky_cpp_trap_stale(); } "
            )
            native_args = ["(void*)self.addr", *(f"raw_a{i}" if arg.by_value else f"a{i}" for i, arg in enumerate(args))]
            invocation = f"{symbol}({', '.join(native_args)})"
            def wrap_body(body):
                for i in reversed(range(len(args))):
                    if args[i].by_value:
                        body = f"stable(a{i}.native_object, raw_a{i}) {{ {body} }}"
                return f"unsafe {{ {guard_prefix}stable(origin) {{ {body} }} }}"
            public_result = managed_result[0] if managed_result else wky_result
            if carrier:
                lines = [f"{carrier} reply = {invocation};", "if (reply.status != 0) { return err(reply.status); }"]
                if managed_result:
                    val = self._wrap_expr(managed_result[0], managed_result[1], "reply.value")
                elif wky_result == "void":
                    val = ""
                else:
                    val = f"({wky_result})reply.value" if wky_result != ffi_result else "reply.value"
                lines.append(f"return ok({val});")
                methods.append(f"    pub fn result<{public_result}, i32> {name}({', '.join(params)}) {{\n        {wrap_body(' '.join(lines))}\n    }}")
            else:
                if managed_result:
                    invocation = self._wrap_expr(managed_result[0], managed_result[1], invocation)
                elif wky_result != ffi_result:
                    invocation = f"({wky_result}){invocation}"
                ret_kw = "return " if public_result != "void" else ""
                methods.append(f"    pub fn {public_result} {name}({', '.join(params)}) {{\n        {wrap_body(ret_kw + invocation + ';')}\n    }}")
        self.declarations.append("\n".join([
            *declarations,
            f"pub struct {wrapper} {{ u64 addr; ref<u64> origin; u64 epoch; }}",
            f"impl {wrapper} {{", *methods, "}", ""
        ]))

    def add_free_function(self, qualified, alias):
        self.symbol_name(alias)
        prefix = self.prefix(f"fn::{qualified}", alias)
        declarations = []
        overloads = []
        seen = set()
        if "<" in qualified:
            key_req = next((k for k, v in self.fn_requests.items() if v == qualified), None)
            tinfo = self.fn_types.get(key_req) if key_req else None
            if not tinfo:
                raise ValueError(f"failed to resolve template function {qualified!r}")
            ret_s, param_ss, _, _ = parse_member_ptr_type(tinfo)
            candidates = [(ret_s, param_ss, f"&::{qualified}")]
        else:
            nodes = self.free_functions.get(qualified, [])
            if not nodes:
                raise ValueError(f"no C++ function named {qualified!r}")
            candidates = []
            for node in nodes:
                if node.get("explicitlyDeleted") or node.get("variadic"):
                    continue
                sig = METHOD_TYPE.fullmatch(node["type"]["qualType"])
                if not sig:
                    continue
                params = [c["type"].get("desugaredQualType", c["type"]["qualType"])
                          for c in node.get("inner", []) if c["kind"] == "ParmVarDecl"]
                candidates.append((sig[1], params, f"&::{qualified}"))
            if not candidates:
                raise ValueError(f"no bindable overload for C++ function {qualified!r}")

        decl_ctx = "::" + qualified
        for ret_s, param_ss, target_expr in candidates:
            try:
                ref_ret = self.class_reference(ret_s, decl_ctx)
                owned = None if ref_ret else self.class_result(ret_s, decl_ctx)
                if ref_ret:
                    result = (("const " if ref_ret.is_const else "") + ref_ret.native + "&", ref_ret.wrapper_name)
                elif owned:
                    result = owned[:2]
                else:
                    result = self.scalar({"qualType": ret_s})
                args = [self.parameter({"qualType": p}, decl_ctx) for p in param_ss]
            except ValueError as error:
                self.declarations.append(f"// Omitted {qualified}: {error}")
                continue
            key = tuple(arg.whisky for arg in args)
            if key in seen:
                raise ValueError(f"{qualified}: overloads share a Whisky signature")
            seen.add(key)
            symbol = f"{prefix}_{len(seen)}"
            cxx_result, wky_result = result
            if ref_ret:
                carrier_ref = self.ref_carrier(prefix)
                native_result, ffi_result = carrier_ref, carrier_ref
            elif owned:
                native_result, ffi_result = "void*", "void*"
            else:
                native_result, ffi_result = PROMOTED.get(wky_result, (cxx_result, wky_result))
            managed_result = owned[1:] if owned else None
            if managed_result:
                self.produced_names.add(managed_result[0])
            transport = [arg.transport() for arg in args]
            cxx_args = [f"{native} a{i}" for i, (native, _) in enumerate(transport)]
            ffi_parameters = [f"{ffi} a{i}" for i, (_, ffi) in enumerate(transport)]
            arguments = ", ".join(arg.argument(i) for i, arg in enumerate(args))
            carrier = self.result_carrier(prefix, native_result, ffi_result) if self.errors == "result" else None
            declarations.append(f'extern "c" fn {carrier or ffi_result} {symbol}({", ".join(ffi_parameters)});')
            self.native.append(self.adapter(
                symbol, "", "", alias, False, True, False,
                cxx_result, native_result, cxx_args, args, arguments,
                carrier, owned is not None, ref_ret is not None,
                explicit_target=target_expr,
            ))
            overloads.append(self.method(alias, False, True, False, symbol, managed_result,
                                         ref_ret, wky_result, ffi_result, args, carrier, False,
                                         top_level=True))
        if not overloads:
            raise ValueError(f"no supported overload for C++ function {qualified!r}")
        self.declarations.append("\n".join([*declarations, *overloads, ""]))

    def validate_producers(self):
        for qualified, alias in self.selected.items():
            if alias not in self.produced_names:
                raise ValueError(f"{qualified}: no supported public constructor or class-producing method")

    def bindable_members(self, record, native_type, public):
        hide = {node["name"] for node in record.get("inner", [])
                if node.get("name") and not node.get("isImplicit")}
        for member in public:
            yield member, native_type
        inherited = {}
        namespace = native_type.rsplit("::", 1)[0].removeprefix("::")
        for base in record.get("bases", []):
            if base.get("access") != "public":
                continue
            name = base["type"].get("desugaredQualType", base["type"]["qualType"]).removeprefix("::")
            entry = self.classes.get(name) or self.classes.get(f"{namespace}::{name}")
            if not entry:
                continue
            declaration, base_type = entry
            for member, origin in self.bindable_members(declaration, base_type, list(public_members(declaration))):
                if member["kind"] != "CXXMethodDecl" or member["name"] in hide:
                    continue
                inherited.setdefault(member["name"], []).append((member, origin, base_type))
        for methods in inherited.values():
            # C++ lookup across distinct direct bases can be ambiguous even
            # when signatures differ. Let explicit using declarations or a
            # derived forwarding method expose those names.
            if len({base for _, _, base in methods}) == 1:
                for member, origin, _ in methods:
                    yield member, origin

    def result_carrier(self, prefix, native, wky):
        digest = hashlib.sha256(native.encode()).hexdigest()[:12]
        name = f"{prefix}_result_{digest}"
        if name not in self.result_types:
            self.result_types.add(name)
            cxx_field = "" if native == "void" else f" {native} value;"
            wky_field = "" if wky == "void" else f" {wky} value;"
            self.native.append(f"struct {name} {{ int status;{cxx_field} }};")
            self.declarations.append(f"@c_layout struct {name} {{ i32 status;{wky_field} }}")
        return name

    @staticmethod
    def adapter(symbol, owner, declaring_type, name, constructor, static, is_const, result, abi_result,
                formals, args, values, carrier, owned_result, ref_result, explicit_target=None):
        prototype = f'extern "C" {carrier or abi_result} {symbol}({", ".join(formals)}) noexcept'
        setup = ""
        if constructor:
            call = f"new {owner}({values})"
        else:
            parameters = ", ".join(arg.native for arg in args)
            if static:
                pointer = f"{result} (*)({parameters})"
                target_ref = explicit_target or f"&{declaring_type}::{name}"
                if not explicit_target:
                    setup = f"using Class = {declaring_type};\n    auto target = static_cast<{pointer}>(&Class::{name});\n    "
                else:
                    setup = f"auto target = static_cast<{pointer}>({target_ref});\n    "
                call = f"target({values})"
            else:
                pointer = f"{result} (Class::*)({parameters})" + (" const" if is_const else "")
                target_ref = explicit_target or f"&Class::{name}"
                setup = f"using Class = {declaring_type};\n    auto target = static_cast<{pointer}>({target_ref});\n    "
                call = f"(static_cast<{owner} *>(raw)->*target)({values})"
        if owned_result:
            # C++17 initializes the allocated result directly, even for
            # classes that delete their copy and move constructors.
            call = f"new {result}({call})"
        if ref_result:
            checks = []
            for i, arg in enumerate(args):
                if arg.reference:
                    checks.append(
                        f"    if (__wky_ptr == static_cast<const void *>(std::addressof(*a{i}))) __wky_src = {i};"
                    )
            default_src = "-1" if static else "-2"
            compute = (
                f"auto &&__wky_ref = {call};\n"
                f"    const void *__wky_ptr = static_cast<const void *>(std::addressof(__wky_ref));\n"
                f"    int __wky_src = {default_src};\n"
                + ("\n".join(checks) + "\n" if checks else "")
                + f"    {abi_result} __wky_out{{const_cast<void *>(__wky_ptr), __wky_src}};"
            )
            if carrier:
                body = (f"{setup}try {{ {compute} return {{0, __wky_out}}; }}\n"
                        f"    catch (const std::bad_alloc&) {{ return {{1, {{}}}}; }}\n"
                        f"    catch (...) {{ return {{2, {{}}}}; }}")
            else:
                body = f"{setup}{compute}\n    return __wky_out;"
            return f"{prototype} {{\n    {body}\n}}"
        if carrier:
            success = f"{call}; return {{0}};" if abi_result == "void" else f"return {{0, {call}}};"
            failure = "" if abi_result == "void" else ", {}"
            body = (f"{setup}try {{ {success} }}\n"
                    f"    catch (const std::bad_alloc&) {{ return {{1{failure}}}; }}\n"
                    f"    catch (...) {{ return {{2{failure}}}; }}")
        else:
            body = f"{setup}return {call};"
        return f"{prototype} {{\n    {body}\n}}"

    def method(self, name, constructor, static, is_const, symbol, managed, ref_ret,
               result, ffi_result, args, carrier, has_epoch, top_level=False):
        arguments = [f"{'@borrow ' if arg.reference else ''}{arg.whisky} a{i}" for i, arg in enumerate(args)]
        public_result = managed[0] if managed else ref_ret.wrapper_name if ref_ret else result
        native_args = [f"raw_a{i}" if (arg.reference or arg.by_value) else f"a{i}" for i, arg in enumerate(args)]
        if not static:
            native_args.insert(0, "raw")
        invocation = f"{symbol}({', '.join(native_args)})"
        refs = [i for i, arg in enumerate(args) if arg.reference]
        vals = [i for i, arg in enumerate(args) if arg.by_value]
        visibility = "pub unsafe" if refs else "pub"
        receiver = "@borrow self*" if refs else "self*"
        params = arguments if static else [receiver, *arguments]
        indent = "" if top_level else "    "
        bump = "self.ref_epoch[0] += 1; " if (has_epoch and not static and not is_const) else ""

        def guarded(body):
            for i in reversed(range(len(args))):
                if args[i].reference or args[i].by_value:
                    body = f"stable(a{i}.native_object, raw_a{i}) {{ {body} }}"
            if not static:
                body = f"stable(self.native_object, raw) {{ {body} }}"
            return f"unsafe {{ {bump}{body} }}"

        def build_ref(expr):
            branches = []
            for i, arg in enumerate(args):
                if arg.reference and arg.ref_qualified in self.epoch_classes:
                    branches.append(
                        f"if ({expr}.source == {i}) {{ "
                        f"return {ref_ret.wrapper_name}{{addr: (u64){expr}.ptr, origin: ref_of(a{i}.ref_epoch), epoch: a{i}.ref_epoch[0]}}; }}"
                    )
            if not static and has_epoch:
                branches.append(
                    f"if ({expr}.source == -2) {{ "
                    f"return {ref_ret.wrapper_name}{{addr: (u64){expr}.ptr, origin: ref_of(self.ref_epoch), epoch: self.ref_epoch[0]}}; }}"
                )
            branches.append("wky_cpp_trap_stale();")
            # Return unreachable dummy after abort to satisfy Whisky type checker.
            if not static and has_epoch:
                fallback = f"return {ref_ret.wrapper_name}{{addr: (u64){expr}.ptr, origin: ref_of(self.ref_epoch), epoch: 0}};"
            else:
                first_epoch = next((i for i, a in enumerate(args) if a.reference and a.ref_qualified in self.epoch_classes), None)
                if first_epoch is not None:
                    fallback = f"return {ref_ret.wrapper_name}{{addr: (u64){expr}.ptr, origin: ref_of(a{first_epoch}.ref_epoch), epoch: 0}};"
                else:
                    raise ValueError(f"{name}: returned reference has no tracked owner parameter or receiver")
            return " ".join([*branches, fallback])

        if carrier:
            lines = [f"{carrier} reply = {invocation};", "if (reply.status != 0) { return err(reply.status); }"]
            if ref_ret:
                # Wrap ok(...) on each branch.
                ref_branches = []
                for i, arg in enumerate(args):
                    if arg.reference and arg.ref_qualified in self.epoch_classes:
                        ref_branches.append(
                            f"if (reply.value.source == {i}) {{ "
                            f"return ok({ref_ret.wrapper_name}{{addr: (u64)reply.value.ptr, origin: ref_of(a{i}.ref_epoch), epoch: a{i}.ref_epoch[0]}}); }}"
                        )
                if not static and has_epoch:
                    ref_branches.append(
                        f"if (reply.value.source == -2) {{ "
                        f"return ok({ref_ret.wrapper_name}{{addr: (u64)reply.value.ptr, origin: ref_of(self.ref_epoch), epoch: self.ref_epoch[0]}}); }}"
                    )
                ref_branches.append("wky_cpp_trap_stale(); return err(2);")
                lines.extend(ref_branches)
            else:
                if managed:
                    value = self._wrap_expr(managed[0], managed[1], "reply.value")
                elif result == "void":
                    value = ""
                else:
                    value = f"({result})reply.value" if result != ffi_result else "reply.value"
                lines.append(f"return ok({value});")
            body = guarded(" ".join(lines))
            return f"{indent}{visibility} fn result<{public_result}, i32> {name}({', '.join(params)}) {{\n{indent}    {body}\n{indent}}}"

        attribute = "@construct " if constructor else ""
        signature = f"{indent}{attribute}{visibility} fn {public_result} {name}({', '.join(params)})"
        if ref_ret:
            body_inner = f"{ffi_result} wky_r = {invocation}; " + build_ref("wky_r")
            return f"{signature} {{\n{indent}    {guarded(body_inner)}\n{indent}}}"
        if managed:
            invocation = self._wrap_expr(managed[0], managed[1], invocation)
        elif result != ffi_result:
            invocation = f"({result}){invocation}"
        prefix = "return " if public_result != "void" else ""
        return f"{signature} {{\n{indent}    {guarded(prefix + invocation + ';')}\n{indent}}}"
