# SPDX-License-Identifier: Apache-2.0
"""Generate C++ adapters and Whisky declarations for owning class bindings."""
import hashlib
import re
from dataclasses import dataclass


IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z_0-9]*")
METHOD_TYPE = re.compile(r"(.+?) \([^()]*\)( const)?(?: noexcept)?")
PROMOTED = {"bool": ("int", "i32"), "i8": ("int", "i32"), "u8": ("unsigned int", "u32"),
            "i16": ("int", "i32"), "u16": ("unsigned int", "u32")}
CLASS_REFERENCE = re.compile(r"(const )?([^&]+?)\s*&")


@dataclass(frozen=True)
class Parameter:
    native: str
    whisky: str
    reference: str = ""

    def transport(self):
        if self.reference:
            return self.reference + "*", "void*"
        return PROMOTED.get(self.whisky, (self.native, self.whisky))

    def argument(self, index):
        if self.reference:
            return f"*a{index}"
        return f"static_cast<{self.native}>(a{index})"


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


class ClassBindings:
    def __init__(self, tree, header, symbol_name, errors, template_requests, selections):
        self.classes = dict(qualified_classes(tree))
        self.classes.update(specialized_classes(tree,template_requests))
        self.header = header
        self.symbol_name = symbol_name
        self.native = []
        self.declarations = []
        self.bound_names = set()
        self.produced_names = set()
        self.selected = dict(selections)
        self.errors = errors
        self.result_types = set()
        if errors == "result":
            self.native.append("#include <new>")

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
        source = source.removeprefix("::")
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

    def parameter(self, description, declaring_type):
        source = description.get("desugaredQualType", description["qualType"])
        ref = CLASS_REFERENCE.fullmatch(source)
        if ref:
            selected = self.class_result(ref[2], declaring_type)
            if selected:
                native, alias, _ = selected
                referent = (ref[1] or "") + native
                return Parameter(referent + "&", alias + "*", referent)
        return Parameter(*self.scalar(description))

    def describe(self, node, declaring_type):
        signature = METHOD_TYPE.fullmatch(node["type"]["qualType"])
        if not signature or node.get("explicitlyDeleted") or node.get("variadic"):
            raise ValueError(f"unsupported C++ signature {node['type']['qualType']!r}")
        owned = self.class_result(signature[1], declaring_type)
        result = owned[:2] if owned else self.scalar({"qualType": signature[1]})
        parameters = [self.parameter(child["type"], declaring_type) for child in node.get("inner", [])
                      if child["kind"] == "ParmVarDecl"]
        return result, parameters, bool(signature[2]), owned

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
        self.native.append(f'extern "C" void {destroy}(void *raw) noexcept {{\n'
                           f'    delete static_cast<{native_type} *>(raw);\n}}')
        declarations = [f'extern "c" fn void {destroy}(void* raw);']
        methods = []
        seen = set()
        if record.get("definitionData", {}).get("defaultCtor", {}).get("needsImplicit"):
            members.insert(0, {"kind": "CXXConstructorDecl", "type": {"qualType": "void ()"}})
        for node, declaring_type in self.bindable_members(record,native_type,members):
            kind = node["kind"]
            if kind not in {"CXXMethodDecl", "CXXConstructorDecl"} or node.get("explicitlyDeleted"):
                continue
            constructor = kind == "CXXConstructorDecl"
            name = "create" if constructor else node["name"]
            if not IDENTIFIER.fullmatch(name):
                continue
            try:
                self.symbol_name(name)
                result, args, is_const, owned = self.describe(node, declaring_type)
            except ValueError as error:
                # Keep the generated bindings usable for a class that also
                # exposes members with types outside the supported ABI.
                self.declarations.append(f"// Omitted {qualified}::{name}: {error}")
                continue
            static = constructor or node.get("storageClass") == "static"
            key = name, tuple(arg.whisky for arg in args)
            if key in seen:
                raise ValueError(f"{qualified}::{name}: overloads share a Whisky signature")
            seen.add(key)
            symbol = f"{prefix}_{len(seen)}"
            cxx_result, wky_result = result
            native_result, ffi_result = ("void*", "void*") if constructor or owned else PROMOTED.get(
                wky_result, (cxx_result, wky_result))
            managed_result = (alias, destroy) if constructor else owned[1:] if owned else None
            if managed_result:
                self.produced_names.add(managed_result[0])
            transport = [arg.transport() for arg in args]
            cxx_args = [f"{native} a{i}" for i, (native, _) in enumerate(transport)]
            ffi_parameters = [f"{ffi} a{i}" for i, (_, ffi) in enumerate(transport)]
            arguments = ", ".join(arg.argument(i) for i, arg in enumerate(args))
            native_args = cxx_args if static else ["void* raw", *cxx_args]
            ffi_args = ffi_parameters if static else ["void* raw", *ffi_parameters]
            carrier = self.result_carrier(prefix,native_result,ffi_result) if self.errors == "result" else None
            declarations.append(f'extern "c" fn {carrier or ffi_result} {symbol}({", ".join(ffi_args)});')
            self.native.append(self.adapter(symbol, native_type, declaring_type, name, constructor, static,
                                            is_const, cxx_result, native_result, native_args, args, arguments,
                                            carrier, owned is not None))
            methods.append(self.method(name, constructor, static, symbol, managed_result,
                                       wky_result, ffi_result, args, carrier))
        self.declarations.append("\n".join([*declarations, "",
            f"unsafe fn void {destroy}_resource(void* raw) {{ {destroy}(raw); }}",
            f"pub struct {alias} {{ resource native_object; }}",
            f"impl {alias} {{", *methods, "}", ""]))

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
        namespace = native_type.rsplit("::",1)[0].removeprefix("::")
        for base in record.get("bases", []):
            if base.get("access") != "public":
                continue
            name = base["type"].get("desugaredQualType",base["type"]["qualType"]).removeprefix("::")
            entry = self.classes.get(name) or self.classes.get(f"{namespace}::{name}")
            if not entry:
                continue
            declaration, base_type = entry
            for member, origin in self.bindable_members(declaration,base_type,list(public_members(declaration))):
                if member["kind"] != "CXXMethodDecl" or member["name"] in hide:
                    continue
                inherited.setdefault(member["name"], []).append((member,origin,base_type))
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
                formals, args, values, carrier, owned_result):
        prototype = f'extern "C" {carrier or abi_result} {symbol}({", ".join(formals)}) noexcept'
        setup = ""
        if constructor:
            # Constructor arguments have their declared native types.
            call = f"new {owner}({values})"
        else:
            parameters = ", ".join(arg.native for arg in args)
            if static:
                pointer = f"{result} (*)({parameters})"
                call = f"target({values})"
            else:
                pointer = f"{result} (Class::*)({parameters})" + (" const" if is_const else "")
                call = f"(static_cast<{owner} *>(raw)->*target)({values})"
            setup = f"using Class = {declaring_type};\n    auto target = static_cast<{pointer}>(&Class::{name});\n    "
        if owned_result:
            # C++17 initializes the allocated result directly, even for
            # classes that delete their copy and move constructors.
            call = f"new {result}({call})"
        if carrier:
            success = f"{call}; return {{0}};" if abi_result == "void" else f"return {{0, {call}}};"
            failure = "" if abi_result == "void" else ", {}"
            body = (f"{setup}try {{ {success} }}\n"
                    f"    catch (const std::bad_alloc&) {{ return {{1{failure}}}; }}\n"
                    f"    catch (...) {{ return {{2{failure}}}; }}")
        else:
            body = f"{setup}return {call};"
        return f"{prototype} {{\n    {body}\n}}"

    @staticmethod
    def method(name, constructor, static, symbol, managed, result, ffi_result, args, carrier):
        arguments = [f"{'@borrow ' if arg.reference else ''}{arg.whisky} a{i}" for i, arg in enumerate(args)]
        public_result = managed[0] if managed else result
        native_args = [f"raw_a{i}" if arg.reference else f"a{i}" for i, arg in enumerate(args)]
        if not static:
            native_args.insert(0, "raw")
        invocation = f"{symbol}({', '.join(native_args)})"
        refs = [i for i, arg in enumerate(args) if arg.reference]
        visibility = "pub unsafe" if refs else "pub"
        receiver = "@borrow self*" if refs else "self*"
        params = arguments if static else [receiver, *arguments]

        def guarded(body):
            for i in reversed(refs):
                body = f"stable(a{i}.native_object, raw_a{i}) {{ {body} }}"
            if not static:
                body = f"stable(self.native_object, raw) {{ {body} }}"
            return f"unsafe {{ {body} }}"

        def adopt(raw):
            name, destroy = managed
            return f"{name}{{native_object: adopt_resource({raw}, {destroy}_resource)}}"

        if carrier:
            lines = [f"{carrier} reply = {invocation};", "if (reply.status != 0) { return err(reply.status); }"]
            if managed:
                value = adopt("reply.value")
            elif result == "void":
                value = ""
            else:
                value = f"({result})reply.value" if result != ffi_result else "reply.value"
            lines.append(f"return ok({value});")
            body = guarded(" ".join(lines))
            return f"    {visibility} fn result<{public_result}, i32> {name}({', '.join(params)}) {{\n        {body}\n    }}"
        attribute = "@construct " if constructor else ""
        signature = f"    {attribute}{visibility} fn {public_result} {name}({', '.join(params)})"
        if managed:
            invocation = adopt(invocation)
        elif result != ffi_result:
            invocation = f"({result}){invocation}"
        prefix = "return " if public_result != "void" else ""
        return f"{signature} {{\n        {guarded(prefix + invocation + ';')}\n    }}"
