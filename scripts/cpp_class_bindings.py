# SPDX-License-Identifier: Apache-2.0
"""Generate C++ adapters and Whisky declarations for owning class bindings."""
import hashlib
import re


IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z_0-9]*")
METHOD_TYPE = re.compile(r"(.+?) \([^()]*\)( const)?(?: noexcept)?")
PROMOTED = {"bool": ("int", "i32"), "i8": ("int", "i32"), "u8": ("unsigned int", "u32"),
            "i16": ("int", "i32"), "u16": ("unsigned int", "u32")}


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
    def __init__(self, tree, header, symbol_name, errors, template_requests):
        self.classes = dict(qualified_classes(tree))
        self.classes.update(specialized_classes(tree,template_requests))
        self.header = header
        self.symbol_name = symbol_name
        self.native = []
        self.declarations = []
        self.bound_names = set()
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

    def describe(self, node):
        signature = METHOD_TYPE.fullmatch(node["type"]["qualType"])
        if not signature or node.get("explicitlyDeleted") or node.get("variadic"):
            raise ValueError(f"unsupported C++ signature {node['type']['qualType']!r}")
        result = self.scalar({"qualType": signature[1]})
        parameters = [self.scalar(child["type"]) for child in node.get("inner", [])
                      if child["kind"] == "ParmVarDecl"]
        return result, parameters, bool(signature[2])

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
        prefix = "wky_cpp_" + hashlib.sha256(f"{qualified}={alias}:{self.errors}".encode()).hexdigest()[:16]
        destroy = prefix + "_destroy"
        self.native.append(f'extern "C" void {destroy}(void *raw) noexcept {{\n'
                           f'    delete static_cast<{native_type} *>(raw);\n}}')
        declarations = [f'extern "c" fn void {destroy}(void* raw);']
        methods = []
        seen = set()
        constructors = 0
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
                result, args, is_const = self.describe(node)
            except ValueError as error:
                # Keep the generated bindings usable for a class that also
                # exposes members with types outside the supported ABI.
                self.declarations.append(f"// Omitted {qualified}::{name}: {error}")
                continue
            static = constructor or node.get("storageClass") == "static"
            key = name, tuple(wky for _, wky in args)
            if key in seen:
                raise ValueError(f"{qualified}::{name}: overloads share a Whisky signature")
            seen.add(key)
            constructors += constructor
            symbol = f"{prefix}_{len(seen)}"
            cxx_result, wky_result = ("void*", "void*") if constructor else result
            native_result, ffi_result = PROMOTED.get(wky_result, (cxx_result, wky_result))
            cxx_args = [f"{PROMOTED.get(wky, (cxx, wky))[0]} a{i}" for i, (cxx, wky) in enumerate(args)]
            wky_args = [f"{wky} a{i}" for i, (_, wky) in enumerate(args)]
            ffi_parameters = [f"{PROMOTED.get(wky, (cxx, wky))[1]} a{i}" for i, (cxx, wky) in enumerate(args)]
            arguments = ", ".join(f"static_cast<{cxx}>(a{i})" for i, (cxx, _) in enumerate(args))
            wky_arguments = ", ".join(f"a{i}" for i in range(len(args)))
            native_args = cxx_args if static else ["void* raw", *cxx_args]
            ffi_args = ffi_parameters if static else ["void* raw", *ffi_parameters]
            carrier = self.result_carrier(prefix,native_result,ffi_result) if self.errors == "result" else None
            declarations.append(f'extern "c" fn {carrier or ffi_result} {symbol}({", ".join(ffi_args)});')
            self.native.append(self.adapter(symbol, native_type, declaring_type, name, constructor, static,
                                            is_const, cxx_result, native_result, native_args, args, arguments,
                                            carrier))
            methods.append(self.method(alias, name, constructor, static, symbol, destroy,
                                       wky_result, ffi_result, wky_args, wky_arguments, carrier))
        if not constructors:
            raise ValueError(f"{qualified}: no supported public constructor")
        self.declarations.append("\n".join([*declarations, "",
            f"unsafe fn void {destroy}_resource(void* raw) {{ {destroy}(raw); }}",
            f"pub struct {alias} {{ resource native_object; }}",
            f"impl {alias} {{", *methods, "}", ""]))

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
    def adapter(symbol, owner, declaring_type, name, constructor, static, is_const, result, abi_result, formals, args, values, carrier):
        prototype = f'extern "C" {carrier or abi_result} {symbol}({", ".join(formals)}) noexcept'
        setup = ""
        if constructor:
            # Constructor arguments have their declared native types.
            call = f"new {owner}({values})"
        else:
            parameters = ", ".join(cxx for cxx, _ in args)
            if static:
                pointer = f"{result} (*)({parameters})"
                call = f"target({values})"
            else:
                pointer = f"{result} (Class::*)({parameters})" + (" const" if is_const else "")
                call = f"(static_cast<{owner} *>(raw)->*target)({values})"
            setup = f"using Class = {declaring_type};\n    auto target = static_cast<{pointer}>(&Class::{name});\n    "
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
    def method(alias, name, constructor, static, symbol, destroy, result, ffi_result, arguments, values, carrier):
        params = arguments if static else ["self*", *arguments]
        if carrier:
            public_result = alias if constructor else result
            inputs = values if static else "raw" + (f", {values}" if values else "")
            lines = [f"{carrier} reply = {symbol}({inputs});", "if (reply.status != 0) { return err(reply.status); }"]
            if constructor:
                value = f"{alias}{{native_object: adopt_resource(reply.value, {destroy}_resource)}}"
            elif result == "void":
                value = ""
            else:
                value = f"({result})reply.value" if result != ffi_result else "reply.value"
            lines.append(f"return ok({value});")
            body = " ".join(lines)
            if not static:
                body = f"stable(self.native_object, raw) {{ {body} }}"
            body = "unsafe { " + body + " }"
            return f"    pub fn result<{public_result}, i32> {name}({', '.join(params)}) {{\n        {body}\n    }}"
        if constructor:
            return (f"    @construct pub fn {alias} create({', '.join(params)}) {{\n"
                    f"        unsafe {{ return {alias}{{native_object: "
                    f"adopt_resource({symbol}({values}), {destroy}_resource)}}; }}\n    }}")
        signature = f"    pub fn {result} {name}({', '.join(params)})"
        prefix = "return " if result != "void" else ""
        if result != ffi_result:
            prefix += f"({result})"
        if static:
            return f"{signature} {{ unsafe {{ {prefix}{symbol}({values}); }} }}"
        call_args = "raw" + (f", {values}" if values else "")
        invocation = f"{prefix}{symbol}({call_args});"
        return f"{signature} {{\n        unsafe {{ stable(self.native_object, raw) {{ {invocation} }} }}\n    }}"
