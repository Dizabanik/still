# Struct and interface tests

The CTest target `structs-and-impls` runs each active audit case at
`-O0`, `-O2` and `-O3`. Each case checks independent expected output
or requires a specific rejection. Run the audit directly to select a
compiler and save the case results.

```sh
python3 scripts/audit_structs.py --still build-cmake/still \
  --json build-cmake/struct-readiness.json
```

| Area | Cases and fixtures |
| --- | --- |
| Static interface conformance | Conditional impls with associated types, imported contracts, multiple bounds, and accepted or rejected specialization. [Struct checklist](../../tests/struct-readiness.json) |
| Ownership and lifetime | Borrowed receivers, views crossing calls, generic destructors, replacement and cleanup on early exit. [Struct fixtures](../../tests/structs), [ownership fixtures](../../tests/ownership) |
| Interface safety | Access-mode mismatches and a conformance method rejected for returning a view into its stack. [MIR frontend checks](../../scripts/test_mir_frontend.py) |
| Native layout and callbacks | [C layout fixtures](../../scripts/test_c_struct_layout.py), [callback fixtures](../../scripts/test_c_callbacks.py) |

A passing rejection case means the compiler diagnosed invalid source.
The retirement manifest records obsolete runtime and descriptor cases
kept for reference. Review a new safety change with a passing case and a
case that exercises the closest invalid access or lifetime.
[Retirement manifest](../../tests/retired-contracts.json) · [Safety review guide](reviewing-safety.md)
