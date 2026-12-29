# Testing a new receiver or interface rule

[Whisky manual](../README.md) / [Inside Still](../README.md#inside-still)

The struct audit exercises records whose behavior spans more than one
compiler pass. For example, a borrowed receiver must resolve during
method selection, survive MIR lowering, and still be rejected if its
address escapes. Each active case checks output or a rejection at
`-O0`, `-O2` and `-O3`.

```sh
ctest --test-dir build-cmake -R '^structs-and-impls$' --output-on-failure
python3 scripts/audit_structs.py --still build-cmake/still \
  --json build-cmake/struct-readiness.json
```

| Behavior | Where to look |
| --- | --- |
| Conditional conformances, associated types and impl selection | [Audit inventory](../../tests/struct-readiness.json) |
| Generic cleanup, receiver loans and moved fields | [Struct tests](../../tests/structs) and [ownership tests](../../tests/ownership) |
| Access-mode mismatches and invalid view origins | [MIR frontend checks](../../scripts/test_mir_frontend.py) |
| Native layout and callbacks | [C layout fixtures](../../scripts/test_c_struct_layout.py) and [callback fixtures](../../scripts/test_c_callbacks.py) |

Use the [retirement manifest](../../tests/retired-contracts.json) when an
older fixture uses descriptor views or boxed interfaces. For new source,
the [struct guide](../language/records.md) covers
the current receiver and conformance syntax.
