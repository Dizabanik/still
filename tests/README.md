# Compiler tests

Build `still` and run the registered CTest suites from the repository root.
`./run.sh` is a local build-and-test wrapper.

```sh
ctest --test-dir build-cmake --output-on-failure --parallel 2
python3 scripts/test.py --still build-cmake/still --strict --filter contracts/
```

The standalone runner and the optional lit adapter use
[`scripts/test_support.py`](../scripts/test_support.py). Put LLVM
`FileCheck` on `PATH` for IR tests, or set `FILECHECK` to its path.
Use `--json <path>` on the standalone runner for per-optimization results.

## Add a fixture

| Kind | What must happen |
| --- | --- |
| `run` | Compile and compare stdout and stderr byte for byte, plus the expected process status. |
| `reject` | Exit 1 during compilation and match the specified diagnostic regex. |
| `trap` | Compile, then trigger the expected runtime trap with the specified diagnostic and process status. The default trap status is SIGABRT. |
| `ir` | Compile and apply FileCheck directives to emitted LLVM IR. |

A `.wky.out` file is the expected stdout for a run case. Use a
`.wky.json` sidecar to specify arguments, input, output, status,
optimization levels, flags, or the expected failure.

```json
{
  "kind": "run",
  "optimizations": [0, 2, 3],
  "flags": ["--bounds-check=safe"],
  "args": ["hello world", ""],
  "stdout": "2 arguments\n",
  "stderr": "",
  "exit": 0
}
```

`inputs` can supply several executions for one compilation. Without
overrides, run, trap and reject fixtures use O0, O2 and O3 with safe bounds
checks. Each compilation has its own working directory. Timeouts kill
the subprocess group. A crash or unrelated diagnostic fails a rejection
or trap test.

Place IR fixtures under [`tests/ir`](ir). Use `// OPT: 2` and
`// FLAGS: --bounds-check=safe` to specify the setup when there is no
sidecar. Use `CHECK` directives for the generated IR. Pair an eliminated
check assertion with a fixture that requires the check and an execution
test for the underlying behavior.

An `xfail` entry must specify a reason, phase and, where required, a
narrow diagnostic pattern. An unexpected pass is reported as `XPASS`.
`--strict` also fails matching expected failures. Keep a known failure in
its own fixture so other inputs remain checked.

## Find the right suite

- [`test_mir_default.py`](../scripts/test_mir_default.py) checks that the
  plain build and `--check` use MIR and validate its contracts.
- [`ownership/`](ownership), [`fallible/`](fallible), and [`structs/`](structs)
  cover source behavior through the default compiler invocation.
- [`test_stdlib_section5.py`](../scripts/test_stdlib_section5.py) checks
  the text, file and math modules at O0, O2 and O3.
- [`struct-readiness.json`](struct-readiness.json) is the independent
  checklist used by the `structs-and-impls` CTest target.
- [`mir/`](mir) contains MIR core tests. The
  [frontend](../scripts/test_mir_frontend.py) and
  [codegen](../scripts/test_mir_codegen.py) runners check real source input.
- [`CMakeLists.txt`](../CMakeLists.txt) lists the separate checks for
  proof tools, interop, reproducible builds, the runtime and tooling.
- [`future-contracts.json`](future-contracts.json) lists proposed acceptance
  scenarios. They become executable fixtures as their behavior is defined.

## Retired contracts

[`retired-contracts.json`](retired-contracts.json) lists cases specific to
features removed in the MIR transition, including cooperative channels,
descriptor resize, and dynamic interface views. Both fixture runners
report these as `UNSUPPORTED` with the reason. The struct audit applies
the same list to its embedded cases. The original source and expected
output stay available. An active case with a wrong result, crash or
unmatched diagnostic still fails.

MIR ownership cleanup can be checked with the native allocator harness in
[`test_mir_codegen.py`](../scripts/test_mir_codegen.py). It counts live
allocations and detects unexpected frees through allocation interposition,
including on typed error paths.
