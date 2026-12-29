# Releasing a verified object

[Whisky manual](../README.md) / [Building and shipping a program](../README.md#building-and-shipping-a-program)

An internal helper can rely on a condition its caller proves. An exported
function has callers you may never see. In particular, a checked entry
wrapper can still trap on an invalid argument. Release mode forbids those
entry traps. Decide how to handle invalid public inputs before turning it on.

## A small release policy

Save the following as `policy.toml` for a module of pure functions.

```toml
owner = "library-team"
max_stack_bytes = 512
allow_effects = ["pure"]
allow_trusted_extern = false
forbid_incomplete_generics = true
```

```sh
still --release --release-policy policy.toml --emit-mir-obj arithmetic.o \
  --emit-release-manifest arithmetic.json arithmetic.wky
```

`--release` enables `--verify-all`, contract verification, strict
certificates, concurrency and object checks. It disables proof cache
reuse and rejects `--draft` and `--bounds-check=never`. Have the
[proof tools](modes.md) and a compatible disassembler available.

## Which dependencies do we trust?

Read `arithmetic.json` alongside the policy. Look for its artifact
digest and the functions the build had to trust. For examples of
policies that reject a build see the [release fixtures](../../scripts/test_phase5_release.py).

Release builds trust the compiler-generated printing and LibTorch
runtime calls. The manifest lists those dependencies, and effect limits
still apply to calls that reach them. Verification covers the Whisky
code under these runtime assumptions. LibTorch can still report runtime
errors for operations whose input constraints depend on runtime values.
Compiler-generated raw-pointer bridges, such as the loops for
`@kernel`, are still subject to strict release checks.

For a separate object review, use `--asm-gate` while emitting an object or
`--asm-gate-obj file.o` on an existing object. A compatible disassembler
is required. `--max-stack-bytes N` overrides the default 65536-byte budget.
`--check-ct` requests an instruction scan and `--check-dit` requests the
supported architecture-specific DIT or fence checks. These are checks on
specified instruction patterns and policies.

Keep the manifest with the exact object. Review the function inventory,
effects, stack data and trust ledger before distributing it. Rebuilding
or linking a different artifact changes what the digest identifies.
[Review checklist](review.md) · [Independent evidence](certificates.md)
