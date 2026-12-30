# Releasing a verified object

[Whisky manual](../README.md) / [Building and shipping a program](../README.md#building-and-shipping-a-program)

An internal helper can rely on a condition its caller proves. An exported
function has callers you may never see. In particular, a checked entry
wrapper can still trap on an invalid argument. Release mode forbids those
entry traps. Decide how to handle invalid public inputs before turning it on.

## A small release policy

Suppose our library must be pure and use at most 512 bytes of stack.
Here is the release policy in `policy.toml`.

```toml
owner = "library-team"
max_stack_bytes = 512
allow_effects = ["pure"]
allow_trusted_extern = false
forbid_incomplete_generics = true
```

The neighboring `arithmetic.wky` exports one function. It accepts
every `u64`, including the largest.

```wky
pub fn u64 safe_inc(u64 x) ensures result >= x {
    if (x == 18446744073709551615) { return x; }
    return x + 1;
}
```

```sh
wky release -c arithmetic.wky -o arithmetic.o
```

The build writes `arithmetic.o.release.json` beside the object. From a
manifest project, `wky release` uses the package entry. Use
`--release-policy path` and `--emit-release-manifest path` to
choose the files explicitly. `wky release --dry-run` shows the
command for the current project.

`--release` enables `--verify-all`, contract verification, strict
certificates, concurrency and object checks. It disables proof cache
reuse and rejects `--draft` and `--bounds-check=never`. Have the
[proof tools](modes.md) and a compatible disassembler available.

## Choosing the allowed effects

`allow_effects = ["pure"]` and `allow_effects = ["none"]` both set
an empty allowance. Even a `pure fn` that allocates scratch storage
can exceed it. The policy checks transitive effects, including work
done in helpers. Diagnostics name the effects on both sides.

`io` expands to `fs`, `net`, `stdout` and `stderr`. Include `syscall`,
`blocking` or `global` separately if the program needs those permissions.
Use `sync` for synchronization in the policy. The manifest lists
individual effects, including system calls that a source-level `sync`
annotation may have allowed implicitly. [Effect names](../language/effects.md#effect-names)

## Which dependencies do we trust?

Read `arithmetic.o.release.json` alongside the policy. Look for its artifact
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
