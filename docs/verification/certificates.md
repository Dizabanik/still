# Checking someone else's proof

[Whisky manual](../README.md) / [Building and shipping a program](../README.md#building-and-shipping-a-program)

A solver proof is evidence about one particular formula. You also need
to know which program the formula describes and which obligations were
generated. [Vir](../compiler/vir.md) has a separate check for the latter.
For normal builds start with [proof modes](modes.md).

## Check existing artifacts

| Input | Command |
| --- | --- |
| Native object | `still --asm-gate-obj program.o` |
| Alethe proof | `still --check-alethe proof --alethe-problem problem.smt2 --require-carcara` |
| CPC proof | `still --check-cpc proof.cpc --cpc-problem problem.smt2 --cpc-sig Cpc.eo --require-ethos` |
| Elaborated Lean module | Put the module on `LEAN_PATH`, then use `lean --run scripts/wky_lean_env_audit.lean Module`. |

For a source-level comparison on supported integer functions, use
`--interp-func name --interp-args 1,2` to evaluate the MIR directly.

## Export and check Lean obligations

For a boundary with `u32 x` and `ensures result == (u128)x`,
the Lean exporter represents the widened value as
`BitVec.zeroExtend 128 x`. It uses sign extension for signed source
bit vectors. See [casts in contracts](intro.md#casts-in-contracts).

Run `still --emit-lean-challenge Challenge.lean spec.wky` to generate
digest-locked predicates for supported boundaries and functions marked
`@proof_shard(lean)`. Use `--only-lean-shards` to select just marked
functions. The proof author supplies a Lean candidate with the matching
`-- ChallengeSHA256: <digest>` comment at the top, before imports.

```sh
still --qed-leaf --qed-tier L1 \
  --qed-challenge Challenge.lean --qed-candidate Solution.lean \
  --qed-challenge-module Challenge --qed-candidate-module Solution \
  --require-external-checkers
```

L0 checks source, digest and supplied pin or axiom data. L1 adds Lean
elaboration and an environment audit, plus comparison with con-leche and
con-ron when configured. L2 also includes con-agua and
`lake check --paranoid` when available. `--require-external-checkers`
makes required tools and modules mandatory. Check the reported results
to see which checks ran. Use `--qed-search-path` for existing modules,
`--qed-pins` for a workspace pin manifest and `--qed-axioms` for the
axiom report. [Proof artifact fixtures](../../scripts/test_phase3.py)
