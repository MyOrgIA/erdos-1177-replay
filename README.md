# erdos-1177-replay

Reader-submission replay package for **Erdős Problem 1177** on
mathmining.xyz: the FC theorem `erdos_1177.parts.i/.ii/.iii` (Li26,
arXiv:2606.24882v2, Corollary 1.4) restated word-for-word and proved from
plby's Lean 4.33.0 port of Eric Li's formalization.

## Layout

- `reference/FC-1177.lean` — untouched FC original (for diffing).
- `src/FC1177.lean` — word-for-word restatement (namespace `FC1177`).
- `src/FCVendored/` — FC library definitions (vendored, tooling stripped).
- `src/ErdosProblems/Erdos1177/` — plby subtree (vendored verbatim, Apache 2.0).
- `src/Erdos1177Bridge.lean` — bridge proofs from plby to the FC statement.
- `controls/` — negative controls (planned).

## Build (on the compute box, capped)

```
taskset -c 0-3 nice -n 10 timeout 14400 lake build
```

Toolchain: `leanprover/lean4:v4.33.0`, mathlib `v4.33.0` (see `lake-manifest.json`).

## Status

Build-1 probe in progress; bridge proofs and controls pending. See
`mathmining-erdos` lane tracker (`TODO.md`, `factory/replay/1177/`).
