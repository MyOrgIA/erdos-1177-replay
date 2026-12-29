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
- `src/BridgeUniform.lean` — UniformHypergraph ↔ FTS conversions
  (`univEdges`-based `ftsOfUniform`), `Appears ↔ Embeds`,
  `HasAvoidingChromaticCardinal ↔ FGnonempty`.
- `src/BridgeChromatic.lean` — chromatic-cardinal bridges (HasChromatic side).
- `src/BridgeConversions.lean` — mathlib `Hypergraph` ↔ FC `Hypergraph` maps.
- `src/Erdos1177Bridge.lean` — the three bridge proofs from plby to the FC statements.
- `rebuild-1177.log` — full green build + axiom audit transcript.

## Build (on the compute box, capped)

```
taskset -c 0-3 nice -n 10 timeout 14400 lake build
```

Toolchain: `leanprover/lean4:v4.33.0`, mathlib `v4.33.0` (see `lake-manifest.json`).

## Status

**GREEN (2026-12-29).** `lake build` completes (8770 jobs, 0 errors, no `sorry`
anywhere in the bridge sources). Kernel axiom audit on all three theorems:

```
'FC1177.erdos_1177.parts.i'   depends on axioms: [propext, Classical.choice, Quot.sound]
'FC1177.erdos_1177.parts.ii'  depends on axioms: [propext, Classical.choice, Quot.sound]
'FC1177.erdos_1177.parts.iii' depends on axioms: [propext, Classical.choice, Quot.sound]
```

See `rebuild-1177.log` for the full transcript.
