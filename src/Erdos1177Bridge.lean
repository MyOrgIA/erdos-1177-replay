import Mathlib
import FC1177
import ErdosProblems.Erdos1177.Proof

/-!
# Erdős Problem 1177 — bridge from plby's formalization to the FC statement

Word-for-word FC restatement: `src/FC1177.lean`. Proof source: Eric Li, *A
Resolution of Erdős Problems 593 and 1177: Obligatory Triple Systems and Exact
Spectra*, arXiv:2606.24882, as ported to Lean/Mathlib 4.33.0 by plby in
`plby/lean-proofs` (commit `8822f7ddef30fadbd92e1c6ab4ed897af356af5e`, subtree
`src/latest/ErdosProblems/Erdos1177`, Apache 2.0), vendored verbatim under
`src/ErdosProblems/Erdos1177/`. FC library definitions vendored under
`src/FCVendored/` (Apache 2.0).

Vocabulary map (plby -> FC):

* `Erdos1177.FTS` (finite triple system) <-> `FCVendored` `UniformHypergraph _ 3`
  with `Fintype` vertices (`FTS.edges : Finset (Finset V)`, card 3 vs
  `edgeSet : Set (Set V)`, `IsUniform 3` via `encard`).
* `Erdos1177.Hypergraph.HasChromatic H kappa` <->
  `UniformHypergraph.chromaticCardinal H = kappa` (plby: colourable at kappa and
  not below; FC: `sInf` of colourable cardinals).
* `Erdos1177.FTS.Embeds G H` <-> `UniformHypergraph.Appears G H` (injective
  vertex map sending edges to edges).
* `Erdos1177.FTS.FGnonempty G kappa` <->
  `UniformHypergraph.HasAvoidingChromaticCardinal G kappa`.

Main plby theorems used (`src/ErdosProblems/Erdos1177/FinalResultsUnconditional.lean`):
`problem_1177_part1_unconditional` / `_aleph_one`,
`problem_1177_part2_unconditional` / `_aleph_one`,
`problem_1177_part3_unconditional` / `_aleph_one`.

Status: BUILD-1 PROBE — this file currently carries `sorry` placeholders while
the vendored material is verified against Lean v4.33.0 / mathlib v4.33.0. The
final package will be sorry-free (bridge proofs + 4 controls).
-/

namespace Erdos1177Bridge

open Cardinal Erdos1177 (FTS Hypergraph FTS.Embeds FTS.FGnonempty Hypergraph.HasChromatic Hypergraph.IsTripleSystem)

theorem bridge_part_i : FC1177.erdos_1177.parts.i := by
  sorry

theorem bridge_part_ii : FC1177.erdos_1177.parts.ii := by
  sorry

theorem bridge_part_iii : FC1177.erdos_1177.parts.iii := by
  sorry

end Erdos1177Bridge
