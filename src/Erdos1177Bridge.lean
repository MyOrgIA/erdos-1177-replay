import Mathlib
import FC1177
import ErdosProblems.Erdos1177.Proof
import ErdosProblems.Erdos1177.FinalResultsUnconditional
import BridgeUniform

/-!
# Erdős Problem 1177 — bridge from plby's formalization to the FC statements

Word-for-word FC statements: `src/FC1177.lean` (Props `parts_i/ii/iii_statement`).
Proof source: Eric Li, *A Resolution of Erdős Problems 593 and 1177:
Obligatory Triple Systems and Exact Spectra*, arXiv:2606.24882, as ported to
Lean/Mathlib 4.33.0 by plby in `plby/lean-proofs` (commit
`8822f7ddef30fadbd92e1c6ab4ed897af356af5e`, subtree
`src/latest/ErdosProblems/Erdos1177`, Apache 2.0), vendored verbatim under
`src/ErdosProblems/Erdos1177/`. FC library definitions vendored under
`src/FCVendored/` (Apache-2.0, see NOTICE).

Vocabulary map (plby -> FC):

* `Erdos1177.FTS` (finite triple system) <-> `UniformHypergraph _ 3`
  with `Fintype` vertices (`FTS.edges : Finset (Finset V)`, card 3 vs
  `edgeSet : Set (Set V)`, `IsUniform 3` via `encard`).
* `Erdos1177.Hypergraph.HasChromatic H kappa` <->
  `UniformHypergraph.chromaticCardinal X = kappa` (plby: colourable at kappa
  and not below; FC: `sInf` of colourable cardinals) — `BridgeChromatic`.
* `Erdos1177.Hypergraph.IsTripleSystem` <-> `Hypergraph.IsUniform 3`
  (`BridgeConversions.isTripleSystem_iff_isUniform_three`).
* `Erdos1177.FTS.Embeds G H` <-> `UniformHypergraph.Appears G H` (injective
  vertex map sending edges to edges) — `appears_iff_embeds_fts` /
  `appears_iff_embeds`.
* `Erdos1177.FTS.FGnonempty G kappa` <->
  `UniformHypergraph.HasAvoidingChromaticCardinal G kappa` (`BridgeUniform`).

Main plby theorems used
(`src/ErdosProblems/Erdos1177/FinalResultsUnconditional.lean`):
`problem_1177_part1_aleph_one`, `problem_1177_part2_aleph_one`,
`problem_1177_part3_unconditional`.

The three FC theorems below are proved from plby's unconditional headline
results via the conversions of `BridgeConversions` / `BridgeChromatic` /
`BridgeUniform`. Sorry-free.
-/

namespace FC1177

open Cardinal

/-- Erdős #1177 part (1): from plby's `problem_1177_part1_aleph_one` via the
FTS/uniform-hypergraph re-packing and the chromatic + embedding bridge. -/
theorem erdos_1177.parts.i : parts_i_statement := by
  intro W instW G h
  have hfg : (ftsOfUniform G).FGnonempty (aleph 1) :=
    hacc_iff_FGnonempty G |>.mp h
  obtain ⟨W₀, H₀, htri, hchrom, hnot, hW⟩ :=
    Erdos1177.problem_1177_part1_aleph_one (ftsOfUniform G) hfg
  have hu : ∀ e ∈ H₀.edges, (e : Set W₀).encard = 3 :=
    edgeSet_encard_three_of_isTripleSystem htri
  refine ⟨W₀, Classical.decEq W₀, uniformOfEdgeSet H₀.edges hu, ?_, ?_, ?_⟩
  · exact chromaticCardinal_eq_of_hasChromatic hchrom
  · rintro happ
    exact hnot ((appears_iff_embeds_fts G (uniformOfEdgeSet H₀.edges hu)).mp happ)
  · exact hW

/-- Erdős #1177 part (2): the intersection assertion fails; the counterexample
is plby's `problem_1177_part2_aleph_one` pair, re-used through the
vocabulary identification. -/
theorem erdos_1177.parts.ii : parts_ii_statement := by
  intro hAll
  obtain ⟨G₀, H₀, hg, hh, hnot⟩ := Erdos1177.problem_1177_part2_aleph_one
  have hG : (uniformOfFTS G₀).HasAvoidingChromaticCardinal (aleph 1) := by
    obtain ⟨W, H, htri, hchrom, hnotG⟩ := hg
    have hu : ∀ e ∈ H.edges, (e : Set W).encard = 3 :=
      edgeSet_encard_three_of_isTripleSystem htri
    refine ⟨W, Classical.decEq W, uniformOfEdgeSet H.edges hu,
      chromaticCardinal_eq_of_hasChromatic hchrom, ?_⟩
    rintro happ
    exact hnotG ((appears_iff_embeds G₀ (uniformOfEdgeSet H.edges hu)).mpr happ)
  have hH : (uniformOfFTS H₀).HasAvoidingChromaticCardinal (aleph 1) := by
    obtain ⟨W, H, htri, hchrom, hnotH⟩ := hh
    have hu : ∀ e ∈ H.edges, (e : Set W).encard = 3 :=
      edgeSet_encard_three_of_isTripleSystem htri
    refine ⟨W, Classical.decEq W, uniformOfEdgeSet H.edges hu,
      chromaticCardinal_eq_of_hasChromatic hchrom, ?_⟩
    rintro happ
    exact hnotH ((appears_iff_embeds H₀ (uniformOfEdgeSet H.edges hu)).mpr happ)
  obtain ⟨V, decV, X, hX, hgX, hHX⟩ :=
    hAll _ _ (uniformOfFTS G₀) (uniformOfFTS H₀) hG hH
  refine hnot ⟨V, mathlibHGToPlby X.toHypergraph, ?_, ?_, ?_, ?_⟩
  · intro e he
    exact (ncard_eq_three_iff_encard_eq_three (e := e)).mpr (X.uniform e he)
  · exact hasChromatic_of_chromaticCardinal_eq (X := X) hX
  · rintro hem
    exact hgX ((appears_iff_embeds G₀ X).mp hem)
  · rintro hem
    exact hHX ((appears_iff_embeds H₀ X).mp hem)

/-- Erdős #1177 part (3): exact-spectrum homogeneity via plby's
`problem_1177_part3_unconditional`. -/
theorem erdos_1177.parts.iii : parts_iii_statement := by
  intro W instW G κ μ hκ hμ h
  have hfg : (ftsOfUniform G).FGnonempty κ := hacc_iff_FGnonempty G |>.mp h
  exact hacc_iff_FGnonempty G |>.mpr
    (Erdos1177.problem_1177_part3_unconditional (ftsOfUniform G) κ hκ hfg μ hμ)

end FC1177