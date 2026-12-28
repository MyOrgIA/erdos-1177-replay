import Mathlib
import FCVendored.Combinatorics.Hypergraph.Uniform

/-!
# Erdős Problem 1177 — restatement of the Formal Conjectures theorem

Word-for-word restatement of

  `FormalConjectures/ErdosProblems/1177.lean` from
  google-deepmind/formal-conjectures (Theorem statements `erdos_1177.parts.i`,
  `.ii`, `.iii`; ref [Li26] Li, E., *A Resolution of Erdős Problems 593 and
  1177: Obligatory Triple Systems and Exact Spectra*, arXiv:2606.24882v2
  (2026), Corollary 1.4), with the documented deviations mandated by the
  replay recipe:

* FC tooling syntax stripped (`module`, `public import`, `@[expose] public
  section`, `@[category ...]` attributes);
* namespace `Erdos1177` renamed to `FC1177` (collision with the vendored
  plby subtree namespace `Erdos1177`);
* `import Mathlib` replaces the FC headers; the FC library definitions the
  statement mentions (`UniformHypergraph`, `HasAvoidingChromaticCardinal`,
  `chromaticCardinal`, `Appears`) are vendored verbatim from
  `FormalConjecturesForMathlib/Combinatorics` under `src/FCVendored/`
  (Apache-2.0, see NOTICE).

The proofs are supplied by the bridge (`src/Erdos1177Bridge.lean`) from Eric
Li's formalization as ported by plby (arXiv:2606.24882, vendored under
`src/ErdosProblems/Erdos1177/`).
-/

namespace FC1177

open Cardinal Filter Asymptotics

/--
Let $G$ be a finite $3$-uniform hypergraph, and let $F_G(\kappa)$ denote the collection of
$3$-uniform hypergraphs with chromatic number $\kappa$ not containing $G$. If
$F_G(\aleph_1)$ is non-empty, then it contains a hypergraph on at most
$2^{2^{\aleph_0}}$ vertices. Li [Li26, Corollary 1.4(1)] proved this.
-/
theorem erdos_1177.parts.i :
    ∀ (W : Type) [Fintype W] (G : UniformHypergraph W 3),
    G.HasAvoidingChromaticCardinal ℵ₁ →
      ∃ (V : Type) (_ : DecidableEq V) (X : UniformHypergraph V 3),
        X.chromaticCardinal = ℵ₁ ∧ ¬ G.Appears X ∧
          Cardinal.mk V ≤ (2 : Cardinal) ^ ((2 : Cardinal) ^ ℵ₀) := by
  sorry

/--
The assertion that two non-empty avoidance families $F_G(\aleph_1)$ and $F_H(\aleph_1)$
always have non-empty intersection is false. Li [Li26, Corollary 1.4(2)] gives a
counterexample using two triples sharing a pair and the loose seven-cycle.
-/
theorem erdos_1177.parts.ii :
    ¬ ∀ (W U : Type) [Fintype W] [Fintype U]
    (G : UniformHypergraph W 3) (H : UniformHypergraph U 3),
    G.HasAvoidingChromaticCardinal ℵ₁ → H.HasAvoidingChromaticCardinal ℵ₁ →
      ∃ (V : Type) (_ : DecidableEq V) (X : UniformHypergraph V 3),
        X.chromaticCardinal = ℵ₁ ∧ ¬ G.Appears X ∧ ¬ H.Appears X := by
  sorry

/--
If $\kappa,\lambda$ are uncountable cardinals and $F_G(\kappa)$ is non-empty then
$F_G(\lambda)$ is non-empty. Li [Li26, Corollary 1.4(3)] proved this.
-/
theorem erdos_1177.parts.iii :
    ∀ (W : Type) [Fintype W] (G : UniformHypergraph W 3)
    (κ μ : Cardinal), ℵ₀ < κ → ℵ₀ < μ →
      G.HasAvoidingChromaticCardinal κ → G.HasAvoidingChromaticCardinal μ := by
  sorry

end FC1177
