import Mathlib
import FCVendored.Combinatorics.Hypergraph.Uniform

/-!
# Erdős Problem 1177 — word-for-word FC statements (Props)

The three propositions of `FormalConjectures/ErdosProblems/1177.lean`
(FC theorem names `erdos_1177.parts.i`, `.ii`, `.iii`), restated word for
word. FC reference: [Li26] Li, E., *A Resolution of Erdős Problems 593 and
1177: Obligatory Triple Systems and Exact Spectra*, arXiv:2606.24882v2
(2026), Corollary 1.4.

Documented deviations mandated by the replay recipe:

* FC tooling syntax is not applicable (this file declares the statements as
  `Prop`-valued `def`s; the proofs live in `src/Erdos1177Bridge.lean`, which
  re-states them as theorems under the FC names
  `FC1177.erdos_1177.parts.i/.ii/.iii`, proved from plby's port of Li26).
* namespace `Erdos1177` renamed to `FC1177` (collision with the vendored
  plby subtree namespace `Erdos1177`).
* `import Mathlib` replaces the FC headers; the FC library definitions the
  statement mentions (`UniformHypergraph`, `HasAvoidingChromaticCardinal`,
  `chromaticCardinal`, `Appears`) are vendored verbatim from
  `FormalConjecturesForMathlib/Combinatorics` under `src/FCVendored/`
  (Apache-2.0, see NOTICE).
-/

namespace FC1177

open Cardinal

/-- FC `erdos_1177.parts.i` — statement verbatim (proof: bridge). -/
def parts_i_statement : Prop :=
  ∀ (W : Type) [Fintype W] (G : UniformHypergraph W 3),
  G.HasAvoidingChromaticCardinal ℵ₁ →
    ∃ (V : Type) (_ : DecidableEq V) (X : UniformHypergraph V 3),
      X.chromaticCardinal = ℵ₁ ∧ ¬ G.Appears X ∧
        Cardinal.mk V ≤ (2 : Cardinal) ^ ((2 : Cardinal) ^ ℵ₀)

/-- FC `erdos_1177.parts.ii` — statement verbatim (proof: bridge). -/
def parts_ii_statement : Prop :=
  ¬ ∀ (W U : Type) [Fintype W] [Fintype U]
  (G : UniformHypergraph W 3) (H : UniformHypergraph U 3),
  G.HasAvoidingChromaticCardinal ℵ₁ → H.HasAvoidingChromaticCardinal ℵ₁ →
    ∃ (V : Type) (_ : DecidableEq V) (X : UniformHypergraph V 3),
      X.chromaticCardinal = ℵ₁ ∧ ¬ G.Appears X ∧ ¬ H.Appears X

/-- FC `erdos_1177.parts.iii` — statement verbatim (proof: bridge). -/
def parts_iii_statement : Prop :=
  ∀ (W : Type) [Fintype W] (G : UniformHypergraph W 3)
  (κ μ : Cardinal), ℵ₀ < κ → ℵ₀ < μ →
    G.HasAvoidingChromaticCardinal κ → G.HasAvoidingChromaticCardinal μ

end FC1177
