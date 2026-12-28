import Mathlib
import FCVendored.Combinatorics.Hypergraph.Uniform
import ErdosProblems.Erdos1177.Defs
import ErdosProblems.Erdos1177.Lift

/-!
# Bridge conversions (increment 1): plby hypergraphs <-> mathlib/FC hypergraphs

plby's proof of Erdős #1177 (vendored under `src/ErdosProblems/Erdos1177/`)
is phrased with `Erdos1177.Hypergraph`, a bare edge set. The FC target
statements (vendored under `src/FCVendored/`) use mathlib's `Hypergraph`
(vertex set + edge set), extended by `IsUniform` / `IsProperColoring`.

This file provides the structural correspondences between the two
vocabularies. The chromatic-number correspondence
(`UniformHypergraph.chromaticCardinal` <-> `Erdos1177.Hypergraph.HasChromatic`)
is built on top of `plbyHGToMathlib_properColoring` in a later increment.
-/

namespace FC1177

universe u

/-- A plby hypergraph (a bare edge set) re-packed as a mathlib `Hypergraph`
with full vertex set. -/
def plbyHGToMathlib {V : Type u} (H : Erdos1177.Hypergraph V) : Hypergraph V :=
  ⟨Set.univ, H.edges, fun _ _ => Set.subset_univ _⟩

@[simp] theorem plbyHGToMathlib_edgeSet {V : Type u} (H : Erdos1177.Hypergraph V) :
    (plbyHGToMathlib H).edgeSet = H.edges := rfl

/-- plby weak proper-colorings are exactly mathlib/FC weak proper-colorings
once the edge sets are identified (both are `∀ e ∈ edges, ∃ u v ∈ e, c u ≠ c v`). -/
theorem plbyHGToMathlib_properColoring {V : Type u} {C : Type*}
    {H : Erdos1177.Hypergraph V} {f : V → C} :
    Erdos1177.Hypergraph.ProperColoring H f ↔ (plbyHGToMathlib H).IsProperColoring f :=
  Iff.rfl

/-- A mathlib/FC hypergraph re-packed as a plby hypergraph (the vertex set is
dropped; plby only remembers edges). -/
def mathlibHGToPlby {V : Type u} (Hm : Hypergraph V) : Erdos1177.Hypergraph V :=
  ⟨Hm.edgeSet⟩

@[simp] theorem mathlibHGToPlby_edgeSet {V : Type u} (Hm : Hypergraph V) :
    (mathlibHGToPlby Hm).edges = Hm.edgeSet := rfl

theorem mathlibHGToPlby_properColoring {V : Type u} {C : Type*}
    {Hm : Hypergraph V} {f : V → C} :
    Hm.IsProperColoring f ↔ Erdos1177.Hypergraph.ProperColoring (mathlibHGToPlby Hm) f :=
  Iff.rfl

/-- For a set of vertices, `ncard = 3` (plby's edge-size predicate) is equivalent to
`encard = 3` (FC/mathlib's uniformity predicate): `ncard = 3` forces the set to be finite
(it is nonzero), and `encard = 3` forces it to be finite, so on finite sets `ncard` and
`encard` agree. -/
theorem ncard_eq_three_iff_encard_eq_three {α : Type*} {e : Set α} :
    e.ncard = 3 ↔ e.encard = (3 : ℕ∞) := by
  constructor
  · intro h
    have hf : e.Finite := Set.finite_of_ncard_ne_zero (by omega)
    have H := hf.cast_ncard_eq
    rw [h] at H
    exact H.symm
  · intro h
    have hf : e.Finite := Set.finite_of_encard_eq_coe h
    have H := hf.cast_ncard_eq
    rw [h] at H
    exact_mod_cast H

/-- plby triple systems are exactly FC/mathlib 3-uniform hypergraphs (via the
structural correspondence `plbyHGToMathlib`). -/
theorem isTripleSystem_iff_isUniform_three {V : Type u} {H : Erdos1177.Hypergraph V} :
    H.IsTripleSystem ↔ (plbyHGToMathlib H).IsUniform 3 := by
  simp only [Erdos1177.Hypergraph.IsTripleSystem, Hypergraph.IsUniform,
    plbyHGToMathlib_edgeSet]
  constructor
  · intro h e he
    exact (ncard_eq_three_iff_encard_eq_three (e := e)).mp (h e he)
  · intro h e he
    exact (ncard_eq_three_iff_encard_eq_three (e := e)).mpr (h e he)

/-- Variant of `isTripleSystem_iff_isUniform_three` for a hypergraph given by
its bare edge set (the shape produced by `Erdos1177.Hypergraph.mk`). -/
theorem isTripleSystem_mk_iff_isUniform_three {V : Type u} {es : Set (Set V)} :
    (Erdos1177.Hypergraph.mk es).IsTripleSystem ↔ (plbyHGToMathlib ⟨es⟩).IsUniform 3 :=
  isTripleSystem_iff_isUniform_three

end FC1177