import Mathlib
import FCVendored.Combinatorics.Hypergraph.Uniform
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

end FC1177