import Mathlib
import FCVendored.Combinatorics.Hypergraph.Uniform
import ErdosProblems.Erdos1177.Defs
import ErdosProblems.Erdos1177.Lift
import BridgeConversions
import BridgeChromatic

/-!
# Bridge uniform-hypergraph <-> finite-triple-system (increment 5)

plby phrases the finite side as `Erdos1177.FTS` (a finite vertex type plus a
`Finset (Finset V)` of 3-element edges), while the FC statements quantify over
`UniformHypergraph W 3` with `[Fintype W]`. This file converts the two
presentations and identifies the key relations:

* `ftsOfUniform` / `uniformOfFTS`: re-packings with identified edge sets
  (after `mathlibHGToPlby`);
* `appears_iff_embeds` / `embeds_uniformOfFTS`: FC `Appears` is exactly plby
  `FTS.Embeds` under the re-packings;
* `hacc_iff_FGnonempty`: FC `HasAvoidingChromaticCardinal` is exactly plby
  `FTS.FGnonempty` (chromatic correspondence from `BridgeChromatic` plus the
  embedding equivalence).
-/

namespace FC1177

universe u

open Cardinal Set

/-! ### Finite uniform hypergraph -> plby FTS -/

/-- A finite `3`-uniform hypergraph as a plby finite triple system: over a
finite vertex type the edge set is a finite family of `Finset`-sized edges,
and uniformity gives the three-vertex condition. -/
noncomputable def ftsOfUniform {W : Type u} [Fintype W] (G : UniformHypergraph W 3) :
    Erdos1177.FTS where
  V := W
  edges := (Finset.univ : Finset (Set W)).filter (fun e => e ∈ G.edgeSet) |>.image
    Set.Finite.toFinset
  card3 := by
    intro e he
    obtain ⟨a, ⟨haV, ha⟩, rfl⟩ := Finset.mem_image.mp he
    have hfa : a.Finite := Finset.finite_toSet a
    rw [hfa.toFinset_eq_toFinset]
    have hcard : a.encard = (3 : ℕ∞) := G.uniform a ha
    rw [← hcard, Finite.encard_eq_coe_toFinset_card hfa]
    norm_cast

/-- Definitional description of the converted edge set. -/
theorem ftsOfUniform_edgeSet_eq {W : Type u} [Fintype W] (G : UniformHypergraph W 3) :
    ((ftsOfUniform G).edges : Set (Set W)) =
      ((Finset.univ : Finset (Set W)).filter (fun e => e ∈ G.edgeSet) |>.image
        Set.Finite.toFinset).image (fun e => (e : Set W)) := rfl

@[simp] theorem ftsOfUniform_edges {W : Type u} [Fintype W]
    (G : UniformHypergraph W 3) (e : Finset W) :
    e ∈ (ftsOfUniform G).edges ↔ (e : Set W) ∈ G.edgeSet := by
  constructor
  · rintro ⟨a, ⟨_, ha⟩, rfl⟩
    have hfa : a.Finite := Finset.finite_toSet a
    rw [hfa.toFinset_eq_toFinset]
    exact ha
  · intro h
    have hfa : (e : Set W).Finite := e.finite_toSet
    refine ⟨e, ⟨Finset.mem_univ e, h⟩, ?_⟩
    rw [hfa.toFinset_eq_toFinset]
    exact h

/-! ### plby FTS -> uniform hypergraph -/

/-- A plby finite triple system as a FC uniform hypergraph. -/
def uniformOfFTS (F : Erdos1177.FTS) : UniformHypergraph F.V 3 :=
  UniformHypergraph.ofFinset F.edges fun e he => F.card3 e he

theorem uniformFTS {F : Erdos1177.FTS} {e : Finset F.V} (he : e ∈ F.edges) :
    (↑e : Set F.V).encard = (3 : ℕ∞) := by
  have hfa : (e : Set F.V).Finite := e.finite_toSet
  rw [← hfa.encard_eq_coe_toFinset_card, show hfa.toFinset = e from rfl]
  exact_mod_cast F.card3 e he

/-- The two re-packings have the same edge set (definitional). -/
theorem uniformHG_edgeSet {F : Erdos1177.FTS} :
    (uniformOfFTS F).toHypergraph.edgeSet = (F.edges : Set (Set F.V)) := rfl

/-! ### Appearance = embedding -/

/-- FC appearance of the converted finite hypergraph is exactly plby embedding. -/
theorem appears_iff_embeds {W : Type u} [Fintype W] (G : UniformHypergraph W 3)
    {V : Type u} (X : UniformHypergraph V 3) :
    (ftsOfUniform G).Embeds X.toHypergraph ↔ G.Appears X := by
  constructor
  · rintro ⟨φ, hφ, hemb⟩
    refine ⟨φ, hφ, ?_⟩
    rw [Hypergraph.image, Set.image, Set.image]
    intro y hy
    obtain ⟨e, he, rfl⟩ := hy
    have he' : (e : Set W) ∈ G.edgeSet := by
      rw [← ftsOfUniform_edges]
      exact Set.Finite.image φ e (Set.finite_toSet e)
    rw [Set.mem_image, ← Set.image_image]
    exact ⟨e, he', hemb e he'⟩
  · rintro ⟨φ, hφ, happ⟩
    refine ⟨φ, hφ, fun e he => ?_⟩
    have key : ((e : Set W) '' φ) ∈ (Hypergraph.image G.toHypergraph φ).edgeSet :=
      ⟨(e : Set W), by rw [← ftsOfUniform_edges]; exact Set.Finite.image φ e
        (Set.finite_toSet e), rfl⟩
    rw [Hypergraph.image, Set.image, Set.image, ← Set.image_image] at key
    exact show ((e : Set W) '' φ) ∈ X.toHypergraph.edgeSet from happ _ key

/-- plby embedding of an FTS into the re-packed uniform hypergraph is exactly
FC appearance. -/
theorem embeds_uniformOfFTS {F : Erdos1177.FTS} {V : Type u} (X : UniformHypergraph V 3) :
    F.Embeds (mathlibHGToPlby X.toHypergraph) ↔ F.Appears X := by
  constructor
  · rintro ⟨φ, hφ, hemb⟩
    refine ⟨φ, hφ, ?_⟩
    rw [Hypergraph.image, Set.image, Set.image]
    intro y hy
    obtain ⟨e, he, rfl⟩ := hy
    rw [Set.mem_image, ← Set.image_image]
    refine ⟨e, ?, hemb e he⟩
    rw [uniformHG_edgeSet]
    exact Set.mem_image_of_mem (fun e => (e : Set F.V)) he
  · rintro ⟨φ, hφ, happ⟩
    refine ⟨φ, hφ, fun e he => ?_⟩
    have key : ((e : Set F.V) '' φ) ∈
        (Hypergraph.image (uniformOfFTS F).toHypergraph φ).edgeSet :=
      ⟨(e : Set F.V), by rw [uniformHG_edgeSet]; exact he, rfl⟩
    rw [Hypergraph.image, Set.image, Set.image, ← Set.image_image] at key
    exact happ _ key

/-! ### The vocabulary identification -/

/-- **Vocabulary identification**: FC's `HasAvoidingChromaticCardinal` of a
finite uniform hypergraph is exactly plby's `FTS.FGnonempty` of its converted
finite triple system. -/
theorem hacc_iff_FGnonempty {W : Type u} [Fintype W] (G : UniformHypergraph W 3)
    {κ : Cardinal.{u}} :
    G.HasAvoidingChromaticCardinal κ ↔ (ftsOfUniform G).FGnonempty κ := by
  constructor
  · rintro ⟨V, decV, X, hX, hnot⟩
    refine ⟨V, X.toHypergraph, ?_,
      chromaticCardinal_eq_of_hasChromatic (X := X)
        (hasChromatic_of_chromaticCardinal_eq (X := X) hX), ?_⟩
    · rw [← isTripleSystem_mk_iff_isUniform_three]
      intro e he
      exact X.uniform e he
    · rintro hem
      exact hnot (appears_iff_embeds G X |>.mpr hem)
  · rintro ⟨V, H, htri, hchrom, hnot⟩
    refine ⟨V, FTS.decV _, uniformOfFTS ⟨⟨H.edges⟩⟩, ?_, ?_⟩
    · exact chromaticCardinal_eq_of_hasChromatic hchrom
    · rintro happ
      exact hnot (embeds_uniformOfFTS ⟨⟨H.edges⟩⟩ |>.mp happ)

end FC1177
