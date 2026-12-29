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

* `fcHGOfEdgeSet` / `uniformOfEdgeSet` / `uniformOfFTS`: re-packings of a bare
  edge family with identified edge sets;
* `appears_iff_embeds_fts` / `appears_iff_embeds`: FC `Appears` is exactly
  plby `FTS.Embeds` under the re-packings (pattern first, host second);
* `hacc_iff_FGnonempty`: FC `HasAvoidingChromaticCardinal` is exactly plby
  `FTS.FGnonempty` (chromatic correspondence from `BridgeChromatic` plus the
  embedding equivalence).
-/

namespace FC1177

open Cardinal Set

/-! ### One bare edge family, two hypergraph types -/

/-- The bare edge family as an FC/mathlib hypergraph (full vertex set). -/
def fcHGOfEdgeSet {V : Type} (es : Set (Set V)) : Hypergraph V :=
  ⟨Set.univ, es, fun _ _ => Set.subset_univ _⟩

@[simp] theorem fcHGOfEdgeSet_edgeSet {V : Type} (es : Set (Set V)) :
    (fcHGOfEdgeSet es).edgeSet = es := rfl

/-- A bare edge family of 3-element sets as a FC uniform hypergraph. -/
def uniformOfEdgeSet {V : Type} (es : Set (Set V))
    (hunif : ∀ e ∈ es, (e : Set V).encard = 3) : UniformHypergraph V 3 :=
  ⟨fcHGOfEdgeSet es, rfl, hunif⟩

@[simp] theorem uniformOfEdgeSet_edgeSet {V : Type} (es : Set (Set V))
    (hunif : ∀ e ∈ es, (e : Set V).encard = 3) :
    (uniformOfEdgeSet es hunif).toHypergraph.edgeSet = es := rfl

@[simp] theorem mathlibHGToPlby_fcHG {V : Type} (es : Set (Set V)) :
    (mathlibHGToPlby (fcHGOfEdgeSet es)).edges = es := rfl

/-- Uniformity of a triple-system edge family, in FC (`encard`) vocabulary. -/
theorem edgeSet_encard_three_of_isTripleSystem {V : Type} {H : Erdos1177.Hypergraph V}
    (htri : H.IsTripleSystem) (e : Set V) (he : e ∈ H.edges) :
    (e : Set V).encard = 3 :=
  (ncard_eq_three_iff_encard_eq_three (e := e)).mpr (htri e he)

/-! ### Finite uniform hypergraph -> plby FTS -/

/-- A finite `3`-uniform hypergraph as a plby finite triple system: over a
finite vertex type the edge set is a finite family of `Finset`-sized edges,
and uniformity gives the three-vertex condition. -/
noncomputable def ftsOfUniform {W : Type} [Fintype W] (G : UniformHypergraph W 3) :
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

@[simp] theorem ftsOfUniform_edges {W : Type} [Fintype W]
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

/-- The edge set of `uniformOfFTS F`: exactly the coerced finset edges. -/
@[simp] theorem uniformHG_edgeSet {F : Erdos1177.FTS} :
    (uniformOfFTS F).toHypergraph.edgeSet =
      Set.image (fun t : Finset F.V => (t : Set F.V)) (F.edges : Set (Finset F.V)) := by
  show {e | ∃ a ∈ (F.edges : Set (Finset F.V)), (a : Set F.V) = e} =
      Set.image (fun t : Finset F.V => (t : Set F.V)) (F.edges : Set (Finset F.V))
  ext e
  simp [Set.mem_setOf, Set.mem_image]

/-! ### Appearance = embedding -/

/-- Appearance only sees the edge set: two uniform hypergraphs on the same
vertex type with equal edge sets appear identically in the host `X`. -/
theorem appears_congr_left {W V : Type} (F F' : UniformHypergraph W 3)
    (X : UniformHypergraph V 3)
    (h : F.toHypergraph.edgeSet = F'.toHypergraph.edgeSet) :
    (F.Appears X ↔ F'.Appears X) := by
  refine ⟨fun ⟨φ, hφ, happ⟩ => ⟨φ, hφ, fun y hy => ?_⟩,
    fun ⟨φ, hφ, happ⟩ => ⟨φ, hφ, fun y hy => ?_⟩⟩
  · obtain ⟨e, he, rfl⟩ := Hypergraph.mem_edgeSet_image.mp hy
    exact Hypergraph.mem_edgeSet_image.mpr ⟨e, h ▸ he, rfl⟩
  · obtain ⟨e, he, rfl⟩ := Hypergraph.mem_edgeSet_image.mp hy
    exact Hypergraph.mem_edgeSet_image.mpr ⟨e, h.symm ▸ he, rfl⟩

/-- Round trip: converting a finite uniform hypergraph to an `FTS` and back
preserves the edge set. -/
theorem ftsUniform_roundTrip {W : Type} [Fintype W] (G : UniformHypergraph W 3) :
    (uniformOfFTS (ftsOfUniform G)).toHypergraph.edgeSet = G.toHypergraph.edgeSet := by
  have hmem : ∀ e : Set W, e ∈ (uniformOfFTS (ftsOfUniform G)).toHypergraph.edgeSet ↔
      ∃ t ∈ (ftsOfUniform G).edges, (t : Set W) = e := by
    intro e
    show e ∈ {e | ∃ a ∈ ((ftsOfUniform G).edges : Set (Finset W)), (a : Set W) = e} ↔ _
    simp [Set.mem_setOf]
  ext e
  constructor
  · intro h
    obtain ⟨t, ht, rfl⟩ := (hmem e).mp h
    exact (ftsOfUniform_edges G t).mp ht
  · intro h
    have he3 : (e : Set W).encard = 3 := G.uniform e h
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Set.encard_eq_three.mp he3
    have hco : (({a, b, c} : Finset W) : Set W) = ({a, b, c} : Set W) := by
      ext x
      simp
    refine (hmem e).mpr ⟨({a, b, c} : Finset W), ?_, hco⟩
    rw [ftsOfUniform_edges]
    rw [← hco]
    exact h

/-- **Embedding/appearance identification (FTS-pattern form)**: plby
`FTS.Embeds` of `F` into the re-packed uniform host is exactly FC `Appears`
of `F` (as a uniform hypergraph) in the uniform host `X`. -/
theorem appears_iff_embeds (F : Erdos1177.FTS) {V : Type}
    (X : UniformHypergraph V 3) :
    F.Embeds (mathlibHGToPlby X.toHypergraph) ↔ (uniformOfFTS F).Appears X := by
  constructor
  · rintro ⟨φ, hφ, hall⟩
    refine ⟨φ, hφ, fun y hy => ?_⟩
    obtain ⟨e, he, rfl⟩ := Hypergraph.mem_edgeSet_image.mp hy
    rw [uniformHG_edgeSet] at he
    obtain ⟨t, ht, rfl⟩ := he
    exact hall t ht
  · rintro ⟨φ, hφ, happ⟩
    refine ⟨φ, hφ, fun y hy => ?_⟩
    obtain ⟨e, he, rfl⟩ := Hypergraph.mem_edgeSet_image.mp hy
    rw [uniformHG_edgeSet] at he
    obtain ⟨t, ht, rfl⟩ := he
    exact happ t ht

/-- **Embedding/appearance identification (FC-pattern form)**: FC `Appears` of
the finite uniform hypergraph `G` in the uniform host `X` is exactly plby
`FTS.Embeds` of the converted `G` into the re-packed host. -/
theorem appears_iff_embeds_fts {W : Type} [Fintype W] (G : UniformHypergraph W 3)
    {V : Type} (X : UniformHypergraph V 3) :
    G.Appears X ↔ (ftsOfUniform G).Embeds (mathlibHGToPlby X.toHypergraph) :=
  (appears_congr_left G (uniformOfFTS (ftsOfUniform G)) X (ftsUniform_roundTrip G)).symm.trans
    (appears_iff_embeds (ftsOfUniform G) X)

/-! ### The vocabulary identification -/

/-- **Vocabulary identification**: FC's `HasAvoidingChromaticCardinal` of a
finite uniform hypergraph is exactly plby's `FTS.FGnonempty` of its converted
finite triple system. -/
theorem hacc_iff_FGnonempty {W : Type} [Fintype W] (G : UniformHypergraph W 3)
    {κ : Cardinal} :
    G.HasAvoidingChromaticCardinal κ ↔ (ftsOfUniform G).FGnonempty κ := by
  constructor
  · rintro ⟨V, decV, X, hX, hnot⟩
    have htri' : (mathlibHGToPlby X.toHypergraph).IsTripleSystem := by
      intro e he
      exact (ncard_eq_three_iff_encard_eq_three (e := e)).mpr (X.uniform e he)
    have hchrom' : (mathlibHGToPlby X.toHypergraph).HasChromatic κ :=
      hasChromatic_of_chromaticCardinal_eq (X := X) hX
    refine ⟨V, mathlibHGToPlby X.toHypergraph, htri', hchrom', ?_⟩
    rintro hem
    exact hnot ((appears_iff_embeds_fts G X).mpr hem)
  · rintro ⟨V, H, htri, hchrom, hnot⟩
    have hu : ∀ e ∈ H.edges, (e : Set V).encard = 3 :=
      edgeSet_encard_three_of_isTripleSystem htri
    let Xu : UniformHypergraph V 3 := uniformOfEdgeSet H.edges hu
    refine ⟨V, Classical.decEq V, Xu, chromaticCardinal_eq_of_hasChromatic (X := Xu) hchrom, ?_⟩
    rintro happ
    exact hnot ((appears_iff_embeds_fts G Xu).mp happ)

end FC1177
