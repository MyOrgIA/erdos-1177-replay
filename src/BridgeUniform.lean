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
* `univEdges` + `ftsOfUniform`: a finite uniform hypergraph as an `FTS`, built
  through the syntactically-clean helper `univEdges` (all membership reasoning
  happens in `W` vocabulary; the `FTS.V = W` definitional unfolding never has
  to be solved by the elaborator);
* `appears_iff_embeds` / `appears_iff_embeds_fts`: FC `Appears` is exactly
  plby `FTS.Embeds` under the re-packings (pattern first, host second);
* `hacc_iff_FGnonempty`: FC `HasAvoidingChromaticCardinal` is exactly plby
  `FTS.FGnonempty` (chromatic correspondence from `BridgeChromatic` plus the
  embedding equivalence).
-/

namespace FC1177

open Cardinal Set
open scoped Classical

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
  (ncard_eq_three_iff_encard_eq_three (e := e)).mp (htri e he)

/-! ### Finite uniform hypergraph -> plby FTS -/

/-- The finite edge family of a finite uniform hypergraph, as finsets: over a
finite vertex type, FC uniformity forces every edge to be a finite 3-element
set, so the edge family is exactly the finsets whose coercion is an edge. -/
noncomputable def univEdges {W : Type} [Fintype W] (G : UniformHypergraph W 3) :
    Finset (Finset W) :=
  (Finset.univ : Finset (Finset W)).filter (fun e => (e : Set W) ∈ G.edgeSet)

@[simp] theorem univEdges_mem {W : Type} [Fintype W] (G : UniformHypergraph W 3)
    (e : Finset W) : e ∈ univEdges G ↔ (e : Set W) ∈ G.edgeSet := by
  rw [univEdges, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ e, h⟩⟩

/-- A finite `3`-uniform hypergraph as a plby finite triple system. The edges
are `univEdges G`; the helper keeps every membership statement in `W`
vocabulary so no defeq between `FTS.V` and `W` reaches the elaborator. -/
noncomputable def ftsOfUniform {W : Type} [Fintype W] (G : UniformHypergraph W 3) :
    Erdos1177.FTS where
  V := W
  edges := univEdges G
  card3 := by
    intro e he
    rw [univEdges_mem] at he
    have hu : (e : Set W).encard = (3 : ℕ∞) := G.uniform e he
    have h2 : (e : Set W).encard = (e.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard e
    have key : (e.card : ℕ∞) = (3 : ℕ∞) := by rw [← h2, hu]
    exact ENat.natCast_inj.mp key

/-- Membership in `ftsOfUniform G` is membership in `univEdges G` (the
definitional unfolding made explicit, for rewriting under the projection). -/
@[simp] theorem ftsOfUniform_univEdges {W : Type} [Fintype W]
    (G : UniformHypergraph W 3) : (ftsOfUniform G).edges = univEdges G := rfl

@[simp] theorem ftsOfUniform_edges {W : Type} [Fintype W]
    (G : UniformHypergraph W 3) (e : Finset W) :
    e ∈ (ftsOfUniform G).edges ↔ (e : Set W) ∈ G.edgeSet :=
  univEdges_mem G e

/-! ### plby FTS -> uniform hypergraph -/

/-- A plby finite triple system as a FC uniform hypergraph. -/
def uniformOfFTS (F : Erdos1177.FTS) : UniformHypergraph F.V 3 :=
  UniformHypergraph.ofFinset F.edges fun e he => F.card3 e he

/-- The edge set of `uniformOfFTS F`: exactly the coerced finset edges. -/
@[simp] theorem uniformHG_edgeSet {F : Erdos1177.FTS} :
    (uniformOfFTS F).toHypergraph.edgeSet =
      Set.image (fun t : Finset F.V => (t : Set F.V)) (F.edges : Set (Finset F.V)) := by
  change {e | ∃ a ∈ (F.edges : Set (Finset F.V)), (a : Set F.V) = e} =
      Set.image (fun t : Finset F.V => (t : Set F.V)) (F.edges : Set (Finset F.V))
  ext e
  simp only [Set.mem_setOf_eq, Set.mem_image]

/-! ### Appearance = embedding -/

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
    refine ⟨φ, hφ, ?_⟩
    intro e he
    have hmem : φ '' (e : Set F.V) ∈ ((uniformOfFTS F).toHypergraph.image φ).edgeSet := by
      rw [Hypergraph.mem_edgeSet_image]
      refine ⟨(e : Set F.V), ?_, rfl⟩
      rw [uniformHG_edgeSet, Set.mem_image]
      exact ⟨e, by simpa using he, rfl⟩
    exact happ hmem

/-- **Embedding/appearance identification (FC-pattern form)**: FC `Appears` of
the finite uniform hypergraph `G` in the uniform host `X` is exactly plby
`FTS.Embeds` of the converted `G` into the re-packed host. -/
theorem appears_iff_embeds_fts {W : Type} [Fintype W] (G : UniformHypergraph W 3)
    {V : Type} (X : UniformHypergraph V 3) :
    G.Appears X ↔ (ftsOfUniform G).Embeds (mathlibHGToPlby X.toHypergraph) := by
  constructor
  · rintro ⟨φ, hφ, himg⟩
    refine ⟨φ, hφ, fun e he => ?_⟩
    rw [mathlibHGToPlby_edgeSet]
    exact himg (Hypergraph.image_mem_edgeSet_image ((univEdges_mem G e).mp he))
  · rintro ⟨f, hf, hall⟩
    refine ⟨f, hf, fun y hy => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Hypergraph.mem_edgeSet_image.mp hy
    have h3 : (a : Set W).encard = 3 := G.uniform a ha
    obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Set.encard_eq_three.mp h3
    have hfin : (({p, q, r} : Finset W) : Set W) = ({p, q, r} : Set W) := by
      ext x
      simp
    have hmem : ({p, q, r} : Finset W) ∈ (ftsOfUniform G).edges := by
      rw [ftsOfUniform_edges]
      rw [hfin]
      exact ha
    have hgoal := hall ({p, q, r} : Finset W) hmem
    change ({p, q, r} : Set W).image f ∈ X.toHypergraph.edgeSet
    rw [← hfin]
    exact hgoal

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