import Mathlib
import FCVendored.Combinatorics.Hypergraph.Uniform
import ErdosProblems.Erdos1177.Lift
import BridgeConversions

/-!
# Bridge chromatic correspondence (increment 3)

FC's `UniformHypergraph.chromaticCardinal` is the `sInf` of the set of
cardinals `κ` admitting a proper coloring into a type of cardinality `κ`.
plby's `Hypergraph.HasChromatic H κ` says `H` is colourable by `κ` colours
and by no smaller one. This file identifies the two vocabularies:

* `colorableSet X` = FC's `sInf` argument, spelled out;
* `mem_colorableSet_iff_colorableBy`: membership in that set is exactly
  plby's `ColorableBy` of the re-packed hypergraph (a colour type of
  cardinality `κ` is the same as a colouring into `κ.out`, via
  `Cardinal.eq` / `Cardinal.mk_out`);
* `chromaticCardinal_eq_of_hasChromatic`: the easy direction —
  `HasChromatic` makes `κ` the least element of the set, hence the `sInf`.

The converse direction (attainment of the `sInf`, `chromaticCardinal = κ →
HasChromatic`) is increment 4.
-/

namespace FC1177

universe u

open Cardinal

/-- FC's `sInf` argument for `chromaticCardinal`, spelled out: the cardinals
`κ` such that some type `C` with `#C = κ` carries a proper coloring. -/
def colorableSet {V : Type u} (X : UniformHypergraph V 3) : Set Cardinal.{u} :=
  {κ | ∃ (C : Type u), #C = κ ∧ ∃ f : V → C, X.IsProperColoring f}

/-- Post-composition of a plby proper coloring with an injective map is a
proper coloring (colors can always be renamed injectively). -/
theorem properColoring_comp {V : Type u} {C D : Type*} {H : Erdos1177.Hypergraph V}
    {f : V → C} (hf : H.ProperColoring f) {g : C → D} (hg : Function.Injective g) :
    H.ProperColoring (g ∘ f) := by
  intro e he
  obtain ⟨x, hx, y, hy, hne⟩ := hf e he
  exact ⟨x, hx, y, hy, fun h => hne (hg h)⟩

/-- A color type of cardinality `κ` carrying an FC proper coloring is the same
as a plby coloring by `κ` colours (re-index along `C ≃ κ.out`). -/
theorem mem_colorableSet_iff_colorableBy {V : Type u} {X : UniformHypergraph V 3}
    {κ : Cardinal.{u}} :
    κ ∈ colorableSet X ↔ (mathlibHGToPlby X.toHypergraph).ColorableBy κ := by
  constructor
  · rintro ⟨C, hC, f, hf⟩
    have hmk : #C = #(κ.out) := hC.trans (Cardinal.mk_out κ).symm
    obtain ⟨e⟩ := Cardinal.eq.mp hmk
    refine ⟨e ∘ f, properColoring_comp ?_ e.injective⟩
    exact (mathlibHGToPlby_properColoring (Hm := X.toHypergraph)).mp hf
  · rintro ⟨c, hc⟩
    exact ⟨κ.out, Cardinal.mk_out κ, c,
      (mathlibHGToPlby_properColoring (Hm := X.toHypergraph)).mpr hc⟩

/-- The FC colorable-cardinal set is exactly the set of plby-colorable
cardinals of the re-packed hypergraph. -/
theorem colorableSet_eq {V : Type u} (X : UniformHypergraph V 3) :
    colorableSet X = {κ | (mathlibHGToPlby X.toHypergraph).ColorableBy κ} :=
  Set.ext fun _ => mem_colorableSet_iff_colorableBy

/-- **Easy direction**: if the re-packed hypergraph has plby chromatic number
`κ`, then FC's `chromaticCardinal` equals `κ` (`κ` is the least element of
the colorable set, hence its `sInf`). -/
theorem chromaticCardinal_eq_of_hasChromatic {V : Type u} {X : UniformHypergraph V 3}
    {κ : Cardinal.{u}} (h : (mathlibHGToPlby X.toHypergraph).HasChromatic κ) :
    X.chromaticCardinal = κ := by
  have hmem : κ ∈ colorableSet X := mem_colorableSet_iff_colorableBy.mpr h.1
  have hle : ∀ θ ∈ colorableSet X, κ ≤ θ := by
    intro θ hθ
    by_contra hlt
    exact h.2 θ (lt_of_not_ge hlt) (mem_colorableSet_iff_colorableBy.mp hθ)
  have hleast : IsLeast (colorableSet X) κ := ⟨hmem, hle⟩
  exact IsLeast.csInf_eq hleast

/-- The FC colorable-cardinal set of a `3`-uniform hypergraph is nonempty: if
the vertex type is inhabited the identity coloring is proper; if it is empty
every edge predicate is impossible and the empty coloring is proper. -/
theorem colorableSet_nonempty {V : Type u} (X : UniformHypergraph V 3) :
    (colorableSet X).Nonempty := by
  refine Set.nonempty_iff_ne_empty.mpr (fun hE => ?_)
  by_cases hV : Nonempty V
  · -- inhabited vertices: the identity coloring is proper (edges have ≥2 vertices)
    obtain ⟨v⟩ := hV
    have hprop : X.IsProperColoring (id : V → V) := by
      intro e he
      obtain ⟨a, b, c, hxy, hxz, hyz, he3⟩ := Set.encard_eq_three.mp (X.uniform e he)
      have ha : a ∈ e := by rw [he3]; simp
      have hb : b ∈ e := by rw [he3]; simp
      refine ⟨a, ha, b, hb, ?_⟩
      intro h
      exact hxy (Function.injective_id h)
    have key : (#V) ∈ colorableSet X := ⟨V, rfl, id, hprop⟩
    rw [hE] at key
    exact absurd key (Set.notMem_empty (Cardinal.mk V))
  · -- no vertices: no 3-element edge can exist, so every edge claim is absurd
    have hV0 : IsEmpty V := ⟨fun x => hV ⟨x⟩⟩
    haveI : IsEmpty V := hV0
    have e0 : V → PLift PEmpty := fun a => PLift.up (hV0.elim a)
    have hprop : X.IsProperColoring e0 := by
      intro e he
      have h3 : (e : Set V).encard = 3 := X.uniform e he
      obtain ⟨a, b, c, hxy, hxz, hyz, he3⟩ := Set.encard_eq_three.mp h3
      exact hV0.elim a
    have key : (0 : Cardinal.{u}) ∈ colorableSet X :=
      ⟨PLift PEmpty, Cardinal.mk_eq_zero _, e0, hprop⟩
    rw [hE] at key
    exact absurd key (Set.notMem_empty (Cardinal.mk V))

/-- **Hard direction**: if FC's `chromaticCardinal` of `X` is `κ`, then the
re-packed hypergraph has plby chromatic number `κ`. The `sInf` is attained
(`csInf_mem`: cardinals are well-founded under `<`). -/
theorem hasChromatic_of_chromaticCardinal_eq {V : Type u} {X : UniformHypergraph V 3}
    {κ : Cardinal.{u}} (h : X.chromaticCardinal = κ) :
    (mathlibHGToPlby X.toHypergraph).HasChromatic κ := by
  have hS : sInf (colorableSet X) = κ := h
  have hne : (colorableSet X).Nonempty := colorableSet_nonempty X
  have hin : κ ∈ colorableSet X := hS ▸ csInf_mem hne
  constructor
  · exact mem_colorableSet_iff_colorableBy.mp hin
  · intro θ hθ hcol
    have : κ ≤ θ := by
      rw [← hS]
      exact csInf_le' (mem_colorableSet_iff_colorableBy.mpr hcol)
    exact (not_le_of_gt hθ) this

end FC1177