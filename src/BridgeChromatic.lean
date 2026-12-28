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
some edge exists the vertex type is inhabited and the identity coloring is
proper; if there are no edges the empty function is proper. -/
theorem colorableSet_nonempty {V : Type u} (X : UniformHypergraph V 3) :
    (colorableSet X).Nonempty := by
  by_cases hV : Nonempty V
  · obtain ⟨v⟩ := hV
    refine ⟨#, v, rfl, id, fun e he => ?_⟩
    have hpos : (0 : ℕ∞) < ∅.encard := by
      have hp : (0 : ℕ∞) < e.encard := Set.encard_pos.mpr (by norm_num)
      rw [X.uniform e he] at hp
      exact hp
    rw [Set.encard_empty] at hpos
    exact absurd hpos (by decide)
  ·    refine ⟨0, ⟨fun x => hV ⟨x⟩⟩, fun _ => Fin.elim0, ?_⟩
    intro e he
    have hpos : (0 : ℕ∞) < ∅.encard := by
      have hp : (0 : ℕ∞) < e.encard := Set.encard_pos.mpr (by norm_num)
      rw [X.uniform e he] at hp
      exact hp
    rw [Set.encard_empty] at hpos
    exact absurd hpos (by decide)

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