/-
# Joins of graphs and additivity of the chromatic number (module 1)

Used in Gallai's decomposition (T. Gallai, Kritische Graphen II, 1963) as applied in
A. Sadhu, "A Proof of Albertson's Conjecture" (arXiv:2609.01682v3), Lemma 2.5.
Mathlib has the disjoint union `G ⊕g H` but not the join.
-/
import AlbertsonComb.Critical

open Finset

namespace AlbertsonComb

variable {V W : Type*}

/-- The join `G ∨ H`: disjoint union plus all edges between the two sides. -/
def join (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V ⊕ W) where
  Adj x y := match x, y with
    | .inl a, .inl b => G.Adj a b
    | .inr a, .inr b => H.Adj a b
    | _, _ => True
  symm := ⟨by
    rintro (a|a) (b|b) h
    · exact G.adj_symm h
    · trivial
    · trivial
    · exact H.adj_symm h⟩
  loopless := ⟨by rintro (a|a) h; exact G.irrefl h; exact H.irrefl h⟩

variable {G : SimpleGraph V} {H : SimpleGraph W}

@[simp] lemma join_adj_inl_inl {a b : V} : (join G H).Adj (.inl a) (.inl b) ↔ G.Adj a b := Iff.rfl
@[simp] lemma join_adj_inr_inr {a b : W} : (join G H).Adj (.inr a) (.inr b) ↔ H.Adj a b := Iff.rfl
@[simp] lemma join_adj_inl_inr {a : V} {b : W} : (join G H).Adj (.inl a) (.inr b) := trivial
@[simp] lemma join_adj_inr_inl {a : W} {b : V} : (join G H).Adj (.inr a) (.inl b) := trivial

/-- Colouring a join: colourings of the sides with disjoint palettes. -/
theorem colorable_join_iff [Fintype V] [Fintype W] {n : ℕ} :
    (join G H).Colorable n ↔ ∃ a b, a + b ≤ n ∧ G.Colorable a ∧ H.Colorable b := by
  classical
  constructor
  · rintro ⟨c⟩
    let A := (Finset.univ : Finset V).image (fun x => c (.inl x))
    let B := (Finset.univ : Finset W).image (fun y => c (.inr y))
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      rintro _ ha hb
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hb
      exact c.valid (join_adj_inl_inr (G := G) (H := H) (a := x) (b := y)) hy.symm
    refine ⟨A.card, B.card, ?_, ?_, ?_⟩
    · rw [← Finset.card_union_of_disjoint hdisj]
      simpa using Finset.card_le_univ (A ∪ B)
    · have := (SimpleGraph.Coloring.mk (G := G) (fun x => (⟨c (.inl x), by simp [A]⟩ : A))
        (fun {x y} h hxy => c.valid (show (join G H).Adj (.inl x) (.inl y) from h)
          (congrArg Subtype.val hxy))).colorable
      simpa using this
    · have := (SimpleGraph.Coloring.mk (G := H) (fun y => (⟨c (.inr y), by simp [B]⟩ : B))
        (fun {x y} h hxy => c.valid (show (join G H).Adj (.inr x) (.inr y) from h)
          (congrArg Subtype.val hxy))).colorable
      simpa using this
  · rintro ⟨a, b, hab, ⟨cG⟩, ⟨cH⟩⟩
    let c : (join G H).Coloring (Fin a ⊕ Fin b) := SimpleGraph.Coloring.mk
      (Sum.elim (fun x => .inl (cG x)) (fun y => .inr (cH y))) (by
        rintro (x|x) (y|y) h
        · simpa using cG.valid h
        · simp
        · simp
        · simpa using cH.valid h)
    exact (by simpa using c.colorable : (join G H).Colorable (a + b)).mono hab

lemma exists_chromaticNumber_eq [Finite V] (G : SimpleGraph V) : ∃ a : ℕ, G.chromaticNumber = a :=
  ENat.ne_top_iff_exists.mp (SimpleGraph.chromaticNumber_ne_top_iff_exists.mpr
    ⟨_, (SimpleGraph.colorable_chromaticNumber_of_fintype G)⟩) |>.imp fun _ h => h.symm

/-- **Additivity**: `χ(G ∨ H) = χ(G) + χ(H)` for finite graphs. -/
theorem chromaticNumber_join [Fintype V] [Fintype W] :
    (join G H).chromaticNumber = G.chromaticNumber + H.chromaticNumber := by
  obtain ⟨a, ha⟩ := exists_chromaticNumber_eq G
  obtain ⟨b, hb⟩ := exists_chromaticNumber_eq H
  have hGa : G.Colorable a := SimpleGraph.chromaticNumber_le_iff_colorable.mp ha.le
  have hHb : H.Colorable b := SimpleGraph.chromaticNumber_le_iff_colorable.mp hb.le
  rw [ha, hb]
  apply le_antisymm
  · exact_mod_cast (colorable_join_iff.mpr ⟨a, b, le_rfl, hGa, hHb⟩).chromaticNumber_le
  · rw [show ((a : ℕ∞) + b) = ((a + b : ℕ) : ℕ∞) by push_cast; rfl,
      SimpleGraph.le_chromaticNumber_iff_colorable]
    intro m hm
    obtain ⟨a', b', hle, hG', hH'⟩ := colorable_join_iff.mp hm
    have h1 : (a : ℕ∞) ≤ a' := ha ▸ hG'.chromaticNumber_le
    have h2 : (b : ℕ∞) ≤ b' := hb ▸ hH'.chromaticNumber_le
    have := ENat.natCast_le_natCast.mp h1
    have := ENat.natCast_le_natCast.mp h2
    exact_mod_cast (show a + b ≤ m by omega)

end AlbertsonComb

#print axioms AlbertsonComb.colorable_join_iff
#print axioms AlbertsonComb.chromaticNumber_join
