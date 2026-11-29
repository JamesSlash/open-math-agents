import Albertson.Unresolve
import Albertson.KPlanar

/-!
# Good-drawing normalisation (closes audit gap G1)

* `minimal_no_adj`: in a crossing-minimal drawing, adjacent edges never cross.
* `lens_free`: in a crossing-minimal drawing, two edges cross at most once.
* `exists_good_minimal`: every graph has a crossing-minimal *good* drawing.

Proof of `lens_free`: if `e, f` meet at `x ≠ y`, resolve `x` (`Resolve.drawing`, one crossing
fewer); `y` is then a crossing of two pieces sharing the new vertex, so Pegden's
`AdjacentEdgeTailFreeReroute` and `NoAdjacentMinimalDrawing` give an adjacent-crossing-free
drawing of the resolved graph with `≤ cr − 2` crossings; unresolving (`Unresolve.drawing`)
gives a drawing of the original graph with `≤ cr − 1` crossings.
-/

set_option linter.unusedSectionVars false

open Classical
noncomputable section

namespace OMA.AlbertsonFoundations.GoodDrawing

open Resolve

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]

/-- A crossing-minimal drawing has no crossings between adjacent edges. -/
theorem minimal_no_adj (D : OrdinaryPolygonalDrawing G)
    (hmin : D.crossingSet.card = CrossingNumber G) : D.adjacentEdgeCrossingCount = 0 := by
  rw [D.adjacentEdgeCrossingCount_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro p hp ⟨e₁, e₂, hne, ⟨v, h1, h2⟩, p1, p2⟩
  obtain ⟨D', hD'⟩ := AdjacentEdgeTailFreeReroute G D e₁ e₂ v hne h1 h2 ⟨p, hp, p1, p2⟩
  have := Sampling.crossingNumber_le_card D'
  omega

/-- **Lens removal.** In a crossing-minimal drawing two distinct edges cross at most once. -/
theorem lens_free (D : OrdinaryPolygonalDrawing G) (hmin : D.crossingSet.card = CrossingNumber G)
    {e f : G.edgeFinset} (hef : e ≠ f) {x y : EuclideanSpace ℝ (Fin 2)}
    (hx₁ : x ∈ (D.edgeArc e).relativeInterior) (hx₂ : x ∈ (D.edgeArc f).relativeInterior)
    (hy₁ : y ∈ (D.edgeArc e).relativeInterior) (hy₂ : y ∈ (D.edgeArc f).relativeInterior) :
    x = y := by
  by_contra hxy
  have hadj := minimal_no_adj D hmin
  have hdisj : ∀ v, v ∈ e.1 → v ∉ f.1 := fun v hv hv' =>
    Unresolve.no_adj_gen D hadj hef hv hv' hx₁ hx₂
  have hxcs : x ∈ D.crossingSet := (D.crossingSet_spec x).mpr ⟨e, f, hef, hx₁, hx₂⟩
  obtain ⟨D1, hD1⟩ : ∃ D1, D1 = Resolve.drawing D hx₁ hx₂ hef hdisj := ⟨_, rfl⟩
  have hc1 : D1.crossingSet.card + 1 = D.crossingSet.card := by
    rw [hD1]; exact Finset.card_erase_add_one hxcs
  have harc : ∀ g, D1.edgeArc g = arc D e f hx₁ hx₂ g := by intro g; rw [hD1]; rfl
  -- lift `y` to pieces of `e` and `f`
  have newp : ∀ {g : E' e f} {h : G.edgeFinset}, owner e f g = h → (h = e ∨ h = f) →
      none ∈ g.1 := by
    intro g h ho hh
    by_cases hn : IsNew g.1
    · rw [nu_spec hn]; exact Sym2.mem_mk_left _ _
    · obtain ⟨o1, o2, -⟩ := oldE_spec hn
      have ho' : owner e f g = oldE hn := by unfold owner; rw [dif_neg hn]
      rw [ho'] at ho; subst ho
      rcases hh with h' | h'
      · exact (o1 (congrArg Subtype.val h')).elim
      · exact (o2 (congrArg Subtype.val h')).elim
  obtain ⟨ge, oe, re⟩ := lift D hx₁ hx₂ hef hdisj e hy₁ (Ne.symm hxy)
  obtain ⟨gf, of, rf⟩ := lift D hx₁ hx₂ hef hdisj f hy₂ (Ne.symm hxy)
  have hne : ge ≠ gf := fun h => hef (oe.symm.trans (h ▸ of))
  rw [← harc] at re rf
  have hycs : y ∈ D1.crossingSet := (D1.crossingSet_spec y).mpr ⟨ge, gf, hne, re, rf⟩
  obtain ⟨D2, hD2⟩ := AdjacentEdgeTailFreeReroute _ D1 ge gf none hne
    (newp oe (Or.inl rfl)) (newp of (Or.inr rfl)) ⟨y, hycs, re, rf⟩
  obtain ⟨D3, hD3, hadj3⟩ := NoAdjacentMinimalDrawing (H' G e.1 f.1)
  have h32 := Sampling.crossingNumber_le_card D2
  have hU := Unresolve.drawing_card D3 hadj3 hdisj hef
  have hCN := Sampling.crossingNumber_le_card (Unresolve.drawing D3 hadj3 hdisj hef)
  omega

/-- Lens-freeness in terms of per-edge crossing sets. -/
theorem lens_free_card (D : OrdinaryPolygonalDrawing G)
    (hmin : D.crossingSet.card = CrossingNumber G) {e f : G.edgeFinset} (hef : e ≠ f) :
    (KPlanar.edgeCrossings D e ∩ KPlanar.edgeCrossings D f).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [KPlanar.edgeCrossings, Finset.mem_inter, Finset.mem_filter] at ha hb
  exact lens_free D hmin hef ha.1.2 ha.2.2 hb.1.2 hb.2.2

/-- **Good-drawing normalisation.** Every graph has a crossing-minimal drawing in which adjacent
edges do not cross and any two edges cross at most once. -/
theorem exists_good_minimal (G : SimpleGraph V) [Fintype G.edgeSet] :
    ∃ D : OrdinaryPolygonalDrawing G, D.crossingSet.card = CrossingNumber G ∧
      D.adjacentEdgeCrossingCount = 0 ∧
      ∀ e f : G.edgeFinset, e ≠ f →
        (KPlanar.edgeCrossings D e ∩ KPlanar.edgeCrossings D f).card ≤ 1 := by
  obtain ⟨D, hD, -⟩ := NoAdjacentMinimalDrawing G
  exact ⟨D, hD, minimal_no_adj D hD, fun e f hef => lens_free_card D hD hef⟩

end OMA.AlbertsonFoundations.GoodDrawing

#print axioms OMA.AlbertsonFoundations.GoodDrawing.lens_free
#print axioms OMA.AlbertsonFoundations.GoodDrawing.exists_good_minimal
