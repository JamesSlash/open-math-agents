import Albertson.Density2

/-!
# Sanity checks for `KPlanarDensity V 2 5`

* `hyps_met`: if every two edges share a vertex, a crossing-minimal drawing meets all the
  hypotheses of `KPlanarDensity · 2 ·`. `K3_instance` checks this concretely for `K₃`, so the
  hypotheses are satisfiable by real drawings of a graph with edges.
* `cr_ge_three_m`: `density2` used unconditionally through `peel` (whose minimal drawings supply
  the good-drawing hypotheses): `cr(G) ≥ 3m − 12(n−2)` for every simple graph.
-/

open Finset Classical

universe u

namespace OMA.AlbertsonFoundations.Sanity2

open KPlanar

theorem hyps_met {V : Type u} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (hpair : ∀ e f : G.edgeFinset, e ≠ f → ∃ v, v ∈ e.1 ∧ v ∈ f.1) :
    ∃ D : OrdinaryPolygonalDrawing G, D.adjacentEdgeCrossingCount = 0 ∧ LensFree D ∧
      IsKPlanar D 2 ∧ D.crossingSet = ∅ := by
  obtain ⟨D, hD, hadj⟩ := NoAdjacentMinimalDrawing G
  have hcs : D.crossingSet = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨e, f, hef, he, hf⟩ := (D.crossingSet_spec p).mp hp
    have h0 := D.adjacentEdgeCrossingCount_eq
    rw [hadj, eq_comm, card_eq_zero] at h0
    have hmem : p ∈ D.crossingSet.filter (fun p =>
        ∃ e₁ e₂ : G.edgeFinset, e₁ ≠ e₂ ∧ (∃ v : V, v ∈ e₁.1 ∧ v ∈ e₂.1) ∧
          p ∈ (D.edgeArc e₁).relativeInterior ∧ p ∈ (D.edgeArc e₂).relativeInterior) :=
      mem_filter.mpr ⟨hp, e, f, hef, hpair e f hef, he, hf⟩
    rw [h0] at hmem; exact notMem_empty _ hmem
  refine ⟨D, hadj, fun _ _ hef _ _ a b c d => GoodDrawing.lens_free D hD hef a b c d, ?_, hcs⟩
  intro g
  unfold edgeCrossings; rw [hcs]; simp

/-- A concrete instance: `K₃` (three edges) has a drawing meeting every hypothesis. -/
theorem K3_instance : ∃ D : OrdinaryPolygonalDrawing (⊤ : SimpleGraph (Fin 3)),
    D.adjacentEdgeCrossingCount = 0 ∧ LensFree D ∧ IsKPlanar D 2 := by
  have key : ∀ e f : Sym2 (Fin 3), ¬ e.IsDiag → ¬ f.IsDiag → e ≠ f →
      ∃ v, v ∈ e ∧ v ∈ f := by decide
  obtain ⟨D, h1, h2, h3, -⟩ := hyps_met (⊤ : SimpleGraph (Fin 3)) (fun e f hef => by
    have he := e.2; have hf := f.2
    rw [SimpleGraph.mem_edgeFinset] at he hf
    exact key e.1 f.1 (SimpleGraph.not_isDiag_of_mem_edgeSet _ he)
      (SimpleGraph.not_isDiag_of_mem_edgeSet _ hf) (fun h => hef (Subtype.ext h)))
  exact ⟨D, h1, h2, h3⟩

/-- `density2` applied to the `K₃` instance: `3 ≤ 5·(3−2)`. -/
example : ((⊤ : SimpleGraph (Fin 3)).edgeFinset.card : ℝ) ≤ 5 * ((Fintype.card (Fin 3) : ℝ) - 2) := by
  obtain ⟨D, h1, h2, h3⟩ := K3_instance
  exact Density2.density2 _ D h1 h2 h3 (by simp)

/-- **Unconditional use of `density2`** through the peel: `cr(G) ≥ 3m − 12(n−2)`. -/
theorem cr_ge_three_m {V : Type u} [Fintype V] (hn : 3 ≤ Fintype.card V) (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    (3 : ℝ) * G.edgeFinset.card - 12 * ((Fintype.card V : ℝ) - 2) ≤ CrossingNumber G := by
  have := peel 2 2 7 5 (by norm_num) hn
    (fun H _ => by have := Density1.cr_ge_two_m hn H; linarith) Density2.density2 G
  push_cast at this; linarith

end OMA.AlbertsonFoundations.Sanity2

#print axioms OMA.AlbertsonFoundations.Sanity2.K3_instance
#print axioms OMA.AlbertsonFoundations.Sanity2.cr_ge_three_m
