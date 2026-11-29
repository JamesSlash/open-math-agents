/-
# Kleitman's theorem for `K_{5,n}` (the hypothesis `KleitmanHyp` of the foundations)

Route: Kleitman (1970), in the parity form of Sadhu's write-up: a drawing of `K_{5,n}` without
adjacent crossings gives parity data `KP` (`KAsm2`), whose total is at most twice the number of
crossings (`KAsm3`) and at least `2 Z(5,n)` (`KP.bound`, finite check in `KCoreChk`).
-/
import AlbertsonK.KAsm3
import Albertson.Sampling
import Tablet.NoAdjacentMinimalDrawing

open Set Filter Topology Schoenflies OMA.S_opg_crossing_numbers_and_coloring Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace AlbertsonK

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [Fintype H.edgeSet]
  {D : OrdinaryPolygonalDrawing H} {B : Finset V}

namespace KS

variable (S : KS D B) {R : ℝ} (hR : Rad D R) (δ : Plane) (hadj : D.adjacentEdgeCrossingCount = 0)
  (hG : S.Good hadj δ)

include hG in
theorem T_le : (S.kp hR δ hadj hG).toKD.T univ ≤ 2 * D.crossingSet.card := by
  set A : B → B → ℕ := fun u v => ∑ q ∈ range 10, S.Q δ u (ix (bi q)) v (ix (bj q)) with hA
  have hT : (S.kp hR δ hadj hG).toKD.T univ =
      ∑ v, ∑ u ∈ univ.erase v, A u v + ∑ v, ∑ u ∈ univ.erase v, A v u := by
    simp only [KD.T, KD.cr, KP.toKD, KP.y, kp, Xf, hA, sum_add_distrib]
  have hN : ∑ v, ∑ u ∈ univ.erase v, A u v = ∑ x ∈ Idx B, S.F1 δ x := by
    rw [Idx, sum_sigma]; refine sum_congr rfl fun v _ => ?_; rw [sum_product]; rfl
  rw [hT, ← swap2 A, hN]
  have := S.N_le δ hadj hG
  omega

end KS

open OMA.AlbertsonFoundations.Sampling in
/-- **Kleitman's theorem** for `K_{5,n}`: `cr(K_{5,n}) ≥ Z(5,n)`. -/
theorem kleitmanHyp (W : Type*) [Fintype W] : KleitmanHyp W := by
  classical
  intro A B hAB hA
  obtain ⟨D, hD, hadj⟩ := NoAdjacentMinimalDrawing (bip A B)
  let e : Fin 5 ≃ A := ((A.equivFin).trans (finCongr hA)).symm
  have hfA : ∀ i, (e i).1 ∈ A := fun i => (e i).2
  have hne : ∀ u ∈ B, ∀ i, u ≠ (e i).1 := fun u hu i h =>
    Finset.disjoint_left.1 hAB (h ▸ hfA i) hu
  have hmem : ∀ (u : B) i, s(u.1, (e i).1) ∈ (bip A B).edgeFinset := fun u i => by
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, bip_adj]
    exact ⟨hne u.1 u.2 i, Or.inr ⟨hfA i, u.2⟩⟩
  let S : KS D B :=
    { f := fun i => (e i).1
      hf := fun i j h => e.injective (Subtype.ext h)
      E := fun u i => ⟨s(u.1, (e i).1), hmem u i⟩
      hE := fun u i => rfl
      hWB := fun u i => hne u.1 u.2 i }
  obtain ⟨R, hR0, hRf⟩ := exists_R D
  have hR : Rad D R := ⟨hR0, hRf⟩
  obtain ⟨δ, hG⟩ := S.exists_good hadj
  have h1 := (S.kp hR δ hadj hG).bound univ
  have h2 := S.T_le hR δ hadj hG
  rw [card_univ, Fintype.card_coe] at h1
  have h3 : Z5 B.card ≤ CrossingNumber (bip A B) := by
    rw [← hD]; change Z5k B.card ≤ _; omega
  exact_mod_cast h3

end AlbertsonK

#print axioms AlbertsonK.kleitmanHyp
