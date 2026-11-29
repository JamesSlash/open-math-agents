import Tablet.ConnectedEulerFormula
import Tablet.FaceDegreeLowerBound
import Tablet.PlaneFaceDataExists
import Tablet.DartSuccessorPreservesFace

/-!
# Discharging on a plane graph with real and dummy vertices

Let `P` be a connected plane graph (Pegden's `PlaneFaceData`) whose vertices are marked
*real* (`R`) or *dummy*, with no edge joining two dummies. Count each face's darts by type.
The real–dummy darts in a face come in pairs, because the face successor maps a dart ending
at a dummy to a dart starting there. Since each face has at least 3 darts, a face with `u`
real–real darts and `h` mixed darts satisfies `6u + 5h ≥ 16`. Euler's formula then gives

  `4·e_RR + 6·e_RD ≤ 16·|V(P)| − 32`.

Applied to the planarization of a 1-planar drawing (dummies are crossings, each of degree 4),
this is exactly the 1-planar density bound `m ≤ 4(n−2)`.
-/

set_option linter.unusedSectionVars false

open Finset

namespace OMA.AlbertsonFoundations.PlaneCharge

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Mixed (real–dummy) edges: those not having both ends real. -/
theorem plane_charge (P : SimpleGraph W) [Fintype P.edgeSet] [DecidableRel P.Adj]
    (D : OrdinaryPolygonalDrawing P) (hD : D.crossingSet.card = 0)
    (R : W → Prop) [DecidablePred R]
    (hNN : ∀ u v, P.Adj u v → R u ∨ R v)
    (hconn : P.Connected) (hn : 3 ≤ Fintype.card W) (hm : 0 < P.edgeFinset.card) :
    4 * (P.edgeFinset.filter fun e => ∀ v ∈ e, R v).card +
        6 * (P.edgeFinset.filter fun e => ¬ ∀ v ∈ e, R v).card + 32 ≤
      16 * Fintype.card W := by
  obtain ⟨A⟩ := PlaneFaceDataExists.{_, 0} P D hD
  letI : Fintype A.Face := A.faceFintype
  classical
  let RR : P.Dart → Prop := fun d => R d.toProd.1 ∧ R d.toProd.2
  let SF : A.Face → Finset P.Dart := fun F => univ.filter fun d => A.leftFace d = F
  have hdeg : ∀ F, A.faceDegree F = (SF F).card := by
    intro F; rw [A.faceDegree_eq F, Fintype.card_subtype]
  have hlow := FaceDegreeLowerBound P D hD A hconn hn hm
  have hsucc := (DartSuccessorPreservesFace P D hD A).1
  -- dummy-tail darts and dummy-head darts of a face are equinumerous
  have heq : ∀ F, ((SF F).filter fun d => ¬ R d.toProd.2).card =
      ((SF F).filter fun d => ¬ R d.toProd.1).card := by
    intro F
    refine card_bij (fun d _ => A.successor d) ?_ ?_ ?_
    · intro d hd
      simp only [SF, mem_filter, mem_univ, true_and] at hd ⊢
      exact ⟨by rw [hsucc]; exact hd.1, by rw [A.successor_tail]; exact hd.2⟩
    · intro a _ b _ h; exact A.successor.injective h
    · intro d hd
      refine ⟨A.successor.symm d, ?_, by simp⟩
      simp only [SF, mem_filter, mem_univ, true_and] at hd ⊢
      have h1 : A.leftFace (A.successor (A.successor.symm d)) = F := by simpa using hd.1
      rw [hsucc] at h1
      refine ⟨h1, ?_⟩
      have := A.successor_tail (A.successor.symm d)
      rw [Equiv.apply_symm_apply] at this
      rw [← this]; exact hd.2
  -- per-face inequality
  have hface : ∀ F, 16 ≤ 6 * ((SF F).filter RR).card + 5 * ((SF F).filter fun d => ¬ RR d).card := by
    intro F
    have hsplit := card_filter_add_card_filter_not (s := SF F) RR
    have h3 := hlow F
    rw [hdeg] at h3
    -- mixed darts = dummy-head + dummy-tail
    have hmix : ((SF F).filter fun d => ¬ RR d).card =
        ((SF F).filter fun d => ¬ R d.toProd.2).card +
          ((SF F).filter fun d => ¬ R d.toProd.1).card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext d
        simp only [mem_filter, mem_union, RR]
        have := hNN _ _ d.adj
        tauto
      · rw [disjoint_filter]; intro d _ h1 h2
        rcases hNN _ _ d.adj with h | h <;> contradiction
    rw [hmix, heq F] at hsplit ⊢
    omega
  -- sum over faces
  have hsumRR : ∑ F, ((SF F).filter RR).card = (univ.filter RR).card := by
    rw [card_eq_sum_card_fiberwise (f := fun d => A.leftFace d) (t := univ) (by simp)]
    refine sum_congr rfl fun F _ => ?_
    congr 1; ext d; simp [SF, and_comm]
  have hsumM : ∑ F, ((SF F).filter fun d => ¬ RR d).card = (univ.filter fun d => ¬ RR d).card := by
    rw [card_eq_sum_card_fiberwise (f := fun d => A.leftFace d) (t := univ) (by simp)]
    refine sum_congr rfl fun F _ => ?_
    congr 1; ext d; simp [SF, and_comm]
  -- darts of a type are twice the edges of that type
  have hdarts : ∀ (p : Sym2 W → Prop) [DecidablePred p],
      (univ.filter fun d : P.Dart => p d.edge).card = 2 * (P.edgeFinset.filter p).card := by
    intro p _
    rw [card_eq_sum_card_fiberwise (f := fun d : P.Dart => d.edge) (t := P.edgeFinset.filter p)]
    · rw [mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun e he => ?_
      rw [mem_filter, SimpleGraph.mem_edgeFinset] at he
      have := P.dart_edge_fiber_card e he.1
      rw [← this]; congr 1; ext d
      simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      intro h; rw [h]; exact he.2
    · intro d hd
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, Set.mem_ofPred_eq] at hd
      simp only [coe_filter, Set.mem_setOf_eq, Set.mem_ofPred_eq, SimpleGraph.mem_edgeFinset]
      exact ⟨d.edge_mem, hd⟩
  have hRRe : (univ.filter RR).card = 2 * (P.edgeFinset.filter fun e => ∀ v ∈ e, R v).card := by
    rw [← hdarts]; congr 1; ext d
    simp only [mem_filter, mem_univ, true_and, RR, SimpleGraph.Dart.edge, Sym2.mem_iff]
    constructor
    · rintro ⟨h1, h2⟩ v (rfl | rfl) <;> assumption
    · intro h; exact ⟨h _ (Or.inl rfl), h _ (Or.inr rfl)⟩
  have hMe : (univ.filter fun d => ¬ RR d).card =
      2 * (P.edgeFinset.filter fun e => ¬ ∀ v ∈ e, R v).card := by
    rw [← hdarts]; congr 1; ext d
    simp only [mem_filter, mem_univ, true_and, RR, SimpleGraph.Dart.edge, Sym2.mem_iff]
    constructor
    · rintro h h'; exact h ⟨h' _ (Or.inl rfl), h' _ (Or.inr rfl)⟩
    · rintro h ⟨h1, h2⟩; exact h (by rintro v (rfl | rfl) <;> assumption)
  have hsum : 16 * Fintype.card A.Face ≤
      6 * (2 * (P.edgeFinset.filter fun e => ∀ v ∈ e, R v).card) +
        5 * (2 * (P.edgeFinset.filter fun e => ¬ ∀ v ∈ e, R v).card) := by
    have := sum_le_sum fun F (_ : F ∈ univ) => hface F
    rw [sum_const, card_univ, smul_eq_mul, sum_add_distrib, ← mul_sum, ← mul_sum,
      hsumRR, hsumM, hRRe, hMe] at this
    linarith
  have hE := ConnectedEulerFormula P D hD A hconn
  have hsplitE := card_filter_add_card_filter_not (s := P.edgeFinset) fun e => ∀ v ∈ e, R v
  omega

end OMA.AlbertsonFoundations.PlaneCharge

#print axioms OMA.AlbertsonFoundations.PlaneCharge.plane_charge
