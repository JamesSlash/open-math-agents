import Albertson.PermCount

/-!
# Repeated vertices on faces give cut vertices (map level)

For a planar combinatorial map (`Euler`), if a face visits a vertex `w` twice then `w`
is a cut vertex: splitting the rotation at `w` along the two visits increases both the
vertex and the face counts, and the genus bound (`PermCount.genus_bound'`) forces the
map to fall apart.  This is the combinatorial core of Ackerman's Observation 2.2
(face boundaries are simple cycles when `M(G)` is 2-connected).
-/

set_option linter.unusedSectionVars false

open Finset Equiv Classical
noncomputable section

namespace OMA.AlbertsonFoundations.Maps

open PermCount

namespace PMap

variable (M : PMap.{u})

lemma rev_pow (d : M.D) : ∀ n : ℕ, (M.rev ^ n) d = d ∨ (M.rev ^ n) d = M.rev d := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    rcases ih with h | h <;> rw [h]
    · exact Or.inr rfl
    · exact Or.inl (M.rev_rev d)

lemma sc_rev (d e : M.D) : M.rev.SameCycle d e ↔ e = d ∨ e = M.rev d := by
  constructor
  · intro h
    obtain ⟨n, -, hn⟩ := h.exists_pow_eq'
    rw [← hn]; exact M.rev_pow d n
  · rintro (rfl | rfl)
    · exact Perm.SameCycle.refl _ _
    · exact Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ _)

lemma two_cyc_rev : 2 * cyc M.rev = Fintype.card M.D := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset M.D))
    (t := (univ : Finset (Quotient (Perm.SameCycle.setoid M.rev))))
    (f := fun d => Quotient.mk _ d) (fun _ _ => mem_univ _)
  rw [card_univ] at h
  rw [h, cyc, Fintype.card, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  symm
  apply Finset.sum_congr rfl
  intro q _
  induction q using Quotient.inductionOn with
  | h d0 =>
  have : (univ.filter fun d : M.D => Quotient.mk (Perm.SameCycle.setoid M.rev) d =
      Quotient.mk _ d0) = {d0, M.rev d0} := by
    ext d
    simp only [mem_filter, mem_univ, true_and, Quotient.eq, mem_insert, mem_singleton]
    change M.rev.SameCycle d d0 ↔ _
    rw [Perm.sameCycle_comm, sc_rev]
  rw [this, card_pair (M.rev_ne d0).symm]

lemma rot_pow_tail (d : M.D) : ∀ n : ℕ, M.tail ((M.rot ^ n) d) = M.tail d := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Perm.mul_apply, M.tail_rot, ih]

lemma cyc_rot (hdart : ∀ w, ∃ d, M.tail d = w)
    (hrc : ∀ d d', M.tail d = M.tail d' → M.rot.SameCycle d d') :
    cyc M.rot = Fintype.card M.W := by
  have hl : ∀ d d', M.rot.SameCycle d d' → M.tail d = M.tail d' := by
    intro d d' h
    obtain ⟨n, -, hn⟩ := h.exists_pow_eq'
    rw [← hn, rot_pow_tail]
  let f : Quotient (Perm.SameCycle.setoid M.rot) → M.W :=
    Quotient.lift M.tail (fun a b h => hl a b h)
  have hb : Function.Bijective f := by
    constructor
    · intro q1 q2 he
      induction q1 using Quotient.inductionOn with
      | h a =>
      induction q2 using Quotient.inductionOn with
      | h b => exact Quotient.sound (hrc a b he)
    · intro w
      obtain ⟨d, hd⟩ := hdart w
      exact ⟨Quotient.mk _ d, hd⟩
  exact Fintype.card_of_bijective hb

/-- One step of a walk in the map that does not turn at `w`. -/
def avoid (w : M.W) (d e : M.D) : Prop := e = M.rev d ∨ (M.tail d ≠ w ∧ e = M.rot d)

/-- **Repeated face vertex ⇒ cut vertex.**  If the face through `x` returns to the vertex
`w = tail x` at a different dart `y`, then two darts leaving vertices other than `w`
cannot be joined by a walk that never turns at `w`. -/
theorem face_rep_cut (he : M.Euler) (hdart : ∀ w, ∃ d, M.tail d = w)
    (hrc : ∀ d d', M.tail d = M.tail d' → M.rot.SameCycle d d')
    (hnl : ∀ d, M.tail d ≠ M.head d)
    {x y : M.D} (hxy : x ≠ y) (ht : M.tail x = M.tail y) (hf : M.succ.SameCycle x y) :
    ∃ d1 d2, M.tail d1 ≠ M.tail x ∧ M.tail d2 ≠ M.tail x ∧
      ¬ Relation.EqvGen (M.avoid (M.tail x)) d1 d2 := by
  set w := M.tail x with hw
  set rot' := swap x y * M.rot with hrot'
  have h1 : cyc rot' = cyc M.rot + 1 := cyc_swap_split _ hxy (hrc x y ht)
  have hs : rot' * M.rev = swap x y * M.succ := by rw [hrot', mul_assoc]; rfl
  have h2 : cyc (rot' * M.rev) = cyc M.succ + 1 := by rw [hs]; exact cyc_swap_split _ hxy hf
  have g := genus_bound' rot' M.rev
  have hF : cyc M.succ = M.nfaces := rfl
  have hW := M.cyc_rot hdart hrc
  have hD := M.two_cyc_rev
  unfold Euler at he
  have hc : 2 ≤ comp rot' M.rev := by omega
  obtain ⟨q1, q2, hq⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card
    (Quotient (conn rot' M.rev)) by unfold comp at hc; omega)
  induction q1 using Quotient.inductionOn with
  | h a0 =>
  induction q2 using Quotient.inductionOn with
  | h b0 =>
  have hab : ¬ conn rot' M.rev a0 b0 := fun h => hq (Quotient.sound h)
  have pick : ∀ a : M.D, ∃ d, conn rot' M.rev a d ∧ M.tail d ≠ w := by
    intro a
    by_cases ha : M.tail a = w
    · refine ⟨M.rev a, conn_b _ _ a, ?_⟩
      rw [← ha]; exact (hnl a).symm
    · exact ⟨a, (conn rot' M.rev).refl a, ha⟩
  obtain ⟨d1, c1, t1⟩ := pick a0
  obtain ⟨d2, c2, t2⟩ := pick b0
  refine ⟨d1, d2, t1, t2, fun hg => hab ?_⟩
  have key : ∀ d e, Relation.EqvGen (M.avoid w) d e → Relation.EqvGen (gen rot' M.rev) d e := by
    intro d e hg
    induction hg with
    | rel d e hde =>
      rcases hde with rfl | ⟨hdw, rfl⟩
      · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
      · have hx : M.rot d ≠ x := fun h => hdw (by rw [← M.tail_rot, h])
        have hy : M.rot d ≠ y := fun h => hdw (by rw [← M.tail_rot, h, ← ht])
        refine Relation.EqvGen.rel _ _ (Or.inl ?_)
        rw [hrot', Perm.mul_apply, swap_apply_of_ne_of_ne hx hy]
    | refl d => exact Relation.EqvGen.refl _
    | symm d e _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans d e f _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have : conn rot' M.rev d1 d2 := key d1 d2 hg
  exact (conn rot' M.rev).trans c1 ((conn rot' M.rev).trans this ((conn rot' M.rev).symm c2))

end PMap

end OMA.AlbertsonFoundations.Maps

#print axioms OMA.AlbertsonFoundations.Maps.PMap.face_rep_cut
