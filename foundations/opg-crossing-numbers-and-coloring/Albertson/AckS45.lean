import Albertson.Prop29

/-!
# Ackerman's Steps 4 and 5 (definitions and the general charge bound)

Step 4: a `1`-triangle `t` with `ch₃(t) < 0` receives `1/6` from a neighbour `g` with
`ch₃(g) > 0` if (a) `g` is not a `1`-quadrilateral or `ch₃(g) > 1/3`, or (b) `g` is a
`1`-quadrilateral with `ch₃(g) = 1/3` and the other neighbour of `t` is a `1`-triangle or a
`1`-quadrilateral with `ch₃ = 1/3`.  Step 5: a `1`-triangle with `ch₄ < 0` receives `1/6` from
its wedge-neighbour.  Charges are scaled by `3` (`ch₃ = 1/3` is `fch = 1`).

Main bound (`ch5_gen`): through each dart a face gives at most `1/3` if both ends are
crossings, at most `1/6` if exactly one end is real, nothing otherwise (Obs. 2.4, 2.12);
summed around a face this gives `ch₅(f) ≥ 2|f|/3 + |V(f)| − 4`.
Credit: Ackerman, Comput. Geom. 85 (2019), arXiv:1509.01932.
-/

set_option linter.unusedSectionVars false

open Finset Classical Equiv
noncomputable section

universe u

namespace OMA.AlbertsonFoundations.Maps.PMap

open Discharge2

variable (M : PMap.{u})

/-- `1`-quadrilateral. -/
def Q1 (d : M.D) : Prop := M.fs d = 4 ∧ M.fr d = 1

/-- Charge after Step 3 (scaled by `3`). -/
def ch3 (d : M.D) : ℚ := M.fch M.fl13 d

/-- The other non-inner dart of a `1`-triangle. -/
def oth (x : M.D) : M.D := if M.real (M.tail x) then M.succ (M.succ x) else M.succ x

/-- Step 4 receiving darts (`x` is a dart of `t` with one real end; the giver is `rev x`). -/
def R4 (x : M.D) : Prop :=
  M.Tri1 x ∧ ¬ M.Inner x ∧ M.ch3 x < 0 ∧ 0 < M.ch3 (M.rev x) ∧
    (¬ M.Q1 (M.rev x) ∨ 1 < M.ch3 (M.rev x) ∨
      (M.ch3 (M.rev x) = 1 ∧ (M.Tri1 (M.rev (M.oth x)) ∨
        (M.Q1 (M.rev (M.oth x)) ∧ M.ch3 (M.rev (M.oth x)) = 1))))

def fl4 (r g : M.D) : ℚ := if M.R4 r ∧ g = M.rev r then 1 / 6 else 0

def fl134 (r g : M.D) : ℚ := M.fl13 r g + M.fl4 r g

def ch4 (d : M.D) : ℚ := M.fch M.fl134 d

/-- Step 5 receivers (the inner dart of the `1`-triangle; the giver is its wedge end). -/
def R5 (r : M.D) : Prop := M.Tri1 r ∧ M.Inner r ∧ M.ch4 r < 0

def fl5 (r g : M.D) : ℚ := if M.R5 r ∧ g = M.wend r then 1 / 6 else 0

def fl1345 (r g : M.D) : ℚ := M.fl134 r g + M.fl5 r g

def ch5 (d : M.D) : ℚ := M.fch M.fl1345 d

variable {M}

/-! ### Generic lower bound -/

lemma fch_ge_of (fl : M.D → M.D → ℚ) (d : M.D) (w : M.D → ℚ)
    (hw : ∀ x ∈ orbitF M.succ d, 3 * ∑ r, fl r x ≤ w x)
    (hin : ∀ x ∈ orbitF M.succ d, 0 ≤ ∑ g, fl x g) :
    M.chg4 d - ∑ x ∈ orbitF M.succ d, w x ≤ M.fch fl d := by
  unfold fch
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, face_chg4, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 : 3 * ∑ x ∈ orbitF M.succ d, ∑ r, fl r x ≤ ∑ x ∈ orbitF M.succ d, w x := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hw
  have h2 : 0 ≤ ∑ x ∈ orbitF M.succ d, ∑ g, fl x g := Finset.sum_nonneg hin
  linarith

lemma sum_head_eq (d : M.D) :
    ∑ x ∈ orbitF M.succ d, (if M.real (M.head x) then (1 : ℚ) else 0) = M.fr d := by
  have : ∑ x ∈ orbitF M.succ d, (if M.real (M.head x) then (1 : ℚ) else 0) =
      ∑ x ∈ orbitF M.succ d, (if M.real (M.tail x) then (1 : ℚ) else 0) := by
    apply Finset.sum_nbij' (fun x => M.succ x) (fun x => M.succ⁻¹ x)
    · intro a ha; exact apply_mem_orbitF _ ha
    · intro a ha
      rw [mem_orbitF] at ha ⊢
      exact Perm.sameCycle_apply_right.mp (by simpa using ha)
    · intro a _; simp
    · intro a _; simp
    · intro a _; rw [head_eq_tail_succ]
  rw [this, ← Finset.sum_filter]; simp [fr]

/-- Weight of a dart: `1` (crossing–crossing), `1/2` (one real end), `0` (real–real). -/
def wt (x : M.D) : ℚ :=
  1 - (if M.real (M.tail x) then (1 : ℚ) else 0) / 2 - (if M.real (M.head x) then (1 : ℚ) else 0) / 2

lemma sum_wt (d : M.D) : ∑ x ∈ orbitF M.succ d, M.wt x = M.fs d - M.fr d := by
  unfold wt
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div,
    sum_head_eq, ← Finset.sum_filter]
  simp [fs, fr]; ring

/-! ### Elementary facts on receivers -/

lemma tri1_not_rr {x : M.D} (h : M.Tri1 x) : ¬ (M.real (M.tail x) ∧ M.real (M.head x)) := by
  rintro ⟨h1, h2⟩
  have := fr1_other h.2 h1 (n := 1) (by norm_num) (by rw [h.1]; norm_num)
  rw [pow_one, M.tail_succ] at this; exact this h2

lemma recv13_ch3 {k : ℕ} (hl : M.Local k) (hnp : M.NoParX) (hF3 : M.Faces3) {r : M.D}
    (h : M.Recv13 r) : 0 ≤ M.ch3 r := by
  unfold ch3
  have hf := recv_fs h
  rcases h with h0 | h1'
  · rw [(M.obs28 hl hnp hF3 r).2.2.2.2.2.1 h0]
  have h : M.Recv13 r := Or.inr h1'
  rw [M.fch13_eq hl hnp hF3 r (Or.inl hf)]
  have : 1 ≤ ((orbitF M.succ r).filter fun x => M.Recv13 x).card :=
    card_pos.mpr ⟨r, mem_filter.mpr ⟨self_mem_orbitF _ _, h⟩⟩
  have : (1 : ℚ) ≤ ((orbitF M.succ r).filter fun x => M.Recv13 x).card := by exact_mod_cast this
  unfold chg4; rw [hf, h1'.1.2]; push_cast; linarith

lemma fl13_nonneg (r g : M.D) : 0 ≤ M.fl13 r g := by unfold fl13; split_ifs <;> norm_num
lemma fl4_nonneg (r g : M.D) : 0 ≤ M.fl4 r g := by unfold fl4; split_ifs <;> norm_num
lemma fl5_nonneg (r g : M.D) : 0 ≤ M.fl5 r g := by unfold fl5; split_ifs <;> norm_num

lemma fl1345_nonneg (r g : M.D) : 0 ≤ M.fl1345 r g := by
  unfold fl1345 fl134
  have := fl13_nonneg (M := M) r g; have := fl4_nonneg (M := M) r g
  have := fl5_nonneg (M := M) r g; linarith

lemma fl134_nonneg (r g : M.D) : 0 ≤ M.fl134 r g := by
  unfold fl134
  have := fl13_nonneg (M := M) r g; have := fl4_nonneg (M := M) r g; linarith

/-- In Step 4 a face neither receives nor gives unless `ch₃ ≠ 0` appropriately; a Step-3
receiver has `ch₄ = ch₃ ≥ 0`. -/
lemma fl4_recv_zero {x : M.D} (h : 0 ≤ M.ch3 x) (g : M.D) : M.fl4 x g = 0 := by
  unfold fl4; rw [if_neg]; rintro ⟨h4, -⟩; linarith [h4.2.2.1]

lemma ch3_orbit {x y : M.D} (h : y ∈ orbitF M.succ x) : M.ch3 y = M.ch3 x := by
  unfold ch3 fch; rw [orbitF_eq _ h]

lemma fl4_give_zero {g : M.D} (h : M.ch3 g ≤ 0) (r : M.D) : M.fl4 r g = 0 := by
  unfold fl4; rw [if_neg]; rintro ⟨h4, rfl⟩; linarith [h4.2.2.2.1]

lemma ch4_eq_of {d : M.D} (h0 : 0 ≤ M.ch3 d) (h1 : M.ch3 d ≤ 0) : M.ch4 d = M.ch3 d := by
  unfold ch4 ch3 fch fl134
  apply Finset.sum_congr rfl; intro x hx
  have e1 : ∀ r, M.fl4 r x = 0 := fl4_give_zero (by rw [ch3_orbit hx]; exact h1)
  have e2 : ∀ g, M.fl4 x g = 0 := fl4_recv_zero (by rw [ch3_orbit hx]; exact h0)
  simp [e1, e2]

lemma recv13_not_r5 {k : ℕ} (hl : M.Local k) (hnp : M.NoParX) (hF3 : M.Faces3) {r : M.D}
    (h : M.Recv13 r) : ¬ M.R5 r := by
  rintro ⟨hT, -, h4⟩
  have h3 := recv13_ch3 hl hnp hF3 h
  have h3' : M.ch3 r ≤ 0 := by
    rcases (M.obs28 hl hnp hF3 r).2.2.2.2.2.2.1 hT with e | e <;> unfold ch3 <;> rw [e] <;> norm_num
  rw [ch4_eq_of h3 h3'] at h4; linarith

/-! ### Per-dart output bound (Obs. 2.4 + 2.12) -/

theorem out_le {k : ℕ} (hl : M.Local k) (hnp : M.NoParX) (hF3 : M.Faces3) (x : M.D) :
    3 * ∑ r, M.fl1345 r x ≤ M.wt x := by
  by_cases hI : M.Inner x
  · -- Steps 1, 3, 5 only; one receiver at most
    have hw : M.wt x = 1 := by unfold wt; rw [if_neg hI.1, if_neg hI.2]; norm_num
    rw [hw]
    have z4 : ∀ r, M.fl4 r x = 0 := by
      intro r; unfold fl4; rw [if_neg]; rintro ⟨h4, rfl⟩
      exact h4.2.1 (by have := M.inner_rev hI; rwa [M.rev_rev] at this)
    set S := univ.filter fun r => (M.Recv13 r ∨ M.R5 r) ∧ M.wend r = x
    have hS : S.card ≤ 1 := by
      rw [card_le_one]
      intro a ha b hb
      simp only [S, mem_filter, mem_univ, true_and] at ha hb
      have nq : ∀ {z}, (M.Recv13 z ∨ M.R5 z) → ¬ M.Quad0 z := by
        intro z hz hq; rcases hz with hz | hz
        · exact M.recv_nq hz hq
        · exact absurd (hq.1.symm.trans hz.1.1) (by norm_num)
      exact M.wend_inj (nq ha.1) (nq hb.1) (ha.2.trans hb.2.symm)
    have hle : ∀ r, M.fl1345 r x ≤ if r ∈ S then 1 / 3 else 0 := by
      intro r
      unfold fl1345 fl134 fl13 fl5; rw [z4]
      by_cases hr : r ∈ S
      · rw [if_pos hr]
        simp only [S, mem_filter, mem_univ, true_and] at hr
        rcases hr.1 with h13 | h5
        · have := recv13_not_r5 hl hnp hF3 h13
          rw [if_neg (show ¬ (M.R5 r ∧ x = M.wend r) from fun h => this h.1)]
          split_ifs <;> norm_num
        · have : ¬ M.Recv13 r := fun h => recv13_not_r5 hl hnp hF3 h h5
          rw [if_neg (show ¬ (M.Recv13 r ∧ x = M.wend r) from fun h => this h.1)]
          split_ifs <;> norm_num
      · rw [if_neg hr]
        simp only [S, mem_filter, mem_univ, true_and, not_and] at hr
        rw [if_neg, if_neg]
        · norm_num
        · rintro ⟨h5, rfl⟩; exact hr (Or.inr h5) rfl
        · rintro ⟨h13, rfl⟩; exact hr (Or.inl h13) rfl
    calc 3 * ∑ r, M.fl1345 r x ≤ 3 * ∑ r, (if r ∈ S then (1 : ℚ) / 3 else 0) := by
          gcongr with r; exact hle r
      _ = S.card := by rw [Finset.sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 := by exact_mod_cast hS
  · -- Step 4 only, from `rev x`
    have z13 : ∀ r, M.fl13 r x = 0 := by
      intro r; unfold fl13; rw [if_neg]; rintro ⟨h, rfl⟩
      exact hI (M.wend_inner (M.recv_nq h) (M.recv_inner h))
    have z5 : ∀ r, M.fl5 r x = 0 := by
      intro r; unfold fl5; rw [if_neg]; rintro ⟨h, rfl⟩
      have nq : ¬ M.Quad0 r := fun hq => absurd (hq.1.symm.trans h.1.1) (by norm_num)
      exact hI (M.wend_inner nq h.2.1)
    have hs : ∑ r, M.fl1345 r x = M.fl4 (M.rev x) x := by
      unfold fl1345 fl134; simp only [z13, z5, zero_add, add_zero]
      rw [Finset.sum_eq_single (M.rev x)]
      · intro b _ hb; unfold fl4; rw [if_neg]; rintro ⟨-, rfl⟩; exact hb (M.rev_rev b).symm
      · simp
    rw [hs]
    unfold fl4
    by_cases h4 : M.R4 (M.rev x)
    · rw [if_pos ⟨h4, (M.rev_rev x).symm⟩]
      have nrr := tri1_not_rr h4.1
      unfold wt
      rw [head_rev] at nrr
      have hx1 : M.real (M.tail x) ∨ M.real (M.head x) := by
        by_contra hc; push Not at hc; exact hI hc
      have e2 : M.tail (M.rev x) = M.head x := rfl
      rw [e2] at nrr
      by_cases a : M.real (M.tail x) <;> by_cases b : M.real (M.head x) <;> simp_all <;> norm_num
    · rw [if_neg (fun h => h4 h.1)]
      unfold wt
      split_ifs <;> norm_num

/-- **General bound after Step 5**: `ch₅(f) ≥ 2|f|/3 + |V(f)| − 4` (scaled). -/
theorem ch5_gen {k : ℕ} (hl : M.Local k) (hnp : M.NoParX) (hF3 : M.Faces3) (d : M.D) :
    2 * (M.fs d : ℚ) + 3 * M.fr d - 12 ≤ M.ch5 d := by
  have := fch_ge_of M.fl1345 d M.wt (fun x _ => out_le hl hnp hF3 x)
    (fun x _ => Finset.sum_nonneg fun g _ => fl1345_nonneg x g)
  rw [sum_wt] at this
  unfold chg4 at this; unfold ch5; linarith

end OMA.AlbertsonFoundations.Maps.PMap

#print axioms OMA.AlbertsonFoundations.Maps.PMap.out_le
#print axioms OMA.AlbertsonFoundations.Maps.PMap.ch5_gen
