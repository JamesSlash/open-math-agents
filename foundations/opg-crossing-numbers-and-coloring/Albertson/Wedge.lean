import Albertson.Ack4

/-!
# Wedges and wedge-neighbours (Ackerman, Observation 2.3)

Dart encoding.  For a dart `d` of a face `f₀`, the immediate neighbour across `d` is the face of
`rev d`; if that face is a `0`-quadrilateral, the opposite edge is `succ² (rev d)`.  So the wedge
is the iteration of the bijection `T = succ² ∘ rev`, stopped at the first index `i = wj d` with
`rev (Tⁱ d)` not in a `0`-quadrilateral; the wedge-neighbour receives through `wend d = rev (Tⁱ d)`.
Termination needs no crossing count: if every face met were a `0`-quadrilateral, periodicity of
`T` would put `d` itself in one.  Credit: Ackerman, Comput. Geom. 85 (2019), arXiv:1509.01932.
-/

set_option linter.unusedSectionVars false

open Finset Classical Equiv
noncomputable section

universe u

namespace OMA.AlbertsonFoundations.Maps.PMap

open Discharge2

variable (M : PMap.{u})

/-- The face of `d` is a `0`-quadrilateral. -/
def Quad0 (d : M.D) : Prop := M.fs d = 4 ∧ M.fr d = 0

/-- One wedge step: across `d`, then to the opposite edge. -/
def T : Perm M.D := M.rev.trans (M.succ.trans M.succ)

lemma T_apply (d : M.D) : M.T d = M.succ (M.succ (M.rev d)) := rfl

lemma orbitF_succ (d : M.D) : orbitF M.succ (M.succ d) = orbitF M.succ d :=
  orbitF_eq _ (apply_mem_orbitF _ (self_mem_orbitF _ d))


lemma quad0_T {c : M.D} (h : M.Quad0 (M.rev c)) : M.Quad0 (M.T c) := by
  unfold Quad0 at *; rw [T_apply, fs_succ, fs_succ, fr_succ, fr_succ]; exact h

/-- The wedge iteration leaves the `0`-quadrilaterals. -/
lemma wedge_exists (d : M.D) (hd : ¬ M.Quad0 d) : ∃ i, ¬ M.Quad0 (M.rev ((M.T ^ i) d)) := by
  by_contra h
  push Not at h
  have hm := orderOf_pos M.T
  set m := orderOf M.T
  have hfix : (M.T ^ m) d = d := by rw [pow_orderOf_eq_one]; rfl
  apply hd
  rw [← hfix, show m = (m - 1) + 1 by omega, pow_succ', Perm.mul_apply]
  exact M.quad0_T (h _)

/-- The wedge length (0-indexed). -/
def wj (d : M.D) : ℕ :=
  if h : ¬ M.Quad0 d then Nat.find (M.wedge_exists d h) else 0

/-- The dart through which the wedge-neighbour of `d` gives charge. -/
def wend (d : M.D) : M.D := M.rev ((M.T ^ M.wj d) d)

lemma wend_spec (d : M.D) (hd : ¬ M.Quad0 d) : ¬ M.Quad0 (M.wend d) := by
  unfold wend wj; rw [dif_pos hd]; exact Nat.find_spec (M.wedge_exists d hd)

lemma wj_min (d : M.D) (hd : ¬ M.Quad0 d) {i : ℕ} (hi : i < M.wj d) :
    M.Quad0 (M.rev ((M.T ^ i) d)) := by
  unfold wj at hi; rw [dif_pos hd] at hi
  have := Nat.find_min (M.wedge_exists d hd) hi
  push Not at this; exact this

/-- **Observation 2.3 (uniqueness)**: distinct non-`0`-quadrilateral darts have distinct
wedge-neighbour darts. -/
theorem wend_inj {d d' : M.D} (hd : ¬ M.Quad0 d) (hd' : ¬ M.Quad0 d')
    (h : M.wend d = M.wend d') : d = d' := by
  unfold wend at h
  have h' := M.rev.injective h
  -- a ≤ b or b ≤ a
  have key : ∀ (x y : M.D), ¬ M.Quad0 x → ¬ M.Quad0 y → M.wj x ≤ M.wj y →
      (M.T ^ M.wj x) x = (M.T ^ M.wj y) y → x = y := by
    intro x y hx hy hle hxy
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hle
    rw [hc, pow_add, Perm.mul_apply] at hxy
    have hxy' := (M.T ^ M.wj x).injective hxy
    rcases Nat.eq_zero_or_pos c with rfl | hcp
    · simpa using hxy'
    · exfalso
      apply hx
      rw [hxy', show c = (c - 1) + 1 by omega, pow_succ', Perm.mul_apply]
      exact M.quad0_T (M.wj_min y hy (by omega))
  rcases le_total (M.wj d) (M.wj d') with hle | hle
  · exact key d d' hd hd' hle h'
  · exact (key d' d hd' hd hle h'.symm).symm

/-! ### Observation 2.3, size part -/

lemma mono_chain (a b : ℕ → ℚ) (n : ℕ) (hn : 0 < n) (hab : ∀ k < n, a (k + 1) = b k)
    (hm : ∀ k < n, (a k - b k) * (b (k + 1) - b k) < 0) : b n ≠ a 0 := by
  have h0 : a 0 ≠ b 0 := by
    intro h; have := hm 0 hn; rw [h, sub_self, zero_mul] at this; exact lt_irrefl _ this
  rcases lt_or_gt_of_ne h0 with hl | hl
  · have : ∀ k ≤ n, a k < b k ∧ a 0 < b k := by
      intro k hk
      induction k with
      | zero => exact ⟨hl, hl⟩
      | succ k ih =>
        obtain ⟨i1, i2⟩ := ih (by omega)
        have h1 := hm k (by omega)
        have h2 := hab k (by omega)
        have : 0 < b (k + 1) - b k := by nlinarith
        constructor <;> linarith
    exact fun h => by have := (this n le_rfl).2; linarith
  · have : ∀ k ≤ n, b k < a k ∧ b k < a 0 := by
      intro k hk
      induction k with
      | zero => exact ⟨hl, hl⟩
      | succ k ih =>
        obtain ⟨i1, i2⟩ := ih (by omega)
        have h1 := hm k (by omega)
        have h2 := hab k (by omega)
        have : b (k + 1) - b k < 0 := by nlinarith
        constructor <;> linarith
    exact fun h => by have := (this n le_rfl).2; linarith

lemma succ_pow_fs (c : M.D) : (M.succ ^ M.fs c) c = c := pow_card_orbitF _ c

lemma q0_dummy {c : M.D} (hq : M.Quad0 c) (n : ℕ) : ¬ M.real (M.tail ((M.succ ^ n) c)) := by
  intro hr
  have : ((M.succ ^ n) c) ∈ (orbitF M.succ c).filter fun x => M.real (M.tail x) :=
    mem_filter.mpr ⟨pow_mem_orbitF _ c n, hr⟩
  have h0 := hq.2; unfold fr at h0
  rw [card_eq_zero] at h0; rw [h0] at this; simp at this

lemma succ3 {c : M.D} (h : M.fs c = 3) : M.succ (M.succ (M.succ c)) = c := by
  have := M.succ_pow_fs c; rw [h] at this; simpa [pow_succ, Perm.mul_apply] using this

lemma succ4 {c : M.D} (h : M.fs c = 4) : M.succ (M.succ (M.succ (M.succ c))) = c := by
  have := M.succ_pow_fs c; rw [h] at this; simpa [pow_succ, Perm.mul_apply] using this

lemma T_succ_pow (d : M.D) (k : ℕ) : (M.T ^ (k + 1)) d = M.succ (M.succ (M.rev ((M.T ^ k) d))) := by
  rw [pow_succ', Perm.mul_apply]; rfl

lemma succ_rev (c : M.D) : M.succ (M.rev c) = M.rot c := by
  rw [succ_apply, M.rev_rev]

/-- The darts of `eₓ` along the wedge. -/
def Ed (d : M.D) : ℕ → M.D
  | 0 => M.succ (M.succ d)
  | k + 1 => M.rot ((M.T ^ k) d)

lemma Ed_step {d : M.D} (h3 : M.fs d = 3) (k : ℕ) :
    M.Ed d (k + 1) = M.rot (M.rot (M.rev (M.Ed d k))) := by
  cases k with
  | zero =>
    show M.rot d = _
    rw [← succ_apply, show M.Ed d 0 = M.succ (M.succ d) from rfl, M.succ3 h3]
  | succ k =>
    show M.rot ((M.T ^ (k + 1)) d) = M.rot (M.rot (M.rev (M.rot ((M.T ^ k) d))))
    rw [T_succ_pow, succ_rev, succ_apply]

lemma head_eq_tail_succ (c : M.D) : M.head c = M.tail (M.succ c) := (M.tail_succ c).symm

/-- **Observation 2.3 (size)**: the wedge-neighbour of a triangle at an edge joining two
crossings is not a triangle, hence (not being a `0`-quadrilateral) it has size `≥ 5` or is a
quadrilateral with a real vertex. -/
theorem wend_size {k : ℕ} (hl : M.Local k) (hnp : M.NoParX) (hF3 : M.Faces3) {d : M.D}
    (h3 : M.fs d = 3) (hx : ¬ M.real (M.tail d)) (hy : ¬ M.real (M.head d)) :
    5 ≤ M.fs (M.wend d) ∨ (M.fs (M.wend d) = 4 ∧ 1 ≤ M.fr (M.wend d)) := by
  have hnq : ¬ M.Quad0 d := fun h => by rw [h.1] at h3; exact absurd h3 (by norm_num)
  have hspec := M.wend_spec d hnq
  have hge : 3 ≤ M.fs (M.wend d) := hF3 _
  suffices hne : M.fs (M.wend d) ≠ 3 by
    unfold Quad0 at hspec
    by_cases h4 : M.fs (M.wend d) = 4
    · right; exact ⟨h4, by have := hspec; push Not at this; have := this h4; omega⟩
    · left; omega
  intro hw3
  set i := M.wj d with hi
  have hmin : ∀ j < i, M.Quad0 (M.rev ((M.T ^ j) d)) := fun j hj => M.wj_min d hnq hj
  -- dummy vertices along the wedge
  have tailD : ∀ j ≤ i, ¬ M.real (M.tail ((M.T ^ j) d)) := by
    intro j hj
    cases j with
    | zero => simpa using hx
    | succ j =>
      rw [T_succ_pow]
      simpa [pow_succ, Perm.mul_apply] using M.q0_dummy (hmin j (by omega)) 2
  have headD : ∀ j ≤ i, ¬ M.real (M.head ((M.T ^ j) d)) := by
    intro j hj
    cases j with
    | zero => simpa using hy
    | succ j =>
      rw [T_succ_pow, head_eq_tail_succ]
      simpa [pow_succ, Perm.mul_apply] using M.q0_dummy (hmin j (by omega)) 3
  have headE : ∀ j ≤ i, ¬ M.real (M.head (M.Ed d j)) := by
    intro j hj
    rw [head_eq_tail_succ, show M.succ (M.Ed d j) = M.rot (M.rev (M.Ed d j)) from rfl,
      M.tail_rot]
    have : M.tail (M.Ed d (j + 1)) = M.tail (M.rev (M.Ed d j)) := by
      rw [M.Ed_step h3, M.tail_rot, M.tail_rot]
    rw [← this]
    show ¬ M.real (M.tail (M.rot ((M.T ^ j) d)))
    rw [M.tail_rot]; exact tailD j hj
  -- owners
  have ownE : ∀ j ≤ i + 1, M.own (M.Ed d j) = M.own (M.Ed d 0) := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [M.Ed_step h3, hl.straight _ (by
        show ¬ M.real (M.head (M.Ed d j)); exact headE j (by omega)), M.own_rev, ih (by omega)]
  have ownG : ∀ j ≤ i, M.own (M.succ ((M.T ^ j) d)) = M.own (M.succ d) := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← ih (by omega)]
      have hq := hmin j (by omega)
      set c := M.rev ((M.T ^ j) d)
      have h4 := M.succ4 hq.1
      have hG : M.succ ((M.T ^ (j + 1)) d) = M.succ (M.succ (M.succ c)) := by rw [T_succ_pow]
      have e1 : M.rot (M.rev (M.succ ((M.T ^ (j + 1)) d))) = c := by
        rw [← succ_apply, hG, h4]
      have e2 : M.succ ((M.T ^ j) d) = M.rot (M.rot (M.rev (M.succ ((M.T ^ (j + 1)) d)))) := by
        rw [e1, succ_apply]
      rw [e2, hl.straight, M.own_rev]
      show ¬ M.real (M.head (M.succ ((M.T ^ (j + 1)) d)))
      rw [head_eq_tail_succ, show M.succ (M.succ ((M.T ^ (j + 1)) d)) = c by rw [hG]; exact h4]
      exact headD j (by omega)
  -- the final triangle
  set D := (M.T ^ i) d with hD
  have hwe : M.wend d = M.rev D := rfl
  rw [hwe] at hw3
  have hc3 := M.succ3 hw3
  have hsc : M.succ (M.rev D) = M.Ed d (i + 1) := by rw [succ_rev]; rfl
  set u := M.succ (M.Ed d (i + 1)) with hu
  have hsu : M.succ u = M.rev D := by rw [hu, ← hsc]; exact hc3
  have hwu : M.tail u = M.head (M.Ed d (i + 1)) := M.tail_succ _
  have hdu : ¬ M.real (M.tail (M.rev u)) := by
    show ¬ M.real (M.head u)
    rw [head_eq_tail_succ, hsu]; exact headD i le_rfl
  have hou : M.own u = M.own (M.succ d) := by
    have e : M.rot (M.rot (M.rev u)) = M.succ D := by
      rw [← succ_apply, hsu, succ_apply]
    rw [← M.own_rev u, ← hl.straight _ hdu, e]; exact ownG i le_rfl
  have hoE : M.own (M.rev (M.Ed d (i + 1))) = M.own (M.Ed d 0) := by
    rw [M.own_rev]; exact ownE (i + 1) le_rfl
  have htE : M.tail (M.rev (M.Ed d (i + 1))) = M.tail u := hwu.symm
  -- the apex `z`
  have hz : M.tail (M.rev (M.succ d)) = M.tail (M.Ed d 0) := by
    show M.head (M.succ d) = _; rw [head_eq_tail_succ]; rfl
  have hrz : M.rot (M.rev (M.succ d)) = M.Ed d 0 := rfl
  have hexy : M.own (M.Ed d 0) ≠ M.own (M.succ d) := by
    by_cases hr : M.real (M.tail (M.Ed d 0))
    · intro h
      have := hl.real_inj _ _ hr hz.symm (by rw [h, M.own_rev])
      have h1 : M.head (M.Ed d 0) = M.tail d := by
        rw [head_eq_tail_succ]; show M.tail (M.succ (M.succ (M.succ d))) = _; rw [M.succ3 h3]
      have h2 : M.head (M.rev (M.succ d)) = M.head d := by rw [head_rev, M.tail_succ]
      rw [this, h2] at h1
      exact hl.noloop d h1.symm
    · rw [← hrz, ← M.own_rev (M.succ d)]
      exact hl.alt _ (by rw [hz]; exact hr)
  -- monotonicity along `eₓ`
  obtain ⟨t, ht⟩ := hl.mono (M.own (M.Ed d 0))
  have hab' : ∀ j < i + 1, t (M.tail (M.Ed d (j + 1))) = t (M.head (M.Ed d j)) := by
    intro j _
    rw [M.Ed_step h3, M.tail_rot, M.tail_rot]; rfl
  have hm' : ∀ j < i + 1, (t (M.tail (M.Ed d j)) - t (M.head (M.Ed d j))) *
      (t (M.head (M.Ed d (j + 1))) - t (M.head (M.Ed d j))) < 0 := by
    intro j hj
    have := ht (M.rev (M.Ed d j)) (headE j (by omega))
      (by rw [M.own_rev]; exact ownE j (by omega))
    rw [head_rev, ← M.Ed_step h3] at this
    exact this
  have hmc := mono_chain (fun j => t (M.tail (M.Ed d j))) (fun j => t (M.head (M.Ed d j)))
    (i + 1) (by omega) hab' hm'
  have hzw : M.tail u ≠ M.tail (M.Ed d 0) := by
    rw [hwu]; intro he; exact hmc (by show t _ = t _; rw [he])
  -- dummies on both owners
  have memD : ∀ (v : M.W) (e : M.E) (x : M.D), ¬ M.real v → M.tail x = v → M.own x = e →
      v ∈ M.dumOf e := fun v e x h1 h2 h3 => by
    unfold dumOf; simp only [mem_filter, mem_univ, true_and]; exact ⟨h1, x, h2, h3⟩
  have hEd1 : M.tail (M.Ed d 1) = M.tail d := by show M.tail (M.rot ((M.T ^ 0) d)) = _; simp [M.tail_rot]
  by_cases hrz' : M.real (M.tail (M.Ed d 0)) <;> by_cases hrw : M.real (M.tail u)
  · exact hnp (M.Ed d 0) (M.rev (M.Ed d (i + 1))) (M.rev (M.succ d)) u hrz' (by rw [htE]; exact hrw)
      (by rw [htE]; exact hzw.symm) hz (htE.symm) hoE (by rw [hou, M.own_rev]) (by rw [M.own_rev]; exact hexy)
      ⟨_, memD _ _ (M.Ed d 1) hx hEd1 (ownE 1 (by omega))⟩
      ⟨_, memD _ _ (M.succ d) (by rw [M.tail_succ]; exact hy) rfl (M.own_rev _).symm⟩
  · have hdis := hl.adj _ _ hexy ⟨M.Ed d 0, M.rev (M.succ d), hrz', hz.symm, rfl, M.own_rev _⟩
    exact Finset.disjoint_left.mp hdis (memD _ _ _ hrw htE hoE) (memD _ _ _ hrw rfl hou)
  · have hdis := hl.adj _ _ hexy ⟨M.rev (M.Ed d (i + 1)), u, by rw [htE]; exact hrw, htE, hoE, hou⟩
    exact Finset.disjoint_left.mp hdis (memD _ _ _ hrz' rfl rfl)
      (memD _ _ _ hrz' hz (M.own_rev _))
  · have h1 := hl.once _ _ hexy
    rw [card_le_one] at h1
    exact hzw (h1 _ (mem_inter.mpr ⟨memD _ _ _ hrw htE hoE, memD _ _ _ hrw rfl hou⟩) _
      (mem_inter.mpr ⟨memD _ _ _ hrz' rfl rfl, memD _ _ _ hrz' hz (M.own_rev _)⟩))

end OMA.AlbertsonFoundations.Maps.PMap

#print axioms OMA.AlbertsonFoundations.Maps.PMap.wend_inj
#print axioms OMA.AlbertsonFoundations.Maps.PMap.wend_size
