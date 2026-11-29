import Albertson.Prop27

/-!
# Ackerman, Proposition 2.9 (core): a `1`-quadrilateral neighbour of a `1`-triangle

Let `t` be a `1`-triangle with receiving (crossing–crossing) dart `r : x → y` on the edge
`(B, C)` of `G`, and let `g` be a neighbour of `t` that is a `1`-quadrilateral.  If the
continuation of `(B, C)` beyond `t` and `g` on the other side is a crossing too, then `g` gives
charge in Steps 1 and 3 through at most one of its two crossing–crossing edges: a wedge arriving
at the far edge of `g` would either put a fifth crossing on `(B, C)` or (empty wedge of a Step-3
triangle) contradict Proposition 2.7.  Hence `ch₃(g) ≥ 1/3` (scaled: `≥ 1`).
Credit: Ackerman, Comput. Geom. 85 (2019), arXiv:1509.01932.
-/

set_option linter.unusedSectionVars false

open Finset Classical Equiv
noncomputable section

universe u

namespace OMA.AlbertsonFoundations.Maps.PMap

open Discharge2

variable {M : PMap.{u}}

lemma Ed_St {d : M.D} (h3 : M.fs d = 3) (i : ℕ) : M.Ed d i = (M.St ^ i) (M.Ed d 0) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [M.Ed_step h3, ih, pow_succ', Perm.mul_apply]; rfl

/-- The `e_y` side of a wedge, as straight steps. -/
lemma Gd_St {k : ℕ} (hl : M.Local k) {d : M.D} (hnq : ¬ M.Quad0 d) (hy : ¬ M.real (M.head d)) :
    ∀ i ≤ M.wj d, (M.St ^ i) (M.rev (M.succ d)) = M.rev (M.succ ((M.T ^ i) d)) := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have hq := M.wj_min d hnq (show i < M.wj d by omega)
    set q := M.rev ((M.T ^ i) d) with hqd
    have h4 := M.succ4 hq.1
    have hq0 : ¬ M.real (M.tail q) := M.head_Tpow hnq hy i (by omega)
    have e1 : M.succ ((M.T ^ i) d) = M.rot q := by rw [hqd, ← succ_rev, M.rev_rev]
    rw [pow_succ', Perm.mul_apply, ih (by omega), T_succ_pow, ← hqd, e1, St_apply, M.rev_rev]
    apply M.rot.injective
    rw [rot4 hl hq0, ← succ_apply]
    exact h4.symm

lemma tri1_A {r : M.D} (hT : M.Tri1 r) (hI : M.Inner r) : M.real (M.tail (M.succ (M.succ r))) := by
  have hO3 := orbit3_eq M.succ r hT.1
  by_contra hA
  have h1 : ¬ M.real (M.tail (M.succ r)) := by rw [M.tail_succ]; exact hI.2
  have : M.fr r = 0 := by
    unfold fr; rw [hO3, card_eq_zero, filter_eq_empty_iff]
    intro z hz hzr
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hI.1 hzr
    · exact h1 hzr
    · exact hA hzr
  rw [hT.2] at this; exact absurd this (by norm_num)

lemma recv_tail2 {r : M.D} (h : M.Recv13 r) :
    (M.Tri0 r ∧ ¬ M.real (M.tail (M.succ (M.succ r)))) ∨
    (M.Tri1 r ∧ M.Inner r ∧ M.Tri1 (M.rev (M.succ r)) ∧ M.Tri1 (M.rev (M.succ (M.succ r))) ∧
      M.real (M.tail (M.succ (M.succ r)))) := by
  rcases h with h | h
  · left; exact ⟨h, by simpa [pow_succ, Perm.mul_apply] using M.fr0_dummy h.2 2⟩
  · right; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, tri1_A h.1 h.2.1⟩

lemma recv_fs {r : M.D} (h : M.Recv13 r) : M.fs r = 3 := by
  rcases h with ⟨h, -⟩ | ⟨⟨h, -⟩, -⟩ <;> exact h

/-- **Prop. 2.9 core, neighbour at the tail `x` of `r`.** -/
theorem p29_tail (hl : M.Local 4) (hnp : M.NoParX) {r : M.D} (hT : M.Tri1 r) (hI : M.Inner r)
    (hq4 : M.fs (M.rev (M.succ (M.succ r))) = 4) (hu : ¬ M.real (M.head (M.St r)))
    {r1 r2 : M.D} (h1 : M.Recv13 r1) (h2 : M.Recv13 r2)
    (hw1 : M.wend r1 = M.succ (M.succ (M.succ (M.rev (M.succ (M.succ r))))))
    (hw2 : M.wend r2 = M.succ (M.succ (M.rev (M.succ (M.succ r))))) : False := by
  have hr3 := M.succ3 hT.1
  set g := M.rev (M.succ (M.succ r)) with hgd
  have hg4 := M.succ4 hq4
  set p := M.succ (M.succ (M.succ g)) with hpd
  set m := M.succ (M.succ g) with hmd
  have Rp : M.rot (M.rev p) = g := by rw [← succ_apply]; exact hg4
  have Sp : M.St p = r := by
    rw [St_apply, Rp]; exact hr3
  set j := M.wj r2 with hj
  have hD : (M.T ^ j) r2 = M.rev m := by
    have : M.rev ((M.T ^ j) r2) = m := hw2
    rw [← this, M.rev_rev]
  have h3 := recv_fs h2
  have hEj : M.Ed r2 (j + 1) = p := by
    show M.rot ((M.T ^ j) r2) = p
    rw [hD, ← succ_apply]
  have hW := M.wedge_chain h3 (M.recv_inner h2)
  set c0 := M.Ed r2 0 with hc0
  have C1 : (M.St ^ (j + 1)) c0 = p := by rw [← Ed_St h3, hEj]
  have C2 : (M.St ^ (j + 2)) c0 = r := by rw [pow_succ', Perm.mul_apply, C1, Sp]
  have C3 : (M.St ^ (j + 3)) c0 = M.St r := by rw [pow_succ', Perm.mul_apply, C2]
  have hch : M.OChain (fun i => (M.St ^ i) c0) (j + 4) := by
    apply ochain_St
    intro i hi
    by_cases hij : i ≤ j
    · rw [← Ed_St h3]; exact (hW i (by omega)).2
    · rcases (show i = j + 1 ∨ i = j + 2 ∨ i = j + 3 by omega) with rfl | rfl | rfl
      · rw [C1, ← St_tail, Sp]; exact hI.1
      · rw [C2]; exact hI.2
      · rw [C3]; exact hu
  have hcnt := hch.count_le hl
  simp only [pow_zero, Perm.one_apply] at hcnt
  rcases recv_tail2 h2 with ⟨-, ht⟩ | ⟨hT2, hI2, hg1, hg2, ht⟩
  · rw [if_neg (by rw [hc0]; exact ht)] at hcnt; omega
  · have hj0 : j = 0 := by omega
    have e : r2 = M.rev m := by rw [← hD, hj0]; rfl
    apply prop27_tail hl hnp hT2 hI2 hg1 hg2 h1
    rw [hw1, e, ← succ_apply]

/-- **Prop. 2.9 core, neighbour at the head `y` of `r`.** -/
theorem p29_head (hl : M.Local 4) (hnp : M.NoParX) {r : M.D} (hT : M.Tri1 r) (hI : M.Inner r)
    (hq4 : M.fs (M.rev (M.succ r)) = 4) (hx : ¬ M.real (M.head (M.St (M.rev r))))
    {r1 r2 : M.D} (h1 : M.Recv13 r1) (h2 : M.Recv13 r2)
    (hw1 : M.wend r1 = M.succ (M.rev (M.succ r)))
    (hw2 : M.wend r2 = M.succ (M.succ (M.rev (M.succ r)))) : False := by
  set g := M.rev (M.succ r) with hgd
  set m := M.succ (M.succ g) with hmd
  set j := M.wj r2 with hj
  have hD : (M.T ^ j) r2 = M.rev m := by
    have : M.rev ((M.T ^ j) r2) = m := hw2
    rw [← this, M.rev_rev]
  have h3 := recv_fs h2
  have hI2 := M.recv_inner h2
  have hnq := M.recv_nq h2
  have hmI : M.Inner m := by rw [← hw2]; exact M.wend_inner hnq hI2
  set c0 := M.rev (M.succ r2) with hc0
  have C0 : (M.St ^ j) c0 = M.rev (M.succ (M.rev m)) := by
    rw [Gd_St hl hnq hI2.2 j le_rfl, hD]
  have C1 : (M.St ^ (j + 1)) c0 = M.rev (M.succ g) := by
    rw [pow_succ', Perm.mul_apply, C0, St_apply, M.rev_rev, succ_rev]
    apply M.rot.injective
    rw [rot4 hl hmI.1, ← succ_apply]
  have C2 : (M.St ^ (j + 2)) c0 = M.rev r := by
    rw [pow_succ', Perm.mul_apply, C1, St_apply, M.rev_rev, succ_apply, hgd, M.rev_rev]
    apply M.rot.injective
    have hy : ¬ M.real (M.tail (M.succ r)) := by rw [M.tail_succ]; exact hI.2
    rw [rot4 hl hy, succ_apply]
  have C3 : (M.St ^ (j + 3)) c0 = M.St (M.rev r) := by rw [pow_succ', Perm.mul_apply, C2]
  have hch : M.OChain (fun i => (M.St ^ i) c0) (j + 4) := by
    apply ochain_St
    intro i hi
    by_cases hij : i ≤ j
    · rw [Gd_St hl hnq hI2.2 i hij, head_rev, M.tail_succ]
      exact M.head_Tpow hnq hI2.2 i hij
    · rcases (show i = j + 1 ∨ i = j + 2 ∨ i = j + 3 by omega) with rfl | rfl | rfl
      · rw [C1, head_rev, M.tail_succ]
        show ¬ M.real (M.tail (M.rev g)); rw [hgd, M.rev_rev, M.tail_succ]; exact hI.2
      · rw [C2, head_rev]; exact hI.1
      · rw [C3]; exact hx
  have hcnt := hch.count_le hl
  simp only [pow_zero, Perm.one_apply] at hcnt
  have htc : M.tail c0 = M.tail (M.succ (M.succ r2)) := by
    rw [hc0]; show M.head (M.succ r2) = _; rw [head_eq_tail_succ]
  rcases recv_tail2 h2 with ⟨-, ht⟩ | ⟨hT2, hI2', hg1, hg2, ht⟩
  · rw [if_neg (by rw [htc]; exact ht)] at hcnt; omega
  · have hj0 : j = 0 := by omega
    have e : r2 = M.rev m := by rw [← hD, hj0]; rfl
    apply prop27_head hl hnp hT2 hI2' hg1 hg2 h1
    rw [hw1, e, M.rev_rev]


/-! ### Charges after Step 3 and Proposition 2.9 -/

lemma fch_succ (fl : M.D → M.D → ℚ) (d : M.D) : M.fch fl (M.succ d) = M.fch fl d := by
  unfold fch; rw [orbitF_succ]

/-- `ch₃(f) ≥ 2|f|/3 + |V(f)| − 4` (scaled by `3`). -/
lemma fch13_gen (d : M.D) : 2 * (M.fs d : ℚ) + 3 * M.fr d - 12 ≤ M.fch M.fl13 d := by
  have hge := M.fch13_ge d
  have hadd := M.inner_add d
  have hN : M.fr d ≤ ((orbitF M.succ d).filter fun x => ¬ M.Inner x).card := by
    unfold fr
    exact card_le_card (fun x hx => by
      simp only [mem_filter] at hx ⊢; exact ⟨hx.1, fun h => h.1 hx.2⟩)
  have h1 : ((orbitF M.succ d).filter fun x => M.Inner x).card + M.fr d ≤ M.fs d := by omega
  have h2 : (((orbitF M.succ d).filter fun x => M.Inner x).card : ℚ) + M.fr d ≤ M.fs d := by
    exact_mod_cast h1
  have : (0 : ℚ) ≤ ((orbitF M.succ d).filter fun x => M.Recv13 x).card := Nat.cast_nonneg _
  unfold chg4 at hge
  linarith

/-- A face with a real corner and `ch₃ ≤ 0` is a `1`-triangle or a `1`-quadrilateral. -/
lemma nonpos_cases {k : ℕ} (hl : M.Local k) (hnp : M.NoParX) (hF3 : M.Faces3) (d : M.D)
    (h1 : 1 ≤ M.fr d) (h0 : M.fch M.fl13 d ≤ 0) : M.Tri1 d ∨ (M.fs d = 4 ∧ M.fr d = 1) := by
  have hg := M.fch13_gen d
  have h3 : 3 ≤ M.fs d := hF3 d
  have o := M.obs28 hl hnp hF3 d
  have hfr : M.fr d ≤ M.fs d := card_filter_le _ _
  by_cases hs3 : M.fs d = 3
  · rcases (show M.fr d = 1 ∨ M.fr d = 2 ∨ M.fr d = 3 by omega) with h | h | h
    · left; exact ⟨hs3, h⟩
    · have := o.2.2.2.2.2.2.2.1 hs3 h; linarith
    · have := o.2.2.2.2.2.2.2.2 hs3 h; linarith
  · by_cases hs4 : M.fs d = 4 ∧ M.fr d = 1
    · right; exact hs4
    · exfalso
      have hc : 13 ≤ 2 * M.fs d + 3 * M.fr d := by omega
      have : (13 : ℚ) ≤ 2 * (M.fs d : ℚ) + 3 * M.fr d := by exact_mod_cast hc
      linarith

/-- `x` is the giving dart of some receiver of Steps 1 and 3. -/
def Giv (x : M.D) : Prop := ∃ r, M.Recv13 r ∧ M.wend r = x

lemma give_le (x : M.D) : 3 * ∑ r, M.fl13 r x ≤ if M.Giv x then 1 else 0 := by
  split_ifs with h
  · have := (M.out13_le x).1; linarith
  · rw [Finset.sum_eq_zero]
    · norm_num
    intro r _; unfold fl13; rw [if_neg]; rintro ⟨hr, rfl⟩; exact h ⟨r, hr, rfl⟩

lemma fch13_ge_give (d : M.D) :
    M.chg4 d - 3 * ∑ x ∈ orbitF M.succ d, ∑ r, M.fl13 r x ≤ M.fch M.fl13 d := by
  unfold fch
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, face_chg4, ← Finset.mul_sum, ← Finset.mul_sum]
  have : 0 ≤ ∑ x ∈ orbitF M.succ d, ∑ g, M.fl13 x g := by
    apply Finset.sum_nonneg; intro x _; rw [in13_eq]; split_ifs <;> norm_num
  linarith

/-- A `1`-quadrilateral giving through at most one of its two crossing edges has `ch₃ ≥ 1/3`. -/
theorem q1_ge {b : M.D} (h4 : M.fs b = 4) (h1 : M.fr b = 1) (hb : M.real (M.tail b))
    (h : ¬ (M.Giv (M.succ b) ∧ M.Giv (M.succ (M.succ b)))) : 1 ≤ M.fch M.fl13 b := by
  obtain ⟨h4', hO, n1, n2, n3, n21, n31, n32⟩ := orbit4 M.succ b h4
  have hge := M.fch13_ge_give b
  have m1 : b ∉ ({M.succ b, M.succ (M.succ b), M.succ (M.succ (M.succ b))} : Finset M.D) := by
    simp only [mem_insert, mem_singleton, not_or]; exact ⟨Ne.symm n1, Ne.symm n2, Ne.symm n3⟩
  have m2 : M.succ b ∉ ({M.succ (M.succ b), M.succ (M.succ (M.succ b))} : Finset M.D) := by
    simp only [mem_insert, mem_singleton, not_or]; exact ⟨Ne.symm n21, Ne.symm n31⟩
  have m3 : M.succ (M.succ b) ∉ ({M.succ (M.succ (M.succ b))} : Finset M.D) := by
    simp only [mem_singleton]; exact Ne.symm n32
  rw [hO, sum_insert m1, sum_insert m2, sum_insert m3, sum_singleton] at hge
  have z0 : ∑ r, M.fl13 r b = 0 := (M.out13_le b).2 (fun hi => hi.1 hb)
  have z3 : ∑ r, M.fl13 r (M.succ (M.succ (M.succ b))) = 0 :=
    (M.out13_le _).2 (fun hi => hi.2 (by rw [head_eq_tail_succ, h4']; exact hb))
  have g1 := M.give_le (M.succ b)
  have g2 := M.give_le (M.succ (M.succ b))
  unfold chg4 at hge; rw [h4, h1] at hge
  rw [z0, z3] at hge
  by_cases a1 : M.Giv (M.succ b)
  · have a2 : ¬ M.Giv (M.succ (M.succ b)) := fun a2 => h ⟨a1, a2⟩
    rw [if_pos a1] at g1; rw [if_neg a2] at g2
    push_cast at hge; linarith
  · rw [if_neg a1] at g1
    have : (if M.Giv (M.succ (M.succ b)) then (1 : ℚ) else 0) ≤ 1 := by split_ifs <;> norm_num
    push_cast at hge; linarith

/-- **Proposition 2.9** (Ackerman): a `1`-triangle with negative charge after Step 3 has a
neighbour with positive charge. -/
theorem prop29 (hl : M.Local 4) (hnp : M.NoParX) (hF3 : M.Faces3) {r : M.D} (hT : M.Tri1 r)
    (hI : M.Inner r) (hneg : M.fch M.fl13 r < 0) :
    0 < M.fch M.fl13 (M.rev (M.succ r)) ∨ 0 < M.fch M.fl13 (M.rev (M.succ (M.succ r))) := by
  by_contra hc
  push Not at hc
  obtain ⟨c2, c1⟩ := hc
  have hA := tri1_A hT hI
  have hr3 := M.succ3 hT.1
  set g2 := M.rev (M.succ r) with hg2d
  set g1 := M.rev (M.succ (M.succ r)) with hg1d
  have hg2A : M.real (M.tail g2) := by
    show M.real (M.head (M.succ r)); rw [head_eq_tail_succ]; exact hA
  have hg1A : M.real (M.tail (M.succ g1)) := by
    rw [M.tail_succ]; show M.real (M.tail (M.rev g1)); rw [hg1d, M.rev_rev]; exact hA
  have fr_pos : ∀ z : M.D, M.real (M.tail z) → 1 ≤ M.fr z := fun z hz => by
    unfold fr; apply card_pos.mpr; exact ⟨z, mem_filter.mpr ⟨self_mem_orbitF _ _, hz⟩⟩
  have k2 := M.nonpos_cases hl hnp hF3 g2 (fr_pos _ hg2A) c2
  have k1 := M.nonpos_cases hl hnp hF3 g1 (by rw [← fr_succ]; exact fr_pos _ hg1A) c1
  have k2' : M.fr g2 = 1 ∧ (M.fs g2 = 3 ∨ M.fs g2 = 4) := by
    rcases k2 with h | h
    · exact ⟨h.2, Or.inl h.1⟩
    · exact ⟨h.2, Or.inr h.1⟩
  have k1' : M.fr (M.succ g1) = 1 ∧ (M.fs (M.succ g1) = 3 ∨ M.fs (M.succ g1) = 4) := by
    rw [fr_succ, fs_succ]
    rcases k1 with h | h
    · exact ⟨h.2, Or.inl h.1⟩
    · exact ⟨h.2, Or.inr h.1⟩
  -- the far crossing `u` beyond `y`
  have hu : ¬ M.real (M.head (M.St r)) := by
    have S2 : M.St r = M.succ g2 := by rw [St_apply, succ_apply, hg2d, M.rev_rev]; rfl
    rw [S2, head_eq_tail_succ]
    have := fr1_other k2'.1 hg2A (n := 2) (by norm_num) (by rcases k2'.2 with h | h <;> omega)
    simpa [pow_succ, Perm.mul_apply] using this
  -- the far crossing `x'` beyond `x`
  have hx : ¬ M.real (M.head (M.St (M.rev r))) := by
    obtain ⟨n, hn0, hnf, hq⟩ : ∃ n, 0 < n ∧ n < M.fs (M.succ g1) ∧
        M.succ ((M.succ ^ n) (M.succ g1)) = g1 := by
      rcases k1 with h | h
      · refine ⟨1, by norm_num, by rw [fs_succ, h.1]; norm_num, ?_⟩
        simpa [pow_succ, Perm.mul_apply] using M.succ3 h.1
      · refine ⟨2, by norm_num, by rw [fs_succ, h.1]; norm_num, ?_⟩
        simpa [pow_succ, Perm.mul_apply] using M.succ4 h.1
    set q := (M.succ ^ n) (M.succ g1) with hqd
    have F1 : M.rot g1 = r := hr3
    have Fq : M.rot (M.rev q) = g1 := by rw [← succ_apply]; exact hq
    have htq : ¬ M.real (M.tail (M.rev q)) := by
      show ¬ M.real (M.head q); rw [head_eq_tail_succ, hq]
      show ¬ M.real (M.head (M.succ (M.succ r))); rw [head_eq_tail_succ, hr3]; exact hI.1
    have e : M.St (M.rev r) = M.rev q :=
      calc M.St (M.rev r) = M.rot (M.rot r) := by rw [St_apply, M.rev_rev]
        _ = M.rot (M.rot (M.rot (M.rot (M.rev q)))) := by rw [Fq, F1]
        _ = M.rev q := rot4 hl htq
    rw [e, head_rev]
    exact fr1_other k1'.1 hg1A hn0 hnf
  rcases k1 with t1 | q1
  · rcases k2 with t2 | q2
    · -- both neighbours are `1`-triangles: `t` received in Step 3
      have hR : M.Recv13 r := Or.inr ⟨hT, hI, t2, t1⟩
      rw [M.fch13_eq hl hnp hF3 r (Or.inl hT.1)] at hneg
      have : 1 ≤ ((orbitF M.succ r).filter fun x => M.Recv13 x).card :=
        card_pos.mpr ⟨r, mem_filter.mpr ⟨self_mem_orbitF _ _, hR⟩⟩
      have : (1 : ℚ) ≤ ((orbitF M.succ r).filter fun x => M.Recv13 x).card := by exact_mod_cast this
      unfold chg4 at hneg; rw [hT.1, hT.2] at hneg; push_cast at hneg; linarith
    · have := M.q1_ge q2.1 q2.2 hg2A (fun ⟨⟨r1, h1, w1⟩, ⟨r2, h2, w2⟩⟩ =>
        p29_head hl hnp hT hI q2.1 hx h1 h2 w1 w2)
      linarith
  · have := M.q1_ge (by rw [fs_succ]; exact q1.1) (by rw [fr_succ]; exact q1.2) hg1A
      (fun ⟨⟨r2, h2, w2⟩, ⟨r1, h1, w1⟩⟩ => p29_tail hl hnp hT hI q1.1 hu h1 h2 w1 w2)
    rw [fch_succ] at this
    linarith

end OMA.AlbertsonFoundations.Maps.PMap

#print axioms OMA.AlbertsonFoundations.Maps.PMap.p29_tail
#print axioms OMA.AlbertsonFoundations.Maps.PMap.p29_head
#print axioms OMA.AlbertsonFoundations.Maps.PMap.prop29
