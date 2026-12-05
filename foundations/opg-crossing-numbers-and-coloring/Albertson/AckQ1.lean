import Albertson.AckTri

/-!
# Ackerman, Proposition 2.11, and Proposition 2.13 for `1`-quadrilaterals

Let `f` be a `1`-quadrilateral with real corner `A` and darts `b : A → x₁`, `c₁ : x₁ → x₂`,
`c₂ : x₂ → x₃`, `c₃ : x₃ → A`, and suppose `ch₃(f) = 1/3` (scaled: `1`).  Then `f` does not give
charge in Step 4 to both `1`-triangles `t₁` (across `b`) and `t₂` (across `c₃`).

Exactly one of `c₁, c₂` gave in Step 1 or 3.  Say `c₁` (the other case is symmetric).  The wedge
behind `c₁` is bounded by the edge `e'` of `G` through `x₂, x₃` and the far crossing `y₂` of `t₂`.
Counting crossings along `e'` (the wedge darts, `x₃`, `y₂`, and one more) shows that `e'` ends at a
real vertex just beyond `y₂`, so the other neighbour `g₂` of `t₂` has two real corners — but rule
4(b) needs `g₂` to be a `1`-triangle or a `1`-quadrilateral.  The only escape is an empty wedge
whose receiver is a Step-3 `1`-triangle `t'` with real apex `B`; then the two `1`-triangle
neighbours of `t'` make two crossed edges of `G` joining `A` and `B`, which `NoParX` forbids.

Consequently (`ch5_q1`) every `1`-quadrilateral has `ch₅ ≥ 0`, and with `AckTri` and
`AckS45.ch5_gen` every face other than a `0`-pentagon has `ch₅ ≥ 0` (`ch5_nonneg`), which is
Ackerman's Proposition 2.13.
Credit: Ackerman, Comput. Geom. 85 (2019), arXiv:1509.01932, Props. 2.11 and 2.13.
-/

set_option linter.unusedSectionVars false

open Finset Classical Equiv
noncomputable section

universe u

namespace OMA.AlbertsonFoundations.Maps.PMap

open Discharge2

variable {M : PMap.{u}}

/-! ### Small facts -/

lemma fr1_o {d : M.D} (h : M.fr d = 1) (hr : M.real (M.tail d)) :
    (2 ≤ M.fs d → ¬ M.real (M.tail (M.succ d))) ∧
    (3 ≤ M.fs d → ¬ M.real (M.tail (M.succ (M.succ d)))) ∧
    (4 ≤ M.fs d → ¬ M.real (M.tail (M.succ (M.succ (M.succ d))))) := by
  refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_⟩
  · simpa [pow_succ, Perm.mul_apply] using fr1_other h hr (n := 1) (by norm_num) (by omega)
  · simpa [pow_succ, Perm.mul_apply] using fr1_other h hr (n := 2) (by norm_num) (by omega)
  · simpa [pow_succ, Perm.mul_apply] using fr1_other h hr (n := 3) (by norm_num) (by omega)

lemma giv_out (x : M.D) (h : M.Giv x) : 3 * ∑ r, M.fl13 r x = 1 := by
  obtain ⟨r0, h0, hw⟩ := h
  rw [Finset.sum_eq_single r0]
  · unfold fl13; rw [if_pos ⟨h0, hw.symm⟩]; norm_num
  · intro b _ hb; unfold fl13; rw [if_neg]; rintro ⟨hb', hw'⟩
    exact hb (M.wend_inj (M.recv_nq hb') (M.recv_nq h0) (hw'.symm.trans hw.symm))
  · simp

lemma nogiv_out (x : M.D) (h : ¬ M.Giv x) : ∑ r, M.fl13 r x = 0 := by
  rw [Finset.sum_eq_zero]
  intro r _; unfold fl13; rw [if_neg]; rintro ⟨hr, rfl⟩; exact h ⟨r, hr, rfl⟩

/-- `ch₃` of a `1`-quadrilateral from its two crossing–crossing darts (scaled). -/
lemma q1_ch3 {b : M.D} (hq : M.Q1 b) (hA : M.real (M.tail b)) :
    M.ch3 b = 2 - 3 * ∑ r, M.fl13 r (M.succ b) - 3 * ∑ r, M.fl13 r (M.succ (M.succ b)) := by
  obtain ⟨h4', hO, n1, n2, n3, n21, n31, n32⟩ := orbit4 M.succ b hq.1
  have e := fch_eq M.fl13 b
  have i0 : ∑ x ∈ orbitF M.succ b, ∑ g, M.fl13 x g = 0 := by
    apply sum_eq_zero; intro x hx; rw [in13_eq, if_neg]
    intro hr; have := recv_fs hr; rw [M.fs_of_mem hx, hq.1] at this; omega
  have m1 : b ∉ ({M.succ b, M.succ (M.succ b), M.succ (M.succ (M.succ b))} : Finset M.D) := by
    simp only [mem_insert, mem_singleton, not_or]; exact ⟨Ne.symm n1, Ne.symm n2, Ne.symm n3⟩
  have m2 : M.succ b ∉ ({M.succ (M.succ b), M.succ (M.succ (M.succ b))} : Finset M.D) := by
    simp only [mem_insert, mem_singleton, not_or]; exact ⟨Ne.symm n21, Ne.symm n31⟩
  have m3 : M.succ (M.succ b) ∉ ({M.succ (M.succ (M.succ b))} : Finset M.D) := by
    simp only [mem_singleton]; exact Ne.symm n32
  rw [i0, hO, sum_insert m1, sum_insert m2, sum_insert m3, sum_singleton] at e
  have z0 : ∑ r, M.fl13 r b = 0 := (M.out13_le b).2 (fun hi => hi.1 hA)
  have z3 : ∑ r, M.fl13 r (M.succ (M.succ (M.succ b))) = 0 :=
    (M.out13_le _).2 (fun hi => hi.2 (by rw [head_eq_tail_succ, h4']; exact hA))
  rw [z0, z3] at e
  unfold chg4 at e; rw [hq.1, hq.2] at e
  unfold ch3; rw [e]; push_cast; ring

/-- Output of a dart with a real end: only Step 4, towards `rev x`. -/
lemma out_noninner {x : M.D} (hI : ¬ M.Inner x) : ∑ r, M.fl1345 r x = M.fl4 (M.rev x) x := by
  have z13 : ∀ r, M.fl13 r x = 0 := by
    intro r; unfold fl13; rw [if_neg]; rintro ⟨h, rfl⟩
    exact hI (M.wend_inner (M.recv_nq h) (M.recv_inner h))
  have z5 : ∀ r, M.fl5 r x = 0 := by
    intro r; unfold fl5; rw [if_neg]; rintro ⟨h, rfl⟩
    have nq : ¬ M.Quad0 r := fun hq => absurd (hq.1.symm.trans h.1.1) (by norm_num)
    exact hI (M.wend_inner nq h.2.1)
  unfold fl1345 fl134; simp only [z13, z5, zero_add, add_zero]
  rw [Finset.sum_eq_single (M.rev x)]
  · intro b _ hb; unfold fl4; rw [if_neg]; rintro ⟨-, rfl⟩; exact hb (M.rev_rev b).symm
  · simp

/-- Output of a crossing–crossing dart that gave nothing in Steps 1 and 3: at most `1/6`. -/
lemma out_inner {x : M.D} (hI : M.Inner x) (hng : ¬ M.Giv x) : 3 * ∑ r, M.fl1345 r x ≤ 1 / 2 := by
  have z13 : ∀ r, M.fl13 r x = 0 := by
    intro r; unfold fl13; rw [if_neg]; rintro ⟨h, rfl⟩; exact hng ⟨r, h, rfl⟩
  have z4 : ∀ r, M.fl4 r x = 0 := by
    intro r; unfold fl4; rw [if_neg]; rintro ⟨h4, rfl⟩
    exact h4.2.1 (by have := M.inner_rev hI; rwa [M.rev_rev] at this)
  have hs : ∑ r, M.fl1345 r x = ∑ r, M.fl5 r x := by
    unfold fl1345 fl134; simp only [z13, z4, zero_add]
  rw [hs]
  have nq : ∀ {z : M.D}, M.R5 z → ¬ M.Quad0 z :=
    fun hz hq => absurd (hq.1.symm.trans hz.1.1) (by norm_num)
  by_cases he : ∃ r0, M.R5 r0 ∧ x = M.wend r0
  · obtain ⟨r0, h5, hw⟩ := he
    rw [Finset.sum_eq_single r0]
    · unfold fl5; rw [if_pos ⟨h5, hw⟩]; norm_num
    · intro b _ hb; unfold fl5; rw [if_neg]; rintro ⟨h5', hw'⟩
      exact hb (M.wend_inj (nq h5') (nq h5) (hw'.symm.trans hw))
    · simp
  · rw [Finset.sum_eq_zero]
    · norm_num
    intro r _; unfold fl5; rw [if_neg]; rintro ⟨h5, hw⟩; exact he ⟨r, h5, hw⟩

/-- Rule 4(b) at a `1`-quadrilateral giver with `ch₃ = 1/3`: the far neighbour has one real
corner. -/
lemma r4_fr {x : M.D} (h : M.R4 x) (hq : M.Q1 (M.rev x)) (hc : M.ch3 (M.rev x) = 1) :
    M.fr (M.rev (M.oth x)) = 1 := by
  rcases h.2.2.2.2 with h' | h' | ⟨-, h'⟩
  · exact absurd hq h'
  · rw [hc] at h'; exact absurd h' (lt_irrefl _)
  · rcases h' with h' | h'
    · exact h'.2
    · exact h'.1.2

/-! ### Proposition 2.11, first case: `c₁ = succ b` gave in Step 1 or 3 -/

theorem p211_c1 (hl : M.Local 4) (hnp : M.NoParX) (hF3 : M.Faces3) {b : M.D} (hq : M.Q1 b)
    (hA : M.real (M.tail b)) (hT1 : M.Tri1 (M.rev b))
    (hT2 : M.Tri1 (M.rev (M.succ (M.succ (M.succ b)))))
    (hg2 : M.fr (M.rev (M.succ (M.succ (M.rev (M.succ (M.succ (M.succ b))))))) = 1)
    {r0 : M.D} (h0 : M.Recv13 r0) (hw : M.wend r0 = M.succ b) : False := by
  obtain ⟨h4, -⟩ := orbit4 M.succ b hq.1
  obtain ⟨o1, o2, o3⟩ := fr1_o hq.2 hA
  have hxb : ¬ M.real (M.head b) := by
    rw [head_eq_tail_succ]; exact o1 (by rw [hq.1]; norm_num)
  have hx3' := o3 (by rw [hq.1])
  obtain ⟨c1, e1⟩ : ∃ c, M.succ b = c := ⟨_, rfl⟩
  obtain ⟨c2, e2⟩ : ∃ c, M.succ c1 = c := ⟨_, rfl⟩
  obtain ⟨c3, e3⟩ : ∃ c, M.succ c2 = c := ⟨_, rfl⟩
  rw [e1, e2, e3] at h4 hx3' hT2 hg2
  rw [e1] at hw
  have hx3 : ¬ M.real (M.tail c3) := hx3'
  obtain ⟨r2, er2⟩ : ∃ r, M.rev c3 = r := ⟨_, rfl⟩
  rw [er2] at hT2 hg2
  have hAr2 : M.real (M.tail r2) := by
    rw [← er2]; show M.real (M.head c3); rw [head_eq_tail_succ, h4]; exact hA
  obtain ⟨s1, es1⟩ : ∃ s, M.succ r2 = s := ⟨_, rfl⟩
  obtain ⟨s2, es2⟩ : ∃ s, M.succ s1 = s := ⟨_, rfl⟩
  have es3 : M.succ s2 = r2 := by rw [← es2, ← es1]; exact M.succ3 hT2.1
  rw [es1, es2] at hg2
  obtain ⟨h2, eh2⟩ : ∃ h, M.rev s2 = h := ⟨_, rfl⟩
  rw [eh2] at hg2
  have hy2 : ¬ M.real (M.tail s2) := by
    have := (fr1_o hT2.2 hAr2).2.1 (by rw [hT2.1]); rwa [es1, es2] at this
  -- the real vertex `w` after `y₂` on `g₂`
  have hwR : M.real (M.head (M.succ h2)) := by
    by_contra hwr
    have h3 := recv_fs h0
    set j := M.wj r0 with hj
    have hD : (M.T ^ j) r0 = M.rev c1 := by
      have : M.rev ((M.T ^ j) r0) = c1 := hw
      rw [← this, M.rev_rev]
    have hEj : M.Ed r0 (j + 1) = c2 := by
      show M.rot ((M.T ^ j) r0) = c2
      rw [hD, ← succ_apply, e2]
    have hW := M.wedge_chain h3 (M.recv_inner h0)
    have S2 : M.St c2 = s1 := by
      rw [St_apply, ← succ_apply, e3, ← es1, ← er2, succ_rev]
    have S3 : M.St s1 = M.succ h2 := by
      rw [St_apply, ← succ_apply, es2, ← eh2, succ_rev]
    have C1 : (M.St ^ (j + 1)) (M.Ed r0 0) = c2 := by rw [← Ed_St h3, hEj]
    have C2 : (M.St ^ (j + 2)) (M.Ed r0 0) = s1 := by rw [pow_succ', Perm.mul_apply, C1, S2]
    have C3 : (M.St ^ (j + 3)) (M.Ed r0 0) = M.succ h2 := by
      rw [pow_succ', Perm.mul_apply, C2, S3]
    have hch : M.OChain (fun i => (M.St ^ i) (M.Ed r0 0)) (j + 4) := by
      apply ochain_St
      intro i hi
      by_cases hij : i ≤ j
      · rw [← Ed_St h3]; exact (hW i (by omega)).2
      · rcases (show i = j + 1 ∨ i = j + 2 ∨ i = j + 3 by omega) with rfl | rfl | rfl
        · rw [C1, head_eq_tail_succ, e3]; exact hx3
        · rw [C2, head_eq_tail_succ, es2]; exact hy2
        · rw [C3]; exact hwr
    have hcnt := hch.count_le hl
    simp only [pow_zero, Perm.one_apply] at hcnt
    rcases recv_tail2 h0 with ⟨-, ht⟩ | ⟨hT0, hI0, hn1, hn2, ht⟩
    · rw [if_neg (by exact ht)] at hcnt; omega
    · have hj0 : j = 0 := by omega
      have e : r0 = M.rev c1 := by rw [← hD, hj0]; rfl
      subst e
      -- two crossed edges of `G` join `A` and `B`
      have hxb' : ¬ M.real (M.tail (M.rev b)) := hxb
      have hr1A : M.real (M.tail (M.succ (M.rev b))) := by
        rw [M.tail_succ]; show M.real (M.tail (M.rev (M.rev b))); rw [M.rev_rev]; exact hA
      have hy1 : ¬ M.real (M.head (M.succ (M.rev b))) := by
        rw [head_eq_tail_succ]
        exact (fr1_o (by rw [fr_succ]; exact hT1.2) hr1A).1 (by rw [fs_succ, hT1.1]; norm_num)
      have own6 : M.own (M.rev (M.succ (M.rev c1))) = M.own b := by
        rw [M.own_rev, succ_rev, ← e1, succ_apply, hl.straight _ hxb', M.own_rev]
      have hu : M.real (M.tail (M.rev (M.succ (M.rev c1)))) := by
        show M.real (M.head (M.succ (M.rev c1))); rw [head_eq_tail_succ]; exact ht
      have hne : M.tail b ≠ M.tail (M.rev (M.succ (M.rev c1))) := by
        intro heq
        have := hl.real_inj b _ hA heq own6.symm
        have h3' := hn1.1; rw [← this, hq.1] at h3'; exact absurd h3' (by norm_num)
      -- `succ u = rev (succ² r₁)`
      have F : M.succ (M.rev (M.succ (M.rev c1))) = M.rev (M.succ (M.succ (M.rev b))) := by
        apply M.rot.injective
        have G : M.rot (M.rev (M.succ (M.succ (M.rev b)))) = M.rev b := by
          rw [← succ_apply]; exact M.succ3 hT1.1
        rw [G, succ_apply, M.rev_rev, succ_rev, ← e1, succ_apply]
        exact rot4 hl hxb'
      have hty' : M.tail (M.rev (M.succ (M.succ (M.rev (M.succ (M.rev c1)))))) =
          M.tail (M.rev (M.succ (M.rev c1))) := by
        show M.head (M.succ (M.succ (M.rev (M.succ (M.rev c1))))) = _
        rw [head_eq_tail_succ, M.succ3 hn1.1]
      have own7 : M.own (M.rev (M.succ (M.succ (M.rev (M.succ (M.rev c1)))))) = M.own (M.rot b) := by
        rw [M.own_rev, F, succ_rev, ← M.succ_rev b]
        have hS : M.rot (M.succ (M.succ (M.rev b))) =
            M.rot (M.rot (M.rev (M.succ (M.rev b)))) := by rw [← succ_apply]
        rw [hS, hl.straight _ hy1, M.own_rev]
      have own8 : M.own b ≠ M.own (M.rot b) := by
        intro heq
        have hb := hl.real_inj b (M.rot b) hA (M.tail_rot b).symm heq
        have hf : M.fs (M.rot b) = 3 := by rw [← succ_rev, fs_succ]; exact hT1.1
        rw [← hb, hq.1] at hf; exact absurd hf (by norm_num)
      exact hnp b _ (M.rot b) _ hA hu hne (M.tail_rot b) hty' own6 own7 own8
        ⟨M.head b, mem_dumOf' (M.rev b) hxb rfl (M.own_rev b)⟩
        ⟨_, mem_dumOf' (M.rev (M.rot b)) (by rw [← succ_rev]; exact hy1) rfl (M.own_rev _)⟩
  -- `g₂` has two real corners
  have hh2A : M.real (M.tail h2) := by
    rw [← eh2]; show M.real (M.head s2); rw [head_eq_tail_succ, es3]; exact hAr2
  have := (fr1_o hg2 hh2A).2.1 (hF3 h2)
  rw [M.tail_succ] at this
  exact this hwR

/-! ### Proposition 2.11, second case: `c₂ = succ² b` gave in Step 1 or 3 -/

theorem p211_c2 (hl : M.Local 4) (hnp : M.NoParX) (hF3 : M.Faces3) {b : M.D} (hq : M.Q1 b)
    (hA : M.real (M.tail b)) (hT1 : M.Tri1 (M.rev b))
    (hT2 : M.Tri1 (M.rev (M.succ (M.succ (M.succ b)))))
    (hg1 : M.fr (M.rev (M.succ (M.rev b))) = 1)
    {r0 : M.D} (h0 : M.Recv13 r0) (hw : M.wend r0 = M.succ (M.succ b)) : False := by
  obtain ⟨h4, -⟩ := orbit4 M.succ b hq.1
  obtain ⟨o1, o2, o3⟩ := fr1_o hq.2 hA
  have hxb : ¬ M.real (M.head b) := by
    rw [head_eq_tail_succ]; exact o1 (by rw [hq.1]; norm_num)
  have hxb' : ¬ M.real (M.tail (M.rev b)) := hxb
  have hx2' := o2 (by rw [hq.1]; norm_num)
  have hx3' := o3 (by rw [hq.1])
  obtain ⟨c1, e1⟩ : ∃ c, M.succ b = c := ⟨_, rfl⟩
  obtain ⟨c2, e2⟩ : ∃ c, M.succ c1 = c := ⟨_, rfl⟩
  obtain ⟨c3, e3⟩ : ∃ c, M.succ c2 = c := ⟨_, rfl⟩
  rw [e1, e2, e3] at h4 hx3' hT2
  rw [e1, e2] at hx2' hw
  have hx2 : ¬ M.real (M.tail c2) := hx2'
  have hx3 : ¬ M.real (M.tail c3) := hx3'
  have hx1 : ¬ M.real (M.tail c1) := by rw [← e1, M.tail_succ]; exact hxb
  obtain ⟨r2, er2⟩ : ∃ r, M.rev c3 = r := ⟨_, rfl⟩
  rw [er2] at hT2
  have hAr2 : M.real (M.tail r2) := by
    rw [← er2]; show M.real (M.head c3); rw [head_eq_tail_succ, h4]; exact hA
  obtain ⟨s1, es1⟩ : ∃ s, M.succ r2 = s := ⟨_, rfl⟩
  obtain ⟨s2, es2⟩ : ∃ s, M.succ s1 = s := ⟨_, rfl⟩
  have es3 : M.succ s2 = r2 := by rw [← es2, ← es1]; exact M.succ3 hT2.1
  obtain ⟨h2, eh2⟩ : ∃ h, M.rev s2 = h := ⟨_, rfl⟩
  have hy2 : ¬ M.real (M.tail s2) := by
    have := (fr1_o hT2.2 hAr2).2.1 (by rw [hT2.1]); rwa [es1, es2] at this
  -- the `1`-triangle `t₁`
  obtain ⟨r1, er1⟩ : ∃ r, M.rev b = r := ⟨_, rfl⟩
  rw [er1] at hT1 hg1 hxb'
  obtain ⟨q1, eq1⟩ : ∃ q, M.succ r1 = q := ⟨_, rfl⟩
  obtain ⟨q2, eq2⟩ : ∃ q, M.succ q1 = q := ⟨_, rfl⟩
  have eq3 : M.succ q2 = r1 := by rw [← eq2, ← eq1]; exact M.succ3 hT1.1
  rw [eq1] at hg1
  have hq1A : M.real (M.tail q1) := by
    rw [← eq1, M.tail_succ]; show M.real (M.tail (M.rev r1)); rw [← er1, M.rev_rev]; exact hA
  have hfq1 : M.fr q1 = 1 := by rw [← eq1, fr_succ]; exact hT1.2
  have hy1 : ¬ M.real (M.tail q2) := by
    have := (fr1_o hfq1 hq1A).1 (by rw [← eq1, fs_succ, hT1.1]; norm_num); rwa [eq2] at this
  -- the real vertex `w'` before `y₁` on `g₁`
  have hwR : M.real (M.head (M.rot (M.rot q2))) := by
    by_contra hwr
    have h3 := recv_fs h0
    have hnq := M.recv_nq h0
    have hy := (M.recv_inner h0).2
    set j := M.wj r0 with hj
    have hD : (M.T ^ j) r0 = M.rev c2 := by
      have : M.rev ((M.T ^ j) r0) = c2 := hw
      rw [← this, M.rev_rev]
    have C0 : (M.St ^ j) (M.rev (M.succ r0)) = M.rev (M.rot c2) := by
      rw [Gd_St hl hnq hy j le_rfl, hD, succ_rev]
    have C1 : (M.St ^ (j + 1)) (M.rev (M.succ r0)) = M.rev c1 := by
      rw [pow_succ', Perm.mul_apply, C0, St_apply, M.rev_rev, ← e2, succ_apply]
      have : ¬ M.real (M.tail (M.rev c1)) := by
        show ¬ M.real (M.head c1); rw [head_eq_tail_succ, e2]; exact hx2
      exact rot4 hl this
    have C2 : (M.St ^ (j + 2)) (M.rev (M.succ r0)) = M.rev q2 := by
      rw [pow_succ', Perm.mul_apply, C1, St_apply, M.rev_rev]
      apply M.rot.injective
      rw [← M.succ_apply q2, eq3, ← er1, ← e1, succ_apply]
      exact rot4 hl hxb
    have C3 : (M.St ^ (j + 3)) (M.rev (M.succ r0)) = M.rot (M.rot q2) := by
      rw [pow_succ', Perm.mul_apply, C2, St_apply, M.rev_rev]
    have hch : M.OChain (fun i => (M.St ^ i) (M.rev (M.succ r0))) (j + 4) := by
      apply ochain_St
      intro i hi
      by_cases hij : i ≤ j
      · rw [Gd_St hl hnq hy i hij, head_rev, M.tail_succ]
        exact M.head_Tpow hnq hy i hij
      · rcases (show i = j + 1 ∨ i = j + 2 ∨ i = j + 3 by omega) with rfl | rfl | rfl
        · rw [C1, head_rev]; exact hx1
        · rw [C2, head_rev]; exact hy1
        · rw [C3]; exact hwr
    have hcnt := hch.count_le hl
    simp only [pow_zero, Perm.one_apply] at hcnt
    have htc : M.tail (M.rev (M.succ r0)) = M.tail (M.succ (M.succ r0)) := by
      show M.head (M.succ r0) = _; rw [head_eq_tail_succ]
    rcases recv_tail2 h0 with ⟨-, ht⟩ | ⟨hT0, hI0, hn1, hn2, ht⟩
    · rw [if_neg (by rw [htc]; exact ht)] at hcnt; omega
    · have hj0 : j = 0 := by omega
      have e : r0 = M.rev c2 := by rw [← hD, hj0]; rfl
      subst e
      -- the far triangle `v` across `B x₃`
      have hrv : M.rot (M.rot (M.rev (M.succ (M.succ (M.rev c2))))) = c3 := by
        rw [← M.succ_apply (M.succ (M.succ (M.rev c2))), M.succ3 hT0.1, ← succ_apply, e3]
      have hV : M.rev (M.succ (M.succ (M.rev c2))) = M.rot (M.rot c3) := by
        apply M.rot.injective; apply M.rot.injective
        rw [hrv, rot4 hl hx3]
      have own6 : M.own (M.succ (M.succ (M.rev c2))) = M.own r2 := by
        rw [← M.own_rev, hV, hl.straight _ hx3, ← er2, M.own_rev]
      have hne : M.tail r2 ≠ M.tail (M.succ (M.succ (M.rev c2))) := by
        intro heq
        have hr := hl.real_inj r2 _ hAr2 heq own6.symm
        apply rot2_ne hl hx3
        rw [← hV, ← hr, ← er2, M.rev_rev]
      have hth2 : M.tail h2 = M.tail r2 := by
        rw [← eh2]; show M.head s2 = _; rw [head_eq_tail_succ, es3]
      have hU : M.succ (M.rev s1) = M.rev (M.succ (M.succ (M.rev c2))) := by
        rw [succ_rev, ← es1, succ_apply, ← er2, M.rev_rev, hV]
      have hW : M.succ (M.succ (M.rev (M.succ (M.succ (M.rev c2))))) = M.rev s1 := by
        apply M.succ.injective
        rw [M.succ3 hn2.1, hU]
      have hty' : M.tail (M.succ (M.rev (M.succ (M.succ (M.rev c2))))) =
          M.tail (M.succ (M.succ (M.rev c2))) := by
        rw [M.tail_succ]; show M.tail (M.rev (M.rev _)) = _; rw [M.rev_rev]
      have own7 : M.own (M.succ (M.rev (M.succ (M.succ (M.rev c2))))) = M.own h2 := by
        set a := M.rev (M.succ (M.rev (M.succ (M.succ (M.rev c2))))) with ha
        have hra : M.rot a = M.rev s1 := by
          rw [ha, ← succ_apply]; exact hW
        have hta : ¬ M.real (M.tail a) := by
          rw [ha]; show ¬ M.real (M.head (M.succ (M.rev (M.succ (M.succ (M.rev c2))))))
          rw [head_eq_tail_succ, hW]; show ¬ M.real (M.head s1)
          rw [head_eq_tail_succ, es2]; exact hy2
        rw [← eh2, M.own_rev, ← es2, M.succ_apply s1, ← hra, hl.straight _ hta, ha, M.own_rev]
      have own8 : M.own r2 ≠ M.own h2 := by
        intro heq
        have hr := hl.real_inj r2 h2 hAr2 hth2.symm heq
        have hs : s2 = c3 := by rw [← M.rev_rev s2, eh2, ← hr, ← er2, M.rev_rev]
        have f1 : M.fs s2 = 3 := by rw [← es2, ← es1, fs_succ, fs_succ]; exact hT2.1
        have f2 : M.fs c3 = 4 := by rw [← e3, ← e2, ← e1, fs_succ, fs_succ, fs_succ]; exact hq.1
        rw [hs, f2] at f1; exact absurd f1 (by norm_num)
      exact hnp r2 _ h2 _ hAr2 ht hne hth2 hty' own6 own7 own8
        ⟨M.head r2, mem_dumOf' (M.rev r2)
          (by show ¬ M.real (M.tail (M.rev r2)); rw [← er2, M.rev_rev]; exact hx3) rfl (M.own_rev r2)⟩
        ⟨M.head h2, mem_dumOf' (M.rev h2)
          (by show ¬ M.real (M.tail (M.rev h2)); rw [← eh2, M.rev_rev]; exact hy2) rfl (M.own_rev h2)⟩
  -- `g₁` has two real corners
  have hq' : M.rot (M.rot (M.rot q2)) = M.rev q1 := by
    rw [← eq2, succ_apply]
    have : ¬ M.real (M.tail (M.rev q1)) := by
      show ¬ M.real (M.head q1); rw [head_eq_tail_succ, eq2]; exact hy1
    exact rot4 hl this
  set q := M.rot (M.rot q2) with hqd
  have hsq : M.succ (M.rev q) = M.rev q1 := by rw [succ_rev]; exact hq'
  have hfr : M.fr (M.rev q) = 1 := by rw [← fr_succ, hsq]; exact hg1
  have := (fr1_o hfr hwR).2.1 (hF3 _)
  rw [hsq, succ_rev, M.tail_rot] at this
  exact this hq1A

/-- **Proposition 2.11** (Ackerman): a `1`-quadrilateral with `ch₃ = 1/3` gives in Step 4 to at
most one `1`-triangle. -/
theorem prop211 (hl : M.Local 4) (hnp : M.NoParX) (hF3 : M.Faces3) {b : M.D} (hq : M.Q1 b)
    (hA : M.real (M.tail b)) (hc : M.ch3 b = 1) :
    ¬ (M.R4 (M.rev b) ∧ M.R4 (M.rev (M.succ (M.succ (M.succ b))))) := by
  rintro ⟨R1, R2⟩
  obtain ⟨h4, -⟩ := orbit4 M.succ b hq.1
  have m3 : M.succ (M.succ (M.succ b)) ∈ orbitF M.succ b :=
    apply_mem_orbitF _ (apply_mem_orbitF _ (apply_mem_orbitF _ (self_mem_orbitF _ _)))
  have hq3 : M.Q1 (M.succ (M.succ (M.succ b))) := by
    unfold Q1; rw [M.fs_of_mem m3, M.fr_of_mem m3]; exact hq
  have hc3 : M.ch3 (M.succ (M.succ (M.succ b))) = 1 := by rw [ch3_orbit m3]; exact hc
  have g1 := r4_fr R1 (by rw [M.rev_rev]; exact hq) (by rw [M.rev_rev]; exact hc)
  have g2 := r4_fr R2 (by rw [M.rev_rev]; exact hq3) (by rw [M.rev_rev]; exact hc3)
  have hxb : ¬ M.real (M.tail (M.rev b)) := by
    show ¬ M.real (M.head b); rw [head_eq_tail_succ]
    exact (fr1_o hq.2 hA).1 (by rw [hq.1]; norm_num)
  have hA3 : M.real (M.tail (M.rev (M.succ (M.succ (M.succ b))))) := by
    show M.real (M.head _); rw [head_eq_tail_succ, h4]; exact hA
  unfold oth at g1 g2
  rw [if_neg hxb] at g1
  rw [if_pos hA3] at g2
  have e := q1_ch3 hq hA
  rw [hc] at e
  by_cases G1 : M.Giv (M.succ b)
  · obtain ⟨r0, h0, hw⟩ := G1
    exact p211_c1 hl hnp hF3 hq hA R1.1 R2.1 g2 h0 hw
  · by_cases G2 : M.Giv (M.succ (M.succ b))
    · obtain ⟨r0, h0, hw⟩ := G2
      exact p211_c2 hl hnp hF3 hq hA R1.1 R2.1 g1 h0 hw
    · rw [nogiv_out _ G1, nogiv_out _ G2] at e; norm_num at e

/-! ### Proposition 2.13 for `1`-quadrilaterals -/

theorem ch5_q1 (hl : M.Local 4) (hnp : M.NoParX) (hF3 : M.Faces3) {d : M.D} (hq : M.Q1 d) :
    0 ≤ M.ch5 d := by
  obtain ⟨b, hbo, hA⟩ : ∃ b ∈ orbitF M.succ d, M.real (M.tail b) := by
    have : 0 < M.fr d := by rw [hq.2]; norm_num
    unfold fr at this
    obtain ⟨b, hb⟩ := card_pos.mp this
    exact ⟨b, (mem_filter.mp hb).1, (mem_filter.mp hb).2⟩
  rw [← ch5_orbit hbo]
  have hqb : M.Q1 b := by unfold Q1; rw [M.fs_of_mem hbo, M.fr_of_mem hbo]; exact hq
  obtain ⟨h4', hO, n1, n2, n3, n21, n31, n32⟩ := orbit4 M.succ b hqb.1
  obtain ⟨o1, o2, o3⟩ := fr1_o hqb.2 hA
  have I1 : M.Inner (M.succ b) :=
    ⟨o1 (by rw [hqb.1]; norm_num), by rw [head_eq_tail_succ]; exact o2 (by rw [hqb.1]; norm_num)⟩
  have I2 : M.Inner (M.succ (M.succ b)) :=
    ⟨o2 (by rw [hqb.1]; norm_num), by rw [head_eq_tail_succ]; exact o3 (by rw [hqb.1])⟩
  have N0 : ¬ M.Inner b := fun h => h.1 hA
  have N3 : ¬ M.Inner (M.succ (M.succ (M.succ b))) :=
    fun h => h.2 (by rw [head_eq_tail_succ, h4']; exact hA)
  -- total output of the four darts
  have m1 : b ∉ ({M.succ b, M.succ (M.succ b), M.succ (M.succ (M.succ b))} : Finset M.D) := by
    simp only [mem_insert, mem_singleton, not_or]; exact ⟨Ne.symm n1, Ne.symm n2, Ne.symm n3⟩
  have m2 : M.succ b ∉ ({M.succ (M.succ b), M.succ (M.succ (M.succ b))} : Finset M.D) := by
    simp only [mem_insert, mem_singleton, not_or]; exact ⟨Ne.symm n21, Ne.symm n31⟩
  have m3 : M.succ (M.succ b) ∉ ({M.succ (M.succ (M.succ b))} : Finset M.D) := by
    simp only [mem_singleton]; exact Ne.symm n32
  have e := fch_eq M.fl1345 b
  have hin : 0 ≤ ∑ x ∈ orbitF M.succ b, ∑ g, M.fl1345 x g :=
    sum_nonneg fun x _ => sum_nonneg fun g _ => fl1345_nonneg x g
  have hout : ∑ x ∈ orbitF M.succ b, ∑ r, M.fl1345 r x = ∑ r, M.fl1345 r b +
      ∑ r, M.fl1345 r (M.succ b) + ∑ r, M.fl1345 r (M.succ (M.succ b)) +
      ∑ r, M.fl1345 r (M.succ (M.succ (M.succ b))) := by
    rw [hO, sum_insert m1, sum_insert m2, sum_insert m3, sum_singleton]; ring
  rw [hout, out_noninner N0, out_noninner N3] at e
  unfold chg4 at e; rw [hqb.1, hqb.2] at e
  unfold ch5
  have hc := q1_ch3 hqb hA
  -- bounds on each dart
  have w4 : ∀ x : M.D, 3 * M.fl4 (M.rev x) x ≤ if M.R4 (M.rev x) then 1 / 2 else 0 := by
    intro x; unfold fl4
    split_ifs with h1 h2 h2
    · norm_num
    · exact absurd h1.1 h2
    · norm_num
    · norm_num
  have wi : ∀ x : M.D, M.Inner x →
      3 * ∑ r, M.fl1345 r x ≤ if M.Giv x then 1 else 1 / 2 := by
    intro x hx
    split_ifs with hg
    · have := out_le hl hnp hF3 x
      have hw : M.wt x = 1 := by unfold wt; rw [if_neg hx.1, if_neg hx.2]; norm_num
      linarith
    · exact out_inner hx hg
  have a0 := w4 b
  have a3 := w4 (M.succ (M.succ (M.succ b)))
  have a1 := wi _ I1
  have a2 := wi _ I2
  have hR4b : M.R4 (M.rev b) → 0 < M.ch3 b := fun h => by
    have := h.2.2.2.1; rwa [M.rev_rev] at this
  have mo3 : M.succ (M.succ (M.succ b)) ∈ orbitF M.succ b :=
    apply_mem_orbitF _ (apply_mem_orbitF _ (apply_mem_orbitF _ (self_mem_orbitF _ _)))
  have hR4c : M.R4 (M.rev (M.succ (M.succ (M.succ b)))) → 0 < M.ch3 b := fun h => by
    have := h.2.2.2.1; rwa [M.rev_rev, ch3_orbit mo3] at this
  have P := prop211 hl hnp hF3 hqb hA
  by_cases G1 : M.Giv (M.succ b) <;> by_cases G2 : M.Giv (M.succ (M.succ b))
  · have c0 : M.ch3 b = 0 := by rw [hc, giv_out _ G1, giv_out _ G2]; norm_num
    rw [if_pos G1] at a1; rw [if_pos G2] at a2
    rw [if_neg (fun h => by linarith [hR4b h])] at a0
    rw [if_neg (fun h => by linarith [hR4c h])] at a3
    rw [e]; push_cast; linarith
  · have c1 : M.ch3 b = 1 := by rw [hc, giv_out _ G1, nogiv_out _ G2]; norm_num
    rw [if_pos G1] at a1; rw [if_neg G2] at a2
    have := P c1
    by_cases H : M.R4 (M.rev b)
    · rw [if_pos H] at a0
      rw [if_neg (fun h => this ⟨H, h⟩)] at a3
      rw [e]; push_cast; linarith
    · rw [if_neg H] at a0
      have : 3 * M.fl4 (M.rev (M.succ (M.succ (M.succ b)))) (M.succ (M.succ (M.succ b))) ≤ 1 / 2 := by
        split_ifs at a3 <;> linarith
      rw [e]; push_cast; linarith
  · have c1 : M.ch3 b = 1 := by rw [hc, nogiv_out _ G1, giv_out _ G2]; norm_num
    rw [if_neg G1] at a1; rw [if_pos G2] at a2
    have := P c1
    by_cases H : M.R4 (M.rev b)
    · rw [if_pos H] at a0
      rw [if_neg (fun h => this ⟨H, h⟩)] at a3
      rw [e]; push_cast; linarith
    · rw [if_neg H] at a0
      have : 3 * M.fl4 (M.rev (M.succ (M.succ (M.succ b)))) (M.succ (M.succ (M.succ b))) ≤ 1 / 2 := by
        split_ifs at a3 <;> linarith
      rw [e]; push_cast; linarith
  · rw [if_neg G1] at a1; rw [if_neg G2] at a2
    have b0 : 3 * M.fl4 (M.rev b) b ≤ 1 / 2 := by split_ifs at a0 <;> linarith
    have b3 : 3 * M.fl4 (M.rev (M.succ (M.succ (M.succ b)))) (M.succ (M.succ (M.succ b))) ≤ 1 / 2 := by
      split_ifs at a3 <;> linarith
    rw [e]; push_cast; linarith

/-! ### Proposition 2.13 -/

/-- `0`-pentagon. -/
def Pent0 (d : M.D) : Prop := M.fs d = 5 ∧ M.fr d = 0

/-- **Proposition 2.13** (Ackerman): every face that is not a `0`-pentagon has `ch₅ ≥ 0`. -/
theorem ch5_nonneg (hl : M.Local 4) (hnp : M.NoParX) (hF3 : M.Faces3) (d : M.D)
    (hp : ¬ M.Pent0 d) : 0 ≤ M.ch5 d := by
  have hg := ch5_gen hl hnp hF3 d
  have h3 : 3 ≤ M.fs d := hF3 d
  have hfr : M.fr d ≤ M.fs d := card_filter_le _ _
  by_cases hs : 6 ≤ M.fs d
  · have : (6 : ℚ) ≤ M.fs d := by exact_mod_cast hs
    have : (0 : ℚ) ≤ M.fr d := Nat.cast_nonneg _
    linarith
  rcases (show M.fs d = 3 ∨ M.fs d = 4 ∨ M.fs d = 5 by omega) with h | h | h
  · rcases (show M.fr d = 0 ∨ M.fr d = 1 ∨ 2 ≤ M.fr d by omega) with r | r | r
    · exact ch5_tri0 hl hnp hF3 ⟨h, r⟩
    · exact ch5_tri1 hl hnp hF3 ⟨h, r⟩
    · have : (2 : ℚ) ≤ M.fr d := by exact_mod_cast r
      rw [h] at hg; push_cast at hg; linarith
  · rcases (show M.fr d = 0 ∨ M.fr d = 1 ∨ 2 ≤ M.fr d by omega) with r | r | r
    · exact ch5_q0 hl hnp hF3 ⟨h, r⟩
    · exact ch5_q1 hl hnp hF3 ⟨h, r⟩
    · have : (2 : ℚ) ≤ M.fr d := by exact_mod_cast r
      rw [h] at hg; push_cast at hg; linarith
  · have r : 1 ≤ M.fr d := by
      by_contra hr; exact hp ⟨h, by omega⟩
    have : (1 : ℚ) ≤ M.fr d := by exact_mod_cast r
    rw [h] at hg; push_cast at hg; linarith

end OMA.AlbertsonFoundations.Maps.PMap

#print axioms OMA.AlbertsonFoundations.Maps.PMap.prop211
#print axioms OMA.AlbertsonFoundations.Maps.PMap.ch5_q1
#print axioms OMA.AlbertsonFoundations.Maps.PMap.ch5_nonneg
