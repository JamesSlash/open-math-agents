import Albertson.AckS45

/-!
# Prop. 2.13 for `0`-triangles, `0`-quadrilaterals and `1`-triangles

* Faces that give nothing in Steps 1–5 keep `ch₅ ≥ ch₃` (`ch5_ge_ch3`).
* `0`-triangles and `0`-quadrilaterals give nothing and have `ch₃ = 0`.
* `1`-triangles give nothing; one with `ch₃ < 0` receives `1/6` in Step 4 (Prop. 2.9 and the
  rule 4(a)/(b), `s4_exists`), and, if still negative, `1/6` in Step 5.
Credit: Ackerman, Comput. Geom. 85 (2019), arXiv:1509.01932.
-/

set_option linter.unusedSectionVars false

open Finset Classical Equiv
noncomputable section

universe u

namespace OMA.AlbertsonFoundations.Maps.PMap

open Discharge2

variable {M : PMap.{u}}

lemma fch_eq (fl : M.D → M.D → ℚ) (d : M.D) : M.fch fl d = M.chg4 d -
    3 * ∑ x ∈ orbitF M.succ d, ∑ r, fl r x + 3 * ∑ x ∈ orbitF M.succ d, ∑ g, fl x g := by
  unfold fch
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, face_chg4, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Charge comparison for a face that gives nothing in Steps 1–5. -/
lemma ch5_ge_of_nogive (d : M.D) (h0 : ∀ x ∈ orbitF M.succ d, ∀ r, M.fl1345 r x = 0) :
    M.ch3 d + 3 * ∑ x ∈ orbitF M.succ d, ∑ g, M.fl4 x g + 3 * ∑ x ∈ orbitF M.succ d, ∑ g, M.fl5 x g
      ≤ M.ch5 d ∧
    M.ch4 d + 3 * ∑ x ∈ orbitF M.succ d, ∑ g, M.fl5 x g ≤ M.ch5 d ∧
    M.ch3 d + 3 * ∑ x ∈ orbitF M.succ d, ∑ g, M.fl4 x g ≤ M.ch4 d := by
  have z : ∀ x ∈ orbitF M.succ d, ∀ r, M.fl13 r x = 0 ∧ M.fl4 r x = 0 ∧ M.fl5 r x = 0 := by
    intro x hx r
    have h := h0 x hx r
    unfold fl1345 fl134 at h
    have a := fl13_nonneg (M := M) r x; have b := fl4_nonneg (M := M) r x
    have c := fl5_nonneg (M := M) r x
    refine ⟨by linarith, by linarith, by linarith⟩
  have o13 : ∑ x ∈ orbitF M.succ d, ∑ r, M.fl13 r x = 0 :=
    sum_eq_zero fun x hx => sum_eq_zero fun r _ => (z x hx r).1
  have o134 : ∑ x ∈ orbitF M.succ d, ∑ r, M.fl134 r x = 0 :=
    sum_eq_zero fun x hx => sum_eq_zero fun r _ => by unfold fl134; rw [(z x hx r).1, (z x hx r).2.1]; simp
  have o1345 : ∑ x ∈ orbitF M.succ d, ∑ r, M.fl1345 r x = 0 :=
    sum_eq_zero fun x hx => sum_eq_zero fun r _ => h0 x hx r
  have s1 : ∑ x ∈ orbitF M.succ d, ∑ g, M.fl134 x g = ∑ x ∈ orbitF M.succ d, ∑ g, M.fl13 x g +
      ∑ x ∈ orbitF M.succ d, ∑ g, M.fl4 x g := by
    unfold fl134; simp only [Finset.sum_add_distrib]
  have s2 : ∑ x ∈ orbitF M.succ d, ∑ g, M.fl1345 x g = ∑ x ∈ orbitF M.succ d, ∑ g, M.fl134 x g +
      ∑ x ∈ orbitF M.succ d, ∑ g, M.fl5 x g := by
    unfold fl1345; simp only [Finset.sum_add_distrib]
  unfold ch3 ch4 ch5
  rw [fch_eq, fch_eq, fch_eq, o13, o134, o1345, s2, s1]
  refine ⟨by linarith, by linarith, by linarith⟩

lemma nogive_tri {k : ℕ} (hl : M.Local k) (hnp : M.NoParX) (hF3 : M.Faces3) {d : M.D}
    (h3 : M.fs d = 3) (hc : M.ch3 d ≤ 0) : ∀ x ∈ orbitF M.succ d, ∀ r, M.fl1345 r x = 0 := by
  intro x hx r
  have hx3 : M.fs x = 3 := by rw [M.fs_of_mem hx, h3]
  have nw : ∀ z, M.fs z = 3 → M.Inner z → M.wend z ≠ x := by
    intro z hz hi he
    rcases M.wend_size hl hnp hF3 hz hi.1 hi.2 with h | h <;> rw [he, hx3] at h <;> omega
  unfold fl1345 fl134 fl13 fl4 fl5
  rw [if_neg, if_neg, if_neg]
  · norm_num
  · rintro ⟨h5, rfl⟩; exact nw r h5.1.1 h5.2.1 rfl
  · rintro ⟨h4, rfl⟩
    have := h4.2.2.2.1; rw [ch3_orbit hx] at this; linarith
  · rintro ⟨h13, rfl⟩; exact nw r (recv_fs h13) (M.recv_inner h13) rfl

lemma nogive_q0 {k : ℕ} (hl : M.Local k) (hnp : M.NoParX) (hF3 : M.Faces3) {d : M.D}
    (hq : M.Quad0 d) : ∀ x ∈ orbitF M.succ d, ∀ r, M.fl1345 r x = 0 := by
  intro x hx r
  have hxq : M.Quad0 x := by unfold Quad0; rw [M.fs_of_mem hx, M.fr_of_mem hx]; exact hq
  have hc : M.ch3 x = 0 := (M.obs28 hl hnp hF3 x).2.2.2.1 hxq
  unfold fl1345 fl134 fl13 fl4 fl5
  rw [if_neg, if_neg, if_neg]
  · norm_num
  · rintro ⟨h5, rfl⟩
    exact M.wend_spec r (fun h => absurd (h.1.symm.trans h5.1.1) (by norm_num)) hxq
  · rintro ⟨h4, rfl⟩
    have := h4.2.2.2.1; linarith
  · rintro ⟨h13, rfl⟩; exact M.wend_spec r (M.recv_nq h13) hxq

theorem ch5_tri0 {k : ℕ} (hl : M.Local k) (hnp : M.NoParX) (hF3 : M.Faces3) {d : M.D}
    (h : M.Tri0 d) : 0 ≤ M.ch5 d := by
  have hc : M.ch3 d = 0 := (M.obs28 hl hnp hF3 d).2.2.2.2.2.1 h
  have := (ch5_ge_of_nogive d (nogive_tri hl hnp hF3 h.1 hc.le)).1
  have a : 0 ≤ ∑ x ∈ orbitF M.succ d, ∑ g, M.fl4 x g :=
    sum_nonneg fun x _ => sum_nonneg fun g _ => fl4_nonneg x g
  have b : 0 ≤ ∑ x ∈ orbitF M.succ d, ∑ g, M.fl5 x g :=
    sum_nonneg fun x _ => sum_nonneg fun g _ => fl5_nonneg x g
  linarith

theorem ch5_q0 {k : ℕ} (hl : M.Local k) (hnp : M.NoParX) (hF3 : M.Faces3) {d : M.D}
    (h : M.Quad0 d) : 0 ≤ M.ch5 d := by
  have hc : M.ch3 d = 0 := (M.obs28 hl hnp hF3 d).2.2.2.1 h
  have := (ch5_ge_of_nogive d (nogive_q0 hl hnp hF3 h)).1
  have a : 0 ≤ ∑ x ∈ orbitF M.succ d, ∑ g, M.fl4 x g :=
    sum_nonneg fun x _ => sum_nonneg fun g _ => fl4_nonneg x g
  have b : 0 ≤ ∑ x ∈ orbitF M.succ d, ∑ g, M.fl5 x g :=
    sum_nonneg fun x _ => sum_nonneg fun g _ => fl5_nonneg x g
  linarith

/-! ### Values of `ch₃` on `1`-quadrilaterals -/

lemma three_out13 (x : M.D) : 3 * ∑ r, M.fl13 r x = 0 ∨ 3 * ∑ r, M.fl13 r x = 1 := by
  by_cases h : M.Giv x
  · right
    obtain ⟨r0, h0, hw⟩ := h
    rw [Finset.sum_eq_single r0]
    · unfold fl13; rw [if_pos ⟨h0, hw.symm⟩]; norm_num
    · intro b _ hb; unfold fl13; rw [if_neg]; rintro ⟨hb', hw'⟩
      exact hb (M.wend_inj (M.recv_nq hb') (M.recv_nq h0) (hw'.symm.trans hw.symm))
    · simp
  · left
    rw [Finset.sum_eq_zero]; · norm_num
    intro r _; unfold fl13; rw [if_neg]; rintro ⟨hr, rfl⟩; exact h ⟨r, hr, rfl⟩

lemma q1_vals {k : ℕ} (hl : M.Local k) (hnp : M.NoParX) (hF3 : M.Faces3) {g : M.D}
    (h : M.Q1 g) : M.ch3 g = 0 ∨ M.ch3 g = 1 ∨ M.ch3 g = 2 := by
  obtain ⟨b, hbo, hb⟩ : ∃ b ∈ orbitF M.succ g, M.real (M.tail b) := by
    have : 0 < M.fr g := by rw [h.2]; norm_num
    unfold fr at this
    obtain ⟨b, hb⟩ := card_pos.mp this
    exact ⟨b, (mem_filter.mp hb).1, (mem_filter.mp hb).2⟩
  rw [← ch3_orbit hbo]
  have h4 : M.fs b = 4 := by rw [M.fs_of_mem hbo]; exact h.1
  have h1 : M.fr b = 1 := by rw [M.fr_of_mem hbo]; exact h.2
  obtain ⟨h4', hO, n1, n2, n3, n21, n31, n32⟩ := orbit4 M.succ b h4
  have e := fch_eq M.fl13 b
  have i0 : ∑ x ∈ orbitF M.succ b, ∑ g, M.fl13 x g = 0 := by
    apply sum_eq_zero; intro x hx; rw [in13_eq, if_neg]
    intro hr; have := recv_fs hr; rw [M.fs_of_mem hx, h4] at this; omega
  have m1 : b ∉ ({M.succ b, M.succ (M.succ b), M.succ (M.succ (M.succ b))} : Finset M.D) := by
    simp only [mem_insert, mem_singleton, not_or]; exact ⟨Ne.symm n1, Ne.symm n2, Ne.symm n3⟩
  have m2 : M.succ b ∉ ({M.succ (M.succ b), M.succ (M.succ (M.succ b))} : Finset M.D) := by
    simp only [mem_insert, mem_singleton, not_or]; exact ⟨Ne.symm n21, Ne.symm n31⟩
  have m3 : M.succ (M.succ b) ∉ ({M.succ (M.succ (M.succ b))} : Finset M.D) := by
    simp only [mem_singleton]; exact Ne.symm n32
  rw [i0, hO, sum_insert m1, sum_insert m2, sum_insert m3, sum_singleton] at e
  have z0 : ∑ r, M.fl13 r b = 0 := (M.out13_le b).2 (fun hi => hi.1 hb)
  have z3 : ∑ r, M.fl13 r (M.succ (M.succ (M.succ b))) = 0 :=
    (M.out13_le _).2 (fun hi => hi.2 (by rw [head_eq_tail_succ, h4']; exact hb))
  rw [z0, z3] at e
  unfold chg4 at e; rw [h4, h1] at e
  unfold ch3
  rcases three_out13 (M.succ b) with a | a <;> rcases three_out13 (M.succ (M.succ b)) with c | c
  · right; right; rw [e]; push_cast; linarith
  · right; left; rw [e]; push_cast; linarith
  · right; left; rw [e]; push_cast; linarith
  · left; rw [e]; push_cast; linarith

/-! ### `1`-triangles -/

lemma ch5_orbit {x y : M.D} (h : y ∈ orbitF M.succ x) : M.ch5 y = M.ch5 x := by
  unfold ch5 fch; rw [orbitF_eq _ h]

/-- Neighbour through `x`: a `1`-quadrilateral there has `ch₃ ≥ 1/3`. -/
lemma nb_tail_ge (hl : M.Local 4) (hnp : M.NoParX) {r : M.D} (hT : M.Tri1 r) (hI : M.Inner r)
    (hq : M.Q1 (M.rev (M.succ (M.succ r))))
    (k2 : M.fr (M.rev (M.succ r)) = 1 ∧ (M.fs (M.rev (M.succ r)) = 3 ∨ M.fs (M.rev (M.succ r)) = 4)) :
    1 ≤ M.ch3 (M.rev (M.succ (M.succ r))) := by
  have hA := tri1_A hT hI
  set g2 := M.rev (M.succ r) with hg2d
  set g1 := M.rev (M.succ (M.succ r)) with hg1d
  have hg2A : M.real (M.tail g2) := by
    show M.real (M.head (M.succ r)); rw [head_eq_tail_succ]; exact hA
  have hg1A : M.real (M.tail (M.succ g1)) := by
    rw [M.tail_succ]; show M.real (M.tail (M.rev g1)); rw [hg1d, M.rev_rev]; exact hA
  have hu : ¬ M.real (M.head (M.St r)) := by
    have S2 : M.St r = M.succ g2 := by rw [St_apply, succ_apply, hg2d, M.rev_rev]; rfl
    rw [S2, head_eq_tail_succ]
    have := fr1_other k2.1 hg2A (n := 2) (by norm_num) (by rcases k2.2 with h | h <;> omega)
    simpa [pow_succ, Perm.mul_apply] using this
  have := M.q1_ge (by rw [fs_succ]; exact hq.1) (by rw [fr_succ]; exact hq.2) hg1A
    (fun ⟨⟨r2, h2, w2⟩, ⟨r1, h1, w1⟩⟩ => p29_tail hl hnp hT hI hq.1 hu h1 h2 w1 w2)
  rw [fch_succ] at this
  exact this

/-- Neighbour through `y`. -/
lemma nb_head_ge (hl : M.Local 4) (hnp : M.NoParX) {r : M.D} (hT : M.Tri1 r) (hI : M.Inner r)
    (hq : M.Q1 (M.rev (M.succ r)))
    (k1 : M.fr (M.rev (M.succ (M.succ r))) = 1 ∧
      (M.fs (M.rev (M.succ (M.succ r))) = 3 ∨ M.fs (M.rev (M.succ (M.succ r))) = 4)) :
    1 ≤ M.ch3 (M.rev (M.succ r)) := by
  have hA := tri1_A hT hI
  have hr3 := M.succ3 hT.1
  set g2 := M.rev (M.succ r) with hg2d
  set g1 := M.rev (M.succ (M.succ r)) with hg1d
  have hg2A : M.real (M.tail g2) := by
    show M.real (M.head (M.succ r)); rw [head_eq_tail_succ]; exact hA
  have hg1A : M.real (M.tail (M.succ g1)) := by
    rw [M.tail_succ]; show M.real (M.tail (M.rev g1)); rw [hg1d, M.rev_rev]; exact hA
  have hx : ¬ M.real (M.head (M.St (M.rev r))) := by
    obtain ⟨n, hn0, hnf, hq⟩ : ∃ n, 0 < n ∧ n < M.fs (M.succ g1) ∧
        M.succ ((M.succ ^ n) (M.succ g1)) = g1 := by
      rcases k1.2 with h | h
      · refine ⟨1, by norm_num, by rw [fs_succ, h]; norm_num, ?_⟩
        simpa [pow_succ, Perm.mul_apply] using M.succ3 h
      · refine ⟨2, by norm_num, by rw [fs_succ, h]; norm_num, ?_⟩
        simpa [pow_succ, Perm.mul_apply] using M.succ4 h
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
    exact fr1_other (by rw [fr_succ]; exact k1.1) hg1A hn0 hnf
  exact M.q1_ge hq.1 hq.2 hg2A (fun ⟨⟨r1, h1, w1⟩, ⟨r2, h2, w2⟩⟩ =>
    p29_head hl hnp hT hI hq.1 hx h1 h2 w1 w2)

/-- Step 4 rule, one orientation: if the neighbour across `x` is positive, `t` receives. -/
lemma s4_one {k : ℕ} (hl : M.Local k) (hnp : M.NoParX) (hF3 : M.Faces3) {x x' : M.D}
    (hx : M.Tri1 x ∧ ¬ M.Inner x ∧ M.ch3 x < 0) (hx' : M.Tri1 x' ∧ ¬ M.Inner x' ∧ M.ch3 x' < 0)
    (ho : M.rev (M.oth x) = M.rev x') (hfr : 1 ≤ M.fr (M.rev x'))
    (F' : M.Q1 (M.rev x') → M.fr (M.rev x) = 1 → (M.fs (M.rev x) = 3 ∨ M.fs (M.rev x) = 4) →
      1 ≤ M.ch3 (M.rev x'))
    (hp : 0 < M.ch3 (M.rev x)) : M.R4 x ∨ M.R4 x' := by
  by_cases ha : ¬ M.Q1 (M.rev x) ∨ 1 < M.ch3 (M.rev x)
  · left; exact ⟨hx.1, hx.2.1, hx.2.2, hp, ha.elim Or.inl (fun h => Or.inr (Or.inl h))⟩
  push Not at ha
  have h1 : M.ch3 (M.rev x) = 1 := by
    rcases q1_vals hl hnp hF3 ha.1 with e | e | e <;> rw [e] at hp ha ⊢ <;> linarith [ha.2]
  have mkb : (M.Tri1 (M.rev x') ∨ (M.Q1 (M.rev x') ∧ M.ch3 (M.rev x') = 1)) → M.R4 x :=
    fun h => ⟨hx.1, hx.2.1, hx.2.2, hp, Or.inr (Or.inr ⟨h1, by rw [ho]; exact h⟩)⟩
  by_cases t' : M.Tri1 (M.rev x')
  · left; exact mkb (Or.inl t')
  by_cases p' : 0 < M.ch3 (M.rev x')
  · by_cases a' : ¬ M.Q1 (M.rev x') ∨ 1 < M.ch3 (M.rev x')
    · right; exact ⟨hx'.1, hx'.2.1, hx'.2.2, p', a'.elim Or.inl (fun h => Or.inr (Or.inl h))⟩
    · push Not at a'
      left; apply mkb; right; refine ⟨a'.1, ?_⟩
      rcases q1_vals hl hnp hF3 a'.1 with e | e | e <;> rw [e] at p' a' ⊢ <;> linarith [a'.2]
  · push Not at p'
    rcases M.nonpos_cases hl hnp hF3 (M.rev x') hfr p' with h | h
    · exact absurd h t'
    · have := F' h ha.1.2 (Or.inr ha.1.1); linarith

lemma le_in {fl : M.D → M.D → ℚ} (hn : ∀ r g, 0 ≤ fl r g) {d x0 : M.D} (hx : x0 ∈ orbitF M.succ d)
    (g0 : M.D) : fl x0 g0 ≤ ∑ x ∈ orbitF M.succ d, ∑ g, fl x g :=
  (Finset.single_le_sum (f := fun g => fl x0 g) (fun g _ => hn x0 g) (mem_univ g0)).trans
    (Finset.single_le_sum (f := fun x => ∑ g, fl x g)
      (fun x _ => Finset.sum_nonneg fun g _ => hn x g) hx)

/-- **Prop. 2.13 for `1`-triangles.** -/
theorem ch5_tri1 (hl : M.Local 4) (hnp : M.NoParX) (hF3 : M.Faces3) {d : M.D} (hT : M.Tri1 d) :
    0 ≤ M.ch5 d := by
  obtain ⟨a, hao, ha⟩ : ∃ a ∈ orbitF M.succ d, M.real (M.tail a) := by
    have : 0 < M.fr d := by rw [hT.2]; norm_num
    unfold fr at this
    obtain ⟨b, hb⟩ := card_pos.mp this
    exact ⟨b, (mem_filter.mp hb).1, (mem_filter.mp hb).2⟩
  have hTa : M.Tri1 a := ⟨by rw [M.fs_of_mem hao]; exact hT.1, by rw [M.fr_of_mem hao]; exact hT.2⟩
  have ha3 := M.succ3 hTa.1
  set r := M.succ a with hrd
  have hro : r ∈ orbitF M.succ d := apply_mem_orbitF _ hao
  rw [← ch5_orbit hro]
  have hTr : M.Tri1 r := ⟨by rw [fs_succ]; exact hTa.1, by rw [fr_succ]; exact hTa.2⟩
  have hr2 : M.succ (M.succ r) = a := ha3
  have hI : M.Inner r := by
    refine ⟨?_, ?_⟩
    · rw [M.tail_succ]; exact fun h => tri1_not_rr hTa ⟨ha, h⟩
    · rw [head_eq_tail_succ]
      have := fr1_other hTa.2 ha (n := 2) (by norm_num) (by rw [hTa.1]; norm_num)
      simpa [pow_succ, Perm.mul_apply] using this
  have hr3 := M.succ3 hTr.1
  have hc3 : M.ch3 r ≤ 0 := by
    rcases (M.obs28 hl hnp hF3 r).2.2.2.2.2.2.1 hTr with e | e <;> unfold ch3 <;> rw [e] <;> norm_num
  have h0 := nogive_tri hl hnp hF3 hTr.1 hc3
  obtain ⟨c1, c2, c3⟩ := ch5_ge_of_nogive r h0
  have n4 : 0 ≤ ∑ x ∈ orbitF M.succ r, ∑ g, M.fl4 x g :=
    sum_nonneg fun x _ => sum_nonneg fun g _ => fl4_nonneg x g
  have n5 : 0 ≤ ∑ x ∈ orbitF M.succ r, ∑ g, M.fl5 x g :=
    sum_nonneg fun x _ => sum_nonneg fun g _ => fl5_nonneg x g
  rcases (M.obs28 hl hnp hF3 r).2.2.2.2.2.2.1 hTr with e | e
  swap
  · have : M.ch3 r = 0 := e
    linarith
  have hneg : M.ch3 r = -1 := e
  -- Step 4 gives at least `1/6`
  have hA : M.real (M.tail (M.succ (M.succ r))) := by rw [hr2]; exact ha
  have m1 : M.succ r ∈ orbitF M.succ r := apply_mem_orbitF _ (self_mem_orbitF _ _)
  have m2 : M.succ (M.succ r) ∈ orbitF M.succ r := apply_mem_orbitF _ m1
  have X1 : M.Tri1 (M.succ r) ∧ ¬ M.Inner (M.succ r) ∧ M.ch3 (M.succ r) < 0 :=
    ⟨⟨by rw [fs_succ]; exact hTr.1, by rw [fr_succ]; exact hTr.2⟩,
      fun h => h.2 (by rw [head_eq_tail_succ]; exact hA), by rw [ch3_orbit m1]; linarith⟩
  have X2 : M.Tri1 (M.succ (M.succ r)) ∧ ¬ M.Inner (M.succ (M.succ r)) ∧
      M.ch3 (M.succ (M.succ r)) < 0 :=
    ⟨⟨by rw [fs_succ, fs_succ]; exact hTr.1, by rw [fr_succ, fr_succ]; exact hTr.2⟩,
      fun h => h.1 hA, by rw [ch3_orbit m2]; linarith⟩
  have O1 : M.rev (M.oth (M.succ r)) = M.rev (M.succ (M.succ r)) := by
    unfold oth; rw [if_neg (by rw [M.tail_succ]; exact hI.2)]
  have O2 : M.rev (M.oth (M.succ (M.succ r))) = M.rev (M.succ r) := by
    unfold oth; rw [if_pos hA, hr3]
  have g2A : M.real (M.tail (M.rev (M.succ r))) := by
    show M.real (M.head (M.succ r)); rw [head_eq_tail_succ]; exact hA
  have g1A : M.real (M.tail (M.succ (M.rev (M.succ (M.succ r))))) := by
    rw [M.tail_succ]; show M.real (M.tail (M.rev (M.rev _))); rw [M.rev_rev]; exact hA
  have fr_pos : ∀ z : M.D, M.real (M.tail z) → 1 ≤ M.fr z := fun z hz => by
    unfold fr; apply card_pos.mpr; exact ⟨z, mem_filter.mpr ⟨self_mem_orbitF _ _, hz⟩⟩
  have fr2 := fr_pos _ g2A
  have fr1 : 1 ≤ M.fr (M.rev (M.succ (M.succ r))) := by rw [← fr_succ]; exact fr_pos _ g1A
  have hR4 : M.R4 (M.succ r) ∨ M.R4 (M.succ (M.succ r)) := by
    rcases M.prop29 hl hnp hF3 hTr hI (by show M.ch3 r < 0; linarith) with p | p
    · exact s4_one hl hnp hF3 X1 X2 O1 fr1
        (fun hq f e => nb_tail_ge hl hnp hTr hI hq ⟨f, e⟩) p
    · exact (s4_one hl hnp hF3 X2 X1 O2 fr2
        (fun hq f e => nb_head_ge hl hnp hTr hI hq ⟨f, e⟩) p).symm
  have hin4 : 1 / 6 ≤ ∑ x ∈ orbitF M.succ r, ∑ g, M.fl4 x g := by
    rcases hR4 with h | h
    · have := le_in fl4_nonneg m1 (M.rev (M.succ r))
      unfold fl4 at this; rw [if_pos ⟨h, rfl⟩] at this; exact this
    · have := le_in fl4_nonneg m2 (M.rev (M.succ (M.succ r)))
      unfold fl4 at this; rw [if_pos ⟨h, rfl⟩] at this; exact this
  by_cases h4 : M.ch4 r < 0
  · have hin5 : 1 / 6 ≤ ∑ x ∈ orbitF M.succ r, ∑ g, M.fl5 x g := by
      have := le_in fl5_nonneg (self_mem_orbitF _ r) (M.wend r)
      unfold fl5 at this; rw [if_pos ⟨⟨hTr, hI, h4⟩, rfl⟩] at this; exact this
    linarith
  · linarith

end OMA.AlbertsonFoundations.Maps.PMap

#print axioms OMA.AlbertsonFoundations.Maps.PMap.ch5_tri0
#print axioms OMA.AlbertsonFoundations.Maps.PMap.ch5_q0
#print axioms OMA.AlbertsonFoundations.Maps.PMap.q1_vals
#print axioms OMA.AlbertsonFoundations.Maps.PMap.ch5_tri1
