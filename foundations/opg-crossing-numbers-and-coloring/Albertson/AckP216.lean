import Albertson.AckP214

/-!
# Ackerman's Proposition 2.16

Let `f` be a `0`-pentagon with darts `d₀, …, d₄` (`dᵢ₊₁ = succ dᵢ`), and write `eᵢ` for the edge
of `dᵢ` and `(Aᵢ, Bᵢ)` for the edge of `G` containing it (`own dᵢ`).  Suppose `f` gives in Step 1
through `d₀` and `d₁` (to `0`-triangles `t₀`, `t₁`), and that the receiver through `d₃` is a
`0`-triangle or a `1`-triangle whose wedge has exactly one `0`-quadrilateral.  If `ch₅(f) < 0`, then
`f` receives at least `2/3` (scaled: `2`) in Step 6 from its vertex-neighbour `f₀` at the common
vertex of `d₀` and `d₁`.

Proof (Ackerman): the edges `(A₂, B₂)` and `(A₄, B₄)` carry four crossings among the vertices of
`t₁`, `f`, `t₃` (resp. `t₀`, `f`, `t₃`), so the wedges of `t₀`, `t₁` are empty and both edges end
at real vertices `A₂`, `B₄` right after the apexes `w₁`, `w₀` (`real_end`).  `A₂ ≠ B₄` (goodness
or no parallel edges), so `f₀ = A₂ w₁ v₀ w₀ B₄ …` has two real corners.  Not both vertex-neighbours
of `f₀` at `w₀`, `w₁` are `0`-pentagons (else `(A₀, B₀)` has five crossings), so
`|P'(f₀)| ≤ |f₀| − |V(f₀)| − 1` and Prop. 2.14's count gives the share `≥ 2/3`.

Credit: Ackerman, Comput. Geom. 85 (2019), arXiv:1509.01932, Proposition 2.16.
-/

set_option linter.unusedSectionVars false

open Finset Classical Equiv
noncomputable section

universe u

namespace OMA.AlbertsonFoundations.Maps.PMap

open Discharge2

variable {M : PMap.{u}}

/-! ### Local moves at crossings -/

lemma rot_succ' (c : M.D) : M.rot (M.succ c) = M.St c := rfl

lemma St_rev' (c : M.D) : M.St (M.rev c) = M.rot (M.rot c) := by
  rw [St_apply, M.rev_rev]

lemma St_rev_St {k : ℕ} (hl : M.Local k) {c : M.D} (h : ¬ M.real (M.head c)) :
    M.St (M.rev (M.St c)) = M.rev c := by
  rw [St_rev', St_apply]; exact rot4 hl h

/-- The dart before `rev a` in its face, when `head a` is a crossing. -/
lemma succ_rev_rot2 {k : ℕ} (hl : M.Local k) {a : M.D} (h : ¬ M.real (M.head a)) :
    M.succ (M.rev (M.rot (M.rot (M.succ a)))) = M.rev a := by
  rw [succ_apply, M.rev_rev, succ_apply]; exact rot4 hl h

lemma own_St' {k : ℕ} (hl : M.Local k) {c : M.D} (h : ¬ M.real (M.head c)) :
    M.own (M.St c) = M.own c := by
  rw [St_apply, hl.straight (M.rev c) h, M.own_rev]

lemma fr_of_succ {a b : M.D} (h : M.succ a = b) (hb : M.fr b = 0) : M.fr a = 0 := by
  rw [← M.fr_succ a, h]; exact hb

lemma fr0_1 {c : M.D} (h : M.fr c = 0) : ¬ M.real (M.tail (M.succ c)) := by
  simpa [pow_succ, Perm.mul_apply] using M.fr0_dummy h 1

lemma fr0_2 {c : M.D} (h : M.fr c = 0) : ¬ M.real (M.tail (M.succ (M.succ c))) := by
  simpa [pow_succ, Perm.mul_apply] using M.fr0_dummy h 2

lemma fr0_0 {c : M.D} (h : M.fr c = 0) : ¬ M.real (M.tail c) := by
  simpa using M.fr0_dummy h 0

lemma tri0_nq {r : M.D} (h : M.Tri0 r) : ¬ M.Quad0 r := fun hq => by
  have h1 := h.1; have h2 := hq.1; omega

lemma tri0_inner {r : M.D} (h : M.Tri0 r) : M.Inner r :=
  ⟨fr0_0 h.2, by rw [head_eq_tail_succ]; exact fr0_1 h.2⟩

lemma wend_T {r d : M.D} (hw : M.wend r = d) : (M.T ^ M.wj r) r = M.rev d := by
  rw [← hw]; unfold wend; rw [M.rev_rev]

/-- The face across the giving edge is the last `0`-quadrilateral of the wedge, or the receiver
itself. -/
lemma nb_fr0 {r d : M.D} (hnq : ¬ M.Quad0 r) (hw : M.wend r = d) (h0 : M.wj r = 0 → M.fr r = 0) :
    M.fr (M.rev d) = 0 := by
  have hT := wend_T hw
  rcases Nat.eq_zero_or_pos (M.wj r) with hj | hj
  · rw [hj] at hT; simp only [pow_zero, Perm.one_apply] at hT
    rw [← hT]; exact h0 hj
  · obtain ⟨j, hj'⟩ : ∃ j, M.wj r = j + 1 := ⟨M.wj r - 1, by omega⟩
    rw [hj', T_succ_pow] at hT
    have hq := M.wj_min r hnq (show j < M.wj r by omega)
    rw [← hT, M.fr_succ, M.fr_succ]; exact hq.2

/-- **Five crossings are too many**: four straight steps through crossings, starting at a
crossing, end at a real vertex. -/
lemma real_end (hl : M.Local 4) {c : M.D} (h0 : ¬ M.real (M.tail c)) (h1 : ¬ M.real (M.head c))
    (h2 : ¬ M.real (M.head (M.St c))) (h3 : ¬ M.real (M.head (M.St (M.St c)))) :
    M.real (M.head (M.St (M.St (M.St c)))) := by
  by_contra h4
  have hch : M.OChain (fun i => (M.St ^ i) c) 4 := by
    apply ochain_St
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    · simpa using h1
    · simpa using h2
    · simpa [pow_succ, Perm.mul_apply] using h3
    · simpa [pow_succ, Perm.mul_apply] using h4
  have hcnt := hch.count_le hl
  simp only [pow_zero, Perm.one_apply] at hcnt
  rw [if_neg h0] at hcnt; omega

/-- **Empty wedge, `eₓ` side**: if the edge of `G` through `head d` carries crossings at
`head (succ d)` and one step further, the `0`-triangle receiving through `d` lies on `d`. -/
lemma wedge_empty_Ed (hl : M.Local 4) {r d : M.D} (hT : M.Tri0 r) (hw : M.wend r = d)
    (hv : ¬ M.real (M.head (M.succ d))) (hx : ¬ M.real (M.head (M.St (M.succ d)))) :
    M.rev d = r := by
  have h3 : M.fs r = 3 := hT.1
  set j := M.wj r with hj
  have hD := wend_T hw
  have hE1 : M.Ed r (j + 1) = M.succ d := by
    show M.rot ((M.T ^ j) r) = _
    rw [hD]; rfl
  have hW := M.wedge_chain h3 (tri0_inner hT)
  have C1 : (M.St ^ (j + 1)) (M.Ed r 0) = M.succ d := by rw [← Ed_St h3, hE1]
  have C2 : (M.St ^ (j + 2)) (M.Ed r 0) = M.St (M.succ d) := by
    rw [pow_succ', Perm.mul_apply, C1]
  have hch : M.OChain (fun i => (M.St ^ i) (M.Ed r 0)) (j + 3) := by
    apply ochain_St
    intro i hi
    by_cases hij : i ≤ j
    · rw [← Ed_St h3]; exact (hW i (by omega)).2
    · rcases (show i = j + 1 ∨ i = j + 2 by omega) with rfl | rfl
      · rw [C1]; exact hv
      · rw [C2]; exact hx
  have hcnt := hch.count_le hl
  simp only [pow_zero, Perm.one_apply] at hcnt
  rw [if_neg (show ¬ M.real (M.tail (M.Ed r 0)) from fr0_2 hT.2)] at hcnt
  have hj0 : M.wj r = 0 := by omega
  rw [hj0] at hD; simp only [pow_zero, Perm.one_apply] at hD
  exact hD.symm

/-- **Empty wedge, `e_y` side**: the mirror statement, for the edge of `G` through
`tail (succ e)`. -/
lemma wedge_empty_Gd (hl : M.Local 4) {r e : M.D} (hT : M.Tri0 r) (hw : M.wend r = M.succ e)
    (he1 : ¬ M.real (M.head e)) (he2 : ¬ M.real (M.tail e))
    (hx : ¬ M.real (M.head (M.rot (M.rot e)))) :
    M.rev (M.succ e) = r := by
  have hnq := tri0_nq hT
  have hy : ¬ M.real (M.head r) := (tri0_inner hT).2
  set j := M.wj r with hj
  have hD := wend_T hw
  have hG := Gd_St hl hnq hy
  have C0 : (M.St ^ j) (M.rev (M.succ r)) = M.rev (M.St e) := by
    rw [hG j le_rfl, hD, succ_rev, rot_succ']
  have C1 : (M.St ^ (j + 1)) (M.rev (M.succ r)) = M.rev e := by
    rw [pow_succ', Perm.mul_apply, C0, St_rev_St hl he1]
  have C2 : (M.St ^ (j + 2)) (M.rev (M.succ r)) = M.rot (M.rot e) := by
    rw [pow_succ', Perm.mul_apply, C1, St_rev']
  have hch : M.OChain (fun i => (M.St ^ i) (M.rev (M.succ r))) (j + 3) := by
    apply ochain_St
    intro i hi
    by_cases hij : i ≤ j
    · rw [hG i hij]
      rw [M.head_rev, M.tail_succ]; exact M.head_Tpow hnq hy i hij
    · rcases (show i = j + 1 ∨ i = j + 2 by omega) with rfl | rfl
      · rw [C1, M.head_rev]; exact he2
      · rw [C2]; exact hx
  have hcnt := hch.count_le hl
  simp only [pow_zero, Perm.one_apply] at hcnt
  rw [if_neg (show ¬ M.real (M.tail (M.rev (M.succ r))) from by
    show ¬ M.real (M.head (M.succ r)); rw [head_eq_tail_succ]; exact fr0_2 hT.2)] at hcnt
  have hj0 : M.wj r = 0 := by omega
  rw [hj0] at hD; simp only [pow_zero, Perm.one_apply] at hD
  exact hD.symm

/-! ### Corners of faces with no real vertex -/

lemma head_St_of {a : M.D} (hf : M.fr (M.rev (M.succ a)) = 0) : ¬ M.real (M.head (M.St a)) := by
  rw [← rot_succ', ← succ_rev, head_eq_tail_succ]; exact fr0_2 hf

lemma head_pred_of {k : ℕ} (hl : M.Local k) {a : M.D} (h : ¬ M.real (M.head a))
    (hf : M.fr (M.rev a) = 0) : ¬ M.real (M.head (M.rot (M.rot (M.succ a)))) :=
  fr0_0 (fr_of_succ (succ_rev_rot2 hl h) hf)

/-- `P'(f)` misses a crossing corner whose vertex-neighbour is not a negative `0`-pentagon. -/
lemma pv_card_lt {g x : M.D} (hx : M.succ.SameCycle g x) (hr : ¬ M.real (M.tail x))
    (hn : ¬ M.NegP (M.rot (M.rot x))) : (M.Pv g).card + M.fr g + 1 ≤ M.fs g := by
  unfold Pv fr fs
  have h1 : ((orbitF M.succ g).filter fun x => ¬ M.real (M.tail x) ∧
      M.NegP (M.rot (M.rot x))).card <
      ((orbitF M.succ g).filter fun x => ¬ M.real (M.tail x)).card := by
    apply card_lt_card
    refine ⟨monotone_filter_right _ fun y _ h => h.1, fun h => ?_⟩
    have hm : x ∈ (orbitF M.succ g).filter fun x => ¬ M.real (M.tail x) :=
      mem_filter.mpr ⟨(mem_orbitF _).mpr hx, hr⟩
    exact hn (mem_filter.mp (h hm)).2.2
  have h2 := card_filter_add_card_filter_not (s := orbitF M.succ g)
    (fun x => M.real (M.tail x))
  omega

lemma sc_succ (a : M.D) : M.succ.SameCycle a (M.succ a) := ⟨1, by simp⟩

/-! ### Proposition 2.16 -/

/-- **Ackerman, Proposition 2.16.**  A negative `0`-pentagon `f` (dart `d₀`) that gives in
Step 1 through `d₀` and `d₁ = succ d₀` (to `0`-triangles), and through `d₃` to a `0`-triangle or
to a `1`-triangle whose wedge has exactly one `0`-quadrilateral, receives at least `2/3`
(scaled: `2`) in Step 6, from its vertex-neighbour at the common vertex of `d₀` and `d₁`. -/
theorem p216 (hl : M.Local 4) (hnp : M.NoParX) (hnp' : M.NoPar) (hF3 : M.Faces3)
    {d0 r0 r1 r3 : M.D} (hN : M.NegP d0)
    (hT0 : M.Tri0 r0) (hw0 : M.wend r0 = d0)
    (hT1 : M.Tri0 r1) (hw1 : M.wend r1 = M.succ d0)
    (hw3 : M.wend r3 = M.succ (M.succ (M.succ d0)))
    (hT3 : M.Tri0 r3 ∨ (M.Tri1 r3 ∧ M.Inner r3 ∧ M.wj r3 = 1)) :
    2 ≤ M.recv6 d0 := by
  have hP := hN.1
  have h5 : M.succ (M.succ (M.succ (M.succ (M.succ d0)))) = d0 := by
    have := M.succ_pow_fs d0; rw [hP.1] at this; simpa [pow_succ, Perm.mul_apply] using this
  obtain ⟨d1, hd1⟩ : ∃ x, M.succ d0 = x := ⟨_, rfl⟩
  obtain ⟨d2, hd2⟩ : ∃ x, M.succ d1 = x := ⟨_, rfl⟩
  obtain ⟨d3, hd3⟩ : ∃ x, M.succ d2 = x := ⟨_, rfl⟩
  obtain ⟨d4, hd4⟩ : ∃ x, M.succ d3 = x := ⟨_, rfl⟩
  have hd5 : M.succ d4 = d0 := by rw [← hd4, ← hd3, ← hd2, ← hd1]; exact h5
  rw [hd1] at hw1
  rw [hd1, hd2, hd3] at hw3
  -- the pentagon's corners are crossings
  have f0 : M.fr d0 = 0 := hP.2
  have f1 : M.fr d1 = 0 := by rw [← hd1, M.fr_succ]; exact f0
  have f2 : M.fr d2 = 0 := by rw [← hd2, M.fr_succ]; exact f1
  have f3 : M.fr d3 = 0 := by rw [← hd3, M.fr_succ]; exact f2
  have f4 : M.fr d4 = 0 := by rw [← hd4, M.fr_succ]; exact f3
  have c0 := fr0_0 f0
  have c1 := fr0_0 f1
  have c2 := fr0_0 f2
  have c3 := fr0_0 f3
  have c4 := fr0_0 f4
  have e0 : ¬ M.real (M.head d0) := by rw [head_eq_tail_succ, hd1]; exact c1
  have e1 : ¬ M.real (M.head d1) := by rw [head_eq_tail_succ, hd2]; exact c2
  have e2 : ¬ M.real (M.head d2) := by rw [head_eq_tail_succ, hd3]; exact c3
  have e3 : ¬ M.real (M.head d3) := by rw [head_eq_tail_succ, hd4]; exact c4
  have e4 : ¬ M.real (M.head d4) := by rw [head_eq_tail_succ, hd5]; exact c0
  -- the face across `d₃` has no real corner
  have hnq3 : ¬ M.Quad0 r3 := fun hq => by
    have h4 := hq.1
    rcases hT3 with h | ⟨h, -, -⟩ <;> (have h3 := h.1; omega)
  have hN3 : M.fr (M.rev d3) = 0 := by
    refine nb_fr0 hnq3 hw3 fun hj => ?_
    rcases hT3 with h | ⟨-, -, h⟩
    · exact h.2
    · omega
  have xB : ¬ M.real (M.head (M.St d2)) := head_St_of (by rw [hd3]; exact hN3)
  have xC : ¬ M.real (M.head (M.rot (M.rot d4))) := by rw [← hd4]; exact head_pred_of hl e3 hN3
  -- the wedges of `t₀`, `t₁` are empty
  have hr1 : M.rev d1 = r1 :=
    wedge_empty_Ed hl hT1 hw1 (by rw [hd2]; exact e2) (by rw [hd2]; exact xB)
  have hr0 : M.rev d0 = r0 := by
    have := wedge_empty_Gd hl hT0 (e := d4) (by rw [hd5]; exact hw0) e4 c4 xC
    rwa [hd5] at this
  have fT1 : M.fr (M.rev d1) = 0 := by rw [hr1]; exact hT1.2
  have fT0 : M.fr (M.rev d0) = 0 := by rw [hr0]; exact hT0.2
  have sT1 : M.fs (M.rev d1) = 3 := by rw [hr1]; exact hT1.1
  have sT0 : M.fs (M.rev d0) = 3 := by rw [hr0]; exact hT0.1
  have xF : ¬ M.real (M.head (M.rot (M.rot d2))) := by rw [← hd2]; exact head_pred_of hl e1 fT1
  have xW0 : ¬ M.real (M.head (M.St d4)) := head_St_of (by rw [hd5]; exact fT0)
  have xW1 : ¬ M.real (M.head (M.St d0)) := head_St_of (by rw [hd1]; exact fT1)
  -- `(A₂, B₂)` and `(A₄, B₄)` end right after the apexes: `A₂`, `B₄` are real
  have rA : M.real (M.head (M.St (M.rot (M.rot d2)))) := by
    have := real_end hl (c := M.rev (M.St d2)) xB
      (by rw [head_rev, St_apply, M.tail_rot, M.tail_rot]; exact e2)
      (by rw [St_rev_St hl e2, head_rev]; exact c2) (by rw [St_rev_St hl e2, St_rev']; exact xF)
    rwa [St_rev_St hl e2, St_rev'] at this
  have hSS : M.St (M.rev (M.rot (M.rot d4))) = d4 := by rw [St_rev']; exact rot4 hl c4
  have rB : M.real (M.head (M.St (M.St d4))) := by
    have := real_end hl (c := M.rev (M.rot (M.rot d4))) xC
      (by rw [head_rev, M.tail_rot, M.tail_rot]; exact c4) (by rw [hSS]; exact e4)
      (by rw [hSS]; exact xW0)
    rwa [hSS] at this
  -- the face `f₀`: darts `p₂ → p₁ → x₀ → s₁ → q`
  have hp1 : M.succ (M.rev (M.St d0)) = M.rot (M.rot d1) := by
    rw [succ_rev, ← rot_succ', hd1]
  have hSd0 : M.St d0 = M.succ (M.rev d1) := by rw [← rot_succ', hd1, succ_rev]
  have hq1 : M.succ (M.rev (M.rot (M.rot d2))) = M.rev d1 := by
    rw [← hd2]; exact succ_rev_rot2 hl e1
  have ht1 : M.succ (M.St d0) = M.rev (M.rot (M.rot d2)) := by
    apply M.succ.injective
    rw [hq1, hSd0]; exact M.succ3 sT1
  have hp2 : M.succ (M.rev (M.St (M.rot (M.rot d2)))) = M.rev (M.St d0) := by
    have := succ_rev_rot2 hl xW1
    rwa [ht1, ← St_apply] at this
  have hq0 : M.succ (M.rev (M.rot (M.rot d1))) = M.rev d0 := by
    rw [← hd1]; exact succ_rev_rot2 hl e0
  have ht0 : M.rev (M.rot (M.rot d1)) = M.succ (M.succ (M.rev d0)) := by
    apply M.succ.injective; rw [hq0]; exact (M.succ3 sT0).symm
  have hSd4 : M.St d4 = M.rot d0 := by rw [← rot_succ', hd5]
  have hs1 : M.succ (M.rot (M.rot d1)) = M.St (M.St d4) := by
    rw [M.succ_apply (M.rot (M.rot d1)), ht0, rot_succ', succ_rev, hSd4]
  have m_p1 : M.succ.SameCycle (M.rot (M.rot d1)) (M.rev (M.St d0)) := by
    have := sc_succ (M.rev (M.St d0)); rw [hp1] at this; exact this.symm
  have m_p2 : M.succ.SameCycle (M.rot (M.rot d1)) (M.rev (M.St (M.rot (M.rot d2)))) := by
    have := sc_succ (M.rev (M.St (M.rot (M.rot d2)))); rw [hp2] at this
    exact (this.trans m_p1.symm).symm
  have m_s1 : M.succ.SameCycle (M.rot (M.rot d1)) (M.St (M.St d4)) := by
    have := sc_succ (M.rot (M.rot d1)); rwa [hs1] at this
  have m_q : M.succ.SameCycle (M.rot (M.rot d1)) (M.succ (M.St (M.St d4))) :=
    m_s1.trans (sc_succ _)
  -- the owners of `p₂` and `q`
  have o3 : M.own d3 ≠ M.own d2 := by
    rw [← hd3, M.succ_apply]; have := hl.alt (M.rev d2) e2; rwa [M.own_rev] at this
  have o24 : M.own d2 ≠ M.own d4 := by
    intro h
    have hv2 : M.tail d3 = M.head d2 := by rw [← hd3, M.tail_succ]
    have hv3 : M.tail d4 = M.head d3 := by rw [← hd4, M.tail_succ]
    have m1 : M.head d2 ∈ M.dumOf (M.own d3) ∩ M.dumOf (M.own d2) :=
      mem_inter.mpr ⟨mem_dumOf' d3 e2 hv2 rfl, mem_dumOf' (M.rev d2) e2 rfl (M.own_rev d2)⟩
    have m2 : M.head d3 ∈ M.dumOf (M.own d3) ∩ M.dumOf (M.own d2) :=
      mem_inter.mpr ⟨mem_dumOf' (M.rev d3) e3 rfl (M.own_rev d3), mem_dumOf' d4 e3 hv3 h.symm⟩
    have hne : M.head d2 ≠ M.head d3 := by rw [← hv2]; exact hl.noloop d3
    have hsub : ({M.head d2, M.head d3} : Finset M.W) ⊆
        M.dumOf (M.own d3) ∩ M.dumOf (M.own d2) := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact m1
      · exact m2
    have h1 := hl.once _ _ o3
    have h2 := card_le_card hsub
    rw [card_pair hne] at h2; omega
  have op2 : M.own (M.rev (M.St (M.rot (M.rot d2)))) = M.own d2 := by
    rw [M.own_rev, own_St' hl xF, hl.straight d2 c2]
  have oq : M.own (M.rev (M.St (M.St d4))) = M.own d4 := by
    rw [M.own_rev, own_St' hl xW0, own_St' hl e4]
  -- `A₂ ≠ B₄`
  have hSd2 : M.St d2 = M.succ (M.rev d3) := by rw [← rot_succ', hd3, succ_rev]
  have hAB : M.head (M.St (M.rot (M.rot d2))) ≠ M.head (M.St (M.St d4)) := by
    intro hAB
    rcases hT3 with hT3 | ⟨hT3, hI3, hj3⟩
    · -- `t₃` is a `0`-triangle: the two edges cross at its apex and share an end
      have hr3 : M.rev d3 = r3 := by
        have := wedge_empty_Gd hl hT3 (e := d2) (by rw [hd3]; exact hw3) e2 c2 xF
        rwa [hd3] at this
      have sT3 : M.fs (M.rev d3) = 3 := by rw [hr3]; exact hT3.1
      have hq3 : M.succ (M.rev (M.rot (M.rot d4))) = M.rev d3 := by
        rw [← hd4]; exact succ_rev_rot2 hl e3
      have ht3 : M.rev (M.rot (M.rot d4)) = M.succ (M.succ (M.rev d3)) := by
        apply M.succ.injective; rw [hq3]; exact (M.succ3 sT3).symm
      have hw : M.head (M.St d2) = M.tail (M.rev (M.rot (M.rot d4))) := by
        rw [hSd2, head_eq_tail_succ, ← ht3]
      have m1 : M.head (M.St d2) ∈ M.dumOf (M.own d2) :=
        mem_dumOf' (M.rev (M.St d2)) xB rfl (by rw [M.own_rev, own_St' hl e2])
      have m2 : M.head (M.St d2) ∈ M.dumOf (M.own d4) :=
        mem_dumOf' (M.rev (M.rot (M.rot d4))) xB hw.symm (by rw [M.own_rev, hl.straight d4 c4])
      have hdis := hl.adj (M.own d2) (M.own d4) o24
        ⟨M.rev (M.St (M.rot (M.rot d2))), M.rev (M.St (M.St d4)), rA, hAB, op2, oq⟩
      exact Finset.disjoint_left.mp hdis m1 m2
    · -- `t₃` is a `1`-triangle: both edges join `A₂ = B₄` to its real corner
      have hy3 : ¬ M.real (M.head r3) := hI3.2
      have hG := Gd_St hl hnq3 hy3
      have hT := wend_T hw3
      rw [hj3] at hT
      simp only [pow_one] at hT
      have hSd2r : M.St d2 = M.rot d3 := by rw [← rot_succ', hd3]
      have g1 : M.St (M.rev (M.succ r3)) = M.rev (M.St d2) := by
        have := hG 1 (by omega)
        simp only [pow_one] at this
        rw [hT, succ_rev] at this
        rw [this, hSd2r]
      have hch : M.OChain (fun i => (M.St ^ i) (M.rev (M.succ r3))) 4 := by
        apply ochain_St
        intro i hi
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
        · simp only [pow_zero, Perm.one_apply]; rw [head_rev, M.tail_succ]; exact hy3
        · simp only [pow_one]; rw [g1, head_rev, St_apply, M.tail_rot, M.tail_rot]; exact e2
        · simp only [pow_succ, pow_zero, Perm.mul_apply, Perm.one_apply]
          rw [g1, St_rev_St hl e2, head_rev]; exact c2
        · simp only [pow_succ, pow_zero, Perm.mul_apply, Perm.one_apply]
          rw [g1, St_rev_St hl e2, St_rev']; exact xF
      have c4' : (M.St ^ 4) (M.rev (M.succ r3)) = M.St (M.rot (M.rot d2)) := by
        simp only [pow_succ, pow_zero, Perm.mul_apply, Perm.one_apply]
        rw [g1, St_rev_St hl e2, St_rev']
      obtain ⟨t, ht⟩ := hch.exists_up hl (Or.inl (by norm_num))
      have hlt : t (M.tail (M.rev (M.succ r3))) < t (M.head (M.St (M.rot (M.rot d2)))) := by
        have := (ht 4 le_rfl).2.1
        simp only [pow_zero, Perm.one_apply] at this
        rwa [c4'] at this
      have oy : M.own (M.rev (M.succ r3)) = M.own d2 := by
        have := hch.own hl 1 (by norm_num)
        simp only [pow_one, pow_zero, Perm.one_apply] at this
        rw [← this, g1, M.own_rev, own_St' hl e2]
      have oy' : M.own (M.succ (M.succ r3)) = M.own d4 := by
        have hW := M.wedge_chain hT3.1 hI3
        rw [hj3] at hW
        have := hW.own hl 2 (by norm_num)
        have hE : M.Ed r3 2 = d4 := by
          show M.rot ((M.T ^ 1) r3) = d4
          rw [pow_one, hT, ← hd4, M.succ_apply]
        rw [hE] at this
        exact this.symm
      refine hnp' (M.rev (M.St (M.rot (M.rot d2)))) (M.rev (M.succ r3))
        (M.rev (M.St (M.St d4))) (M.succ (M.succ r3)) rA ?_ ?_ hAB.symm (M.tail_succ _)
        (oy.trans op2.symm) (oy'.trans oq.symm) (by rw [op2, oq]; exact o24)
      · show M.real (M.head (M.succ r3))
        rw [head_eq_tail_succ]; exact tri1_A hT3 hI3
      · intro h
        have h' : M.head (M.St (M.rot (M.rot d2))) = M.tail (M.rev (M.succ r3)) := h
        rw [h'] at hlt; exact lt_irrefl _ hlt
  -- not both vertex-neighbours of `f₀` at `w₀`, `w₁` are `0`-faces: else `(A₀, B₀)` has five
  -- crossings
  have hK : ¬ (M.fr (M.rot (M.rot (M.rev (M.St d0)))) = 0 ∧
      M.fr (M.rot (M.rot (M.St (M.St d4)))) = 0) := by
    rintro ⟨h1, h2⟩
    have z1 : ¬ M.real (M.head (M.St (M.St d0))) := by
      rw [head_eq_tail_succ]; exact fr0_1 h1
    have hs : M.rot (M.rot (M.St (M.St d4))) = M.rev (M.St d4) := by
      rw [St_apply (M.St d4)]; exact rot4 hl xW0
    have h2' : M.fr (M.rot (M.rot d0)) = 0 := by
      rw [hs] at h2
      have e : M.succ (M.rev (M.St d4)) = M.rot (M.rot d0) := by rw [succ_rev, hSd4]
      rw [← e, M.fr_succ]; exact h2
    have z0 : ¬ M.real (M.head (M.rot (M.rot d0))) := by
      rw [head_eq_tail_succ]; exact fr0_1 h2'
    have hS0 : M.St (M.rev (M.rot (M.rot d0))) = d0 := by rw [St_rev']; exact rot4 hl c0
    have := real_end hl (c := M.rev (M.rot (M.rot d0))) z0
      (by rw [head_rev, M.tail_rot, M.tail_rot]; exact c0) (by rw [hS0]; exact e0)
      (by rw [hS0]; exact xW1)
    rw [hS0] at this
    exact z1 this
  have ts1 : ¬ M.real (M.tail (M.St (M.St d4))) := by
    rw [St_apply (M.St d4), M.tail_rot, M.tail_rot]; exact xW0
  have hex : ∃ x, M.succ.SameCycle (M.rot (M.rot d1)) x ∧ ¬ M.real (M.tail x) ∧
      ¬ M.NegP (M.rot (M.rot x)) := by
    by_contra hc
    push Not at hc
    exact hK ⟨(hc _ m_p1 xW1).1.2, (hc _ m_s1 ts1).1.2⟩
  -- `f₀` has two real corners `A₂ ≠ B₄`
  have hfr : 2 ≤ M.fr (M.rot (M.rot d1)) := by
    unfold fr
    have hsub : ({M.rev (M.St (M.rot (M.rot d2))), M.succ (M.St (M.St d4))} : Finset M.D) ⊆
        (orbitF M.succ (M.rot (M.rot d1))).filter fun x => M.real (M.tail x) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_filter.mpr ⟨(mem_orbitF _).mpr m_p2, rA⟩
      · exact mem_filter.mpr ⟨(mem_orbitF _).mpr m_q, by rw [M.tail_succ]; exact rB⟩
    have hne : M.rev (M.St (M.rot (M.rot d2))) ≠ M.succ (M.St (M.St d4)) := by
      intro h; apply hAB
      have := congrArg M.tail h
      rw [M.tail_succ] at this; exact this
    have := card_le_card hsub
    rwa [card_pair hne] at this
  -- the share
  obtain ⟨x, hx, hxr, hxn⟩ := hex
  have hcnt := pv_card_lt hx hxr hxn
  have hnP : ¬ M.Pent0 (M.rot (M.rot d1)) := fun h => by have := h.2; omega
  have h0 := ch5_nonneg hl hnp hF3 _ hnP
  have hrot : M.rot (M.rot (M.rot (M.rot d1))) = d1 := rot4 hl c1
  have h01 : M.succ.SameCycle d0 d1 := by rw [← hd1]; exact sc_succ d0
  have hN1 : M.NegP d1 := (negP_congr h01).mp hN
  have c1' : ¬ M.real (M.tail (M.rot (M.rot d1))) := by rw [M.tail_rot, M.tail_rot]; exact c1
  have hmem : M.frep d0 ∈ M.Pset (M.rot (M.rot d1)) := by
    have := mem_pset_of (g := M.rot (M.rot d1)) (Perm.SameCycle.refl _ _) c1'
      (by rw [hrot]; exact hN1)
    rwa [hrot, ← frep_eq h01] at this
  have hPpos : 0 < (M.Pset (M.rot (M.rot d1))).card := card_pos.mpr ⟨_, hmem⟩
  have hsh := share_ge hl hnp hF3 h0 hPpos
  have hrc := recv_one h0 hmem
  have hPv : ((M.Pset (M.rot (M.rot d1))).card : ℚ) ≤ (M.Pv (M.rot (M.rot d1))).card := by
    exact_mod_cast pset_card_le _
  have hPv0 : (0 : ℚ) < (M.Pv (M.rot (M.rot d1))).card :=
    lt_of_lt_of_le (by exact_mod_cast hPpos) hPv
  have key : 2 ≤ (2 * (M.fs (M.rot (M.rot d1)) : ℚ) + 3 * M.fr (M.rot (M.rot d1)) - 12) /
      (M.Pv (M.rot (M.rot d1))).card := by
    rw [le_div_iff₀ hPv0]
    have h1 : ((M.Pv (M.rot (M.rot d1))).card : ℚ) + M.fr (M.rot (M.rot d1)) + 1 ≤
        M.fs (M.rot (M.rot d1)) := by exact_mod_cast hcnt
    have h2 : (2 : ℚ) ≤ M.fr (M.rot (M.rot d1)) := by exact_mod_cast hfr
    linarith
  linarith

/-- Prop. 2.16, conclusion: the `0`-pentagon ends Step 6 with non-negative charge. -/
theorem p216_nonneg (hl : M.Local 4) (hnp : M.NoParX) (hnp' : M.NoPar) (hF3 : M.Faces3)
    {d0 r0 r1 r3 : M.D} (hN : M.NegP d0)
    (hT0 : M.Tri0 r0) (hw0 : M.wend r0 = d0)
    (hT1 : M.Tri0 r1) (hw1 : M.wend r1 = M.succ d0)
    (hw3 : M.wend r3 = M.succ (M.succ (M.succ d0)))
    (hT3 : M.Tri0 r3 ∨ (M.Tri1 r3 ∧ M.Inner r3 ∧ M.wj r3 = 1)) :
    0 ≤ M.ch5 d0 + M.recv6 d0 := by
  have h := p216 hl hnp hnp' hF3 hN hT0 hw0 hT1 hw1 hw3 hT3
  have hg := ch5_gen hl hnp hF3 d0
  rw [hN.1.1, hN.1.2] at hg
  norm_num at hg
  linarith

end OMA.AlbertsonFoundations.Maps.PMap

#print axioms OMA.AlbertsonFoundations.Maps.PMap.p216
#print axioms OMA.AlbertsonFoundations.Maps.PMap.p216_nonneg
