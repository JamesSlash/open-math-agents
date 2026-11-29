import Albertson.Count

/-!
# Ackerman, Proposition 2.7 (the side at the tail of the receiving edge)

If a face `f` gives charge in Step 3 to a `1`-triangle `t` through an edge `e` of `t` itself
(empty wedge), then `f` gives nothing in Steps 1 and 3 through the edge of `f` that follows `e`
at the tail of `t`'s receiving dart.  Proof: the owner of `e` already carries four crossings
`w, x, y, u` (from the two `1`-triangle neighbours of `t`); any wedge arriving through the next
edge either adds a fifth crossing, or closes a triangle whose apex creates adjacent crossing
edges / parallel edges, or makes a neighbour of a Step-3 triangle have two real corners.
-/

set_option linter.unusedSectionVars false

open Finset Classical Equiv
noncomputable section

universe u

namespace OMA.AlbertsonFoundations.Maps.PMap

open Discharge2

variable {M : PMap.{u}}

lemma fr1_other {d : M.D} (h : M.fr d = 1) (hr : M.real (M.tail d)) {n : ℕ} (h0 : 0 < n)
    (hn : n < M.fs d) : ¬ M.real (M.tail ((M.succ ^ n) d)) := by
  intro hr'
  have hne := pow_ne_self M.succ d h0 hn
  have : ({d, (M.succ ^ n) d} : Finset M.D) ⊆
      (orbitF M.succ d).filter fun x => M.real (M.tail x) := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_filter.mpr ⟨self_mem_orbitF _ _, hr⟩
    · rw [mem_singleton] at hz; subst hz; exact mem_filter.mpr ⟨pow_mem_orbitF _ _ _, hr'⟩
  have := card_le_card this
  rw [card_pair hne.symm] at this
  unfold fr at h; omega

lemma rot2_ne {k : ℕ} (hl : M.Local k) {c : M.D} (hc : ¬ M.real (M.tail c)) :
    M.rot (M.rot c) ≠ c := by
  intro h
  have hO : orbitF M.rot c = univ.filter fun x => M.tail x = M.tail c := by
    ext x
    simp only [mem_orbitF, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      obtain ⟨n, -, hn⟩ := h.exists_pow_eq'
      rw [← hn, rot_pow_tail']
    · intro h; exact hl.rot_cyc c x h.symm
  have h2 := card_orbitF_le M.rot c (p := 2) (by norm_num) (by simpa [pow_succ] using h)
  rw [hO, hl.deg4 c hc] at h2
  omega

lemma succ_pow3 (c : M.D) : (M.succ ^ 3) c = M.succ (M.succ (M.succ c)) := by
  simp [pow_succ, Perm.mul_apply]

lemma succ_pow2 (c : M.D) : (M.succ ^ 2) c = M.succ (M.succ c) := by
  simp [pow_succ, Perm.mul_apply]

lemma St_pow_succ (c : M.D) (n : ℕ) : (M.St ^ (n + 1)) c = (M.St ^ n) (M.St c) := by
  rw [pow_succ, Perm.mul_apply]

/-- **Proposition 2.7** (tail side). -/
theorem prop27_tail (hl : M.Local 4) (hnp : M.NoParX) {r : M.D}
    (hT : M.Tri1 r) (hI : M.Inner r) (hg1 : M.Tri1 (M.rev (M.succ r)))
    (hg2 : M.Tri1 (M.rev (M.succ (M.succ r))))
    {r' : M.D} (hr' : M.Recv13 r') : M.wend r' ≠ M.rot r := by
  intro hwe
  have hr3 := M.succ3 hT.1
  have hO3 := orbit3_eq M.succ r hT.1
  -- the real corner `A` of `t`
  have hA : M.real (M.tail (M.succ (M.succ r))) := by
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
  -- the neighbour `g₂` (through `x`)
  set c := M.rev (M.succ (M.succ r)) with hc
  have hc3 := M.succ3 hg2.1
  have htc : M.tail c = M.tail r := by
    show M.head (M.succ (M.succ r)) = _; rw [head_eq_tail_succ, hr3]
  have hsc : M.tail (M.succ c) = M.tail (M.succ (M.succ r)) := by
    rw [M.tail_succ]; show M.tail (M.rev c) = _; rw [hc, M.rev_rev]
  have hfr1 : M.fr (M.succ c) = 1 := by rw [fr_succ]; exact hg2.2
  have hfs1 : M.fs (M.succ c) = 3 := by rw [fs_succ]; exact hg2.1
  have hw : ¬ M.real (M.tail (M.succ (M.succ c))) := by
    have := fr1_other hfr1 (by rw [hsc]; exact hA) (n := 1) (by norm_num) (by omega)
    simpa using this
  have F1 : M.rot c = r := by rw [← hr3]; rfl
  set xw := M.rev (M.succ (M.succ c)) with hxw
  have F2 : M.rot xw = c := by rw [← hc3]; rfl
  have htxw : M.tail xw = M.tail r := by
    show M.head (M.succ (M.succ c)) = _; rw [head_eq_tail_succ, hc3, htc]
  have R4 := rot4 hl (show ¬ M.real (M.tail xw) by rw [htxw]; exact hI.1)
  have Rr : M.rot (M.rot r) = xw := by rw [← F1, ← F2]; exact R4
  -- the neighbour `g₁` (through `y`)
  set g1 := M.rev (M.succ r) with hg1d
  have htg1 : M.tail g1 = M.tail (M.succ (M.succ r)) := by
    show M.head (M.succ r) = _; rw [head_eq_tail_succ]
  set yu := M.succ g1 with hyu
  have hu : ¬ M.real (M.head yu) := by
    rw [head_eq_tail_succ]
    have := fr1_other hg1.2 (by rw [htg1]; exact hA) (n := 2) (by norm_num) (by rw [hg1.1]; norm_num)
    simpa [pow_succ, Perm.mul_apply] using this
  -- the owner chain `w → x → y → u`
  set c0 := M.succ (M.succ c) with hc0
  have S1 : M.St c0 = r := by
    rw [St_apply, ← hxw, ← F1, ← F2]
  have S2 : M.St r = yu := by
    rw [St_apply, hyu, succ_apply, hg1d, M.rev_rev]; rfl
  have hx0 : ¬ M.real (M.head c0) := by
    rw [hc0, head_eq_tail_succ, hc3, htc]; exact hI.1
  -- the potential separates `w` and `x`
  have hch : M.OChain (fun j => (M.St ^ j) c0) 3 := by
    apply ochain_St
    intro j hj
    interval_cases j
    · simpa using hx0
    · simpa [St_pow_succ, S1] using hI.2
    · simpa [St_pow_succ, S1, S2] using hu
  obtain ⟨t, ht⟩ := hch.exists_up hl (Or.inl (by norm_num))
  have hwx : M.tail c0 ≠ M.head c0 := by
    intro h; have := (ht 0 (by norm_num)).1; simp only [pow_zero, Perm.one_apply] at this
    rw [h] at this; exact lt_irrefl _ this
  set wA := M.rev (M.succ c) with hwA
  have RwA : M.rot wA = c0 := rfl
  have htwA : M.tail wA = M.tail c0 := by
    show M.head (M.succ c) = _; rw [head_eq_tail_succ]
  have R4w := rot4 hl (show ¬ M.real (M.tail wA) by rw [htwA]; exact hw)
  -- the giving dart
  set i := M.wj r' with hi
  set D := (M.T ^ i) r' with hD
  have hD' : D = M.rev (M.rot r) := by
    have : M.rev D = M.rot r := hwe
    rw [← this, M.rev_rev]
  have sD : M.succ D = xw := by rw [hD', succ_apply, M.rev_rev, Rr]
  set ws := M.rot (M.rot wA) with hws
  have s2D : M.succ (M.succ D) = ws := by
    rw [sD, succ_apply, hxw, M.rev_rev, ← RwA]
  have hnq' := M.recv_nq hr'
  -- owners
  set a := M.own (M.succ (M.succ r)) with ha
  set b := M.own (M.succ c) with hb
  have hoD : M.own D = a := by
    rw [hD', M.own_rev, ← F1, hl.straight _ (by rw [htc]; exact hI.1), hc, M.own_rev]
  have hows : M.own ws = b := by
    rw [hws, hl.straight _ (by rw [htwA]; exact hw), hwA, M.own_rev]
  have hab : a ≠ b := by
    intro h
    have := hl.real_inj _ _ hA (by rw [hsc]) h
    apply hwx
    have e1 : M.head (M.succ (M.succ r)) = M.head c0 := by
      rw [head_eq_tail_succ, hr3, hc0, head_eq_tail_succ, hc3, htc]
    have e2 : M.head (M.succ c) = M.tail c0 := by rw [head_eq_tail_succ]
    rw [← e1, ← e2, this]
  -- the final count: a chain `z → w → x → y → u` is impossible
  have count5 : ∀ (hz : ¬ M.real (M.head (M.rot ws))), False := by
    intro hz
    set c0' := M.rev (M.rot ws) with hc0'
    have S0 : M.St c0' = c0 := by
      rw [St_apply, hc0', M.rev_rev, hws, ← RwA]
      have : M.rot (M.rot (M.rot (M.rot (M.rot wA)))) = M.rot wA := by rw [R4w]
      exact this
    have hch' : M.OChain (fun j => (M.St ^ j) c0') 4 := by
      apply ochain_St
      intro j hj
      interval_cases j
      · simp only [pow_zero, Perm.one_apply, hc0', head_rev]
        rw [M.tail_rot, hws, M.tail_rot, M.tail_rot, htwA]; exact hw
      · simpa [St_pow_succ, S0] using hx0
      · simpa [St_pow_succ, S0, S1] using hI.2
      · simpa [St_pow_succ, S0, S1, S2] using hu
    have := hch'.count_le hl
    simp only [pow_zero, Perm.one_apply] at this
    rw [if_neg (by rw [hc0']; exact hz)] at this
    omega
  cases hi0 : i with
  | zero =>
    have hDr : D = r' := by rw [hD, hi0, pow_zero, Perm.one_apply]
    have h3r' : M.fs r' = 3 := by rcases hr' with ⟨h, -⟩ | ⟨⟨h, -⟩, -⟩ <;> exact h
    have hs3 := M.succ3 h3r'
    rw [← hDr, s2D] at hs3
    -- `succ ws = D`
    have hq : M.head ws = M.tail D := by rw [head_eq_tail_succ, hs3]
    have hAD : M.tail (M.succ (M.succ r)) ≠ M.tail D := by
      intro h
      have := hl.real_inj _ _ hA h (by rw [hoD])
      have h2 : c = M.rot r := by rw [hc, this, hD', M.rev_rev]
      exact rot2_ne hl (show ¬ M.real (M.tail c) by rw [htc]; exact hI.1) (by rw [F1]; exact h2.symm)
    by_cases hqr : M.real (M.tail D)
    · exact hnp (M.succ (M.succ r)) D (M.succ c) (M.rev ws) hA hqr hAD hsc hq
        hoD (by rw [M.own_rev, hows]) hab
        ⟨M.tail r, mem_dumOf' c hI.1 htc (by rw [hc, M.own_rev])⟩
        ⟨M.tail c0, mem_dumOf' wA hw htwA (by rw [hwA, M.own_rev])⟩
    · have hdis := hl.adj a b hab ⟨M.succ (M.succ r), M.succ c, hA, hsc.symm, rfl, rfl⟩
      exact Finset.disjoint_left.mp hdis (mem_dumOf' D hqr rfl hoD)
        (mem_dumOf' (M.rev ws) hqr hq (by rw [M.own_rev, hows]))
  | succ j =>
    have hq0 := M.wj_min r' hnq' (show j < M.wj r' by omega)
    set Q := M.rev ((M.T ^ j) r') with hQ
    have hDQ : D = M.succ (M.succ Q) := by rw [hD, hi0, T_succ_pow]
    have h4 := M.succ4 hq0.1
    have hQws : Q = ws := by rw [← s2D, hDQ, h4]
    have hTj : (M.T ^ j) r' = M.rev ws := by rw [← hQws, hQ, M.rev_rev]
    apply count5
    cases j with
    | zero =>
      have hr'e : r' = M.rev ws := by simpa using hTj
      intro hzr
      have hs1 : M.succ r' = M.rot ws := by rw [hr'e, succ_apply, M.rev_rev]
      rcases hr' with ⟨-, h0⟩ | ⟨-, -, hT1, -⟩
      · have := M.fr0_dummy h0 2
        rw [succ_pow2, ← head_eq_tail_succ, hs1] at this
        exact this hzr
      · rw [hs1] at hT1
        have hsr : M.succ (M.rev (M.rot ws)) = wA := by
          rw [succ_apply, M.rev_rev, hws]; exact R4w
        have := fr1_other hT1.2 (by show M.real (M.head (M.rot ws)); exact hzr) (n := 2)
          (by norm_num) (by rw [hT1.1]; norm_num)
        rw [succ_pow2, hsr, ← head_eq_tail_succ] at this
        apply this
        rw [hwA, head_rev, hsc]; exact hA
    | succ j' =>
      have hq1 := M.wj_min r' hnq' (show j' < M.wj r' by omega)
      have hT2 : (M.T ^ (j' + 1)) r' = M.succ (M.succ (M.rev ((M.T ^ j') r'))) := M.T_succ_pow _ _
      have h4' := M.succ4 hq1.1
      have := M.q0_dummy hq1 4
      intro hzr; apply this
      have e : (M.succ ^ 4) (M.rev ((M.T ^ j') r')) = M.succ (M.succ (M.rev ws)) := by
        rw [← hTj, hT2]; simp [pow_succ, Perm.mul_apply]
      rw [e, show M.succ (M.rev ws) = M.rot ws by rw [succ_apply, M.rev_rev],
        ← head_eq_tail_succ]; exact hzr

end OMA.AlbertsonFoundations.Maps.PMap

#print axioms OMA.AlbertsonFoundations.Maps.PMap.prop27_tail
