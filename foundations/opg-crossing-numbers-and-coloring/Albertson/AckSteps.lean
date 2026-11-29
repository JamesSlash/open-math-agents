import Albertson.AckFlow

/-!
# Ackerman's Steps 1 and 3 (Step 2 is built into `chg4`)

Step 1: every `0`-triangle receives `1/3` through each edge from its wedge-neighbour.
Step 3: a `1`-triangle whose two neighbours (faces across the edges at its real vertex) are
`1`-triangles receives `1/3` from its wedge-neighbour through its crossing–crossing edge.
Observation 2.4: a dart gives at most `1/3` in Steps 1 and 3 together, and only if both of its
ends are crossings.  Credit: Ackerman, Comput. Geom. 85 (2019), arXiv:1509.01932.
-/

set_option linter.unusedSectionVars false

open Finset Classical Equiv
noncomputable section

universe u

namespace OMA.AlbertsonFoundations.Maps.PMap

open Discharge2

variable (M : PMap.{u})

def Tri0 (d : M.D) : Prop := M.fs d = 3 ∧ M.fr d = 0
def Tri1 (d : M.D) : Prop := M.fs d = 3 ∧ M.fr d = 1

/-- Receivers of Steps 1 and 3 (the receiving dart of the triangle). -/
def Recv13 (r : M.D) : Prop :=
  M.Tri0 r ∨ (M.Tri1 r ∧ M.Inner r ∧ M.Tri1 (M.rev (M.succ r)) ∧ M.Tri1 (M.rev (M.succ (M.succ r))))

/-- Steps 1 and 3 as a flow. -/
def fl13 (r g : M.D) : ℚ := if M.Recv13 r ∧ g = M.wend r then 1 / 3 else 0

lemma fr0_dummy {c : M.D} (h : M.fr c = 0) (n : ℕ) : ¬ M.real (M.tail ((M.succ ^ n) c)) := by
  intro hr
  have : ((M.succ ^ n) c) ∈ (orbitF M.succ c).filter fun x => M.real (M.tail x) :=
    mem_filter.mpr ⟨pow_mem_orbitF _ c n, hr⟩
  unfold fr at h; rw [card_eq_zero] at h; rw [h] at this; simp at this

lemma recv_inner {r : M.D} (h : M.Recv13 r) : M.Inner r := by
  rcases h with ⟨-, h0⟩ | ⟨-, hi, -⟩
  · refine ⟨by simpa using M.fr0_dummy h0 0, ?_⟩
    rw [head_eq_tail_succ]; simpa using M.fr0_dummy h0 1
  · exact hi

lemma recv_nq {r : M.D} (h : M.Recv13 r) : ¬ M.Quad0 r := by
  intro hq
  rcases h with ⟨h3, -⟩ | ⟨⟨h3, -⟩, -⟩ <;> rw [hq.1] at h3 <;> exact absurd h3 (by norm_num)

/-- The wedge-neighbour dart of an inner dart is inner. -/
lemma wend_inner {r : M.D} (hnq : ¬ M.Quad0 r) (hi : M.Inner r) : M.Inner (M.wend r) := by
  unfold wend
  set i := M.wj r
  cases hj : i with
  | zero =>
    simp only [pow_zero, Perm.one_apply]
    exact ⟨hi.2, by rw [head_rev]; exact hi.1⟩
  | succ j =>
    have hq := M.wj_min r hnq (show j < M.wj r by omega)
    rw [T_succ_pow]
    refine ⟨?_, ?_⟩
    · show ¬ M.real (M.head _)
      rw [head_eq_tail_succ]; simpa [pow_succ, Perm.mul_apply] using M.q0_dummy hq 3
    · rw [head_rev]; simpa [pow_succ, Perm.mul_apply] using M.q0_dummy hq 2

/-- **Observation 2.4**: in Steps 1 and 3 a dart gives at most `1/3`, and nothing unless both
of its ends are crossings. -/
theorem out13_le (g : M.D) : ∑ r, M.fl13 r g ≤ 1 / 3 ∧ (¬ M.Inner g → ∑ r, M.fl13 r g = 0) := by
  have hs : ∑ r, M.fl13 r g = (1 / 3) * ((univ.filter fun r => M.Recv13 r ∧ g = M.wend r).card) := by
    unfold fl13; rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]; ring
  have hc : (univ.filter fun r => M.Recv13 r ∧ g = M.wend r).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    simp only [mem_filter, mem_univ, true_and] at ha hb
    exact M.wend_inj (M.recv_nq ha.1) (M.recv_nq hb.1) (ha.2.symm.trans hb.2)
  have hc' : ((univ.filter fun r => M.Recv13 r ∧ g = M.wend r).card : ℚ) ≤ 1 := by
    exact_mod_cast hc
  refine ⟨by rw [hs]; linarith, fun hg => ?_⟩
  rw [hs]
  have : (univ.filter fun r => M.Recv13 r ∧ g = M.wend r) = ∅ := by
    rw [filter_eq_empty_iff]
    rintro r - ⟨hr, rfl⟩
    exact hg (M.wend_inner (M.recv_nq hr) (M.recv_inner hr))
  rw [this]; simp

/-! ### Observation 2.8 (charges after Step 3, scaled by `3`) -/

/-- Givers in Steps 1, 3 are not triangles (Obs. 2.3) and not `0`-quadrilaterals. -/
lemma out13_zero {k : ℕ} (hl : M.Local k) (hnp : M.NoParX) (hF3 : M.Faces3) (g : M.D)
    (hg : M.fs g = 3 ∨ M.Quad0 g) : ∑ r, M.fl13 r g = 0 := by
  apply Finset.sum_eq_zero
  intro r _
  unfold fl13
  rw [if_neg]
  rintro ⟨hr, rfl⟩
  rcases hg with h3 | hq
  · have hi := M.recv_inner hr
    have h3r : M.fs r = 3 := by rcases hr with ⟨h, -⟩ | ⟨⟨h, -⟩, -⟩ <;> exact h
    rcases M.wend_size hl hnp hF3 h3r hi.1 hi.2 with h | h <;> omega
  · exact M.wend_spec r (M.recv_nq hr) hq

lemma in13_eq (x : M.D) : ∑ g, M.fl13 x g = if M.Recv13 x then 1 / 3 else 0 := by
  unfold fl13
  by_cases h : M.Recv13 x
  · simp only [h, true_and, if_true]; rw [Finset.sum_ite_eq']; simp
  · simp [h]

lemma face_chg4 (d : M.D) : ∑ x ∈ orbitF M.succ d, M.chg4 x / (M.fs x : ℚ) = M.chg4 d := by
  have : ∀ x ∈ orbitF M.succ d, M.chg4 x / (M.fs x : ℚ) = M.chg4 d / (M.fs d : ℚ) := by
    intro x hx; unfold chg4; rw [M.fs_of_mem hx, M.fr_of_mem hx]
  rw [Finset.sum_congr rfl this, sum_const, nsmul_eq_mul]
  have := M.fs_pos d
  unfold fs at this ⊢; field_simp

/-- In a face with `0 < fr < fs`, at least `fr + 1` darts touch a real vertex. -/
lemma nInner_ge (d : M.D) (h0 : 0 < M.fr d) (h1 : M.fr d < M.fs d) :
    M.fr d + 1 ≤ ((orbitF M.succ d).filter fun x => ¬ M.Inner x).card := by
  set O := orbitF M.succ d
  set R := O.filter fun x => M.real (M.tail x)
  set N := O.filter fun x => ¬ M.Inner x
  have hRN : R ⊆ N := by
    intro x hx; rw [mem_filter] at hx ⊢
    exact ⟨hx.1, fun h => h.1 hx.2⟩
  have hR : R.card = M.fr d := rfl
  by_contra hlt
  push Not at hlt
  have hEq : R = N := Finset.eq_of_subset_of_card_le hRN (by omega)
  -- `R` is closed under `succ⁻¹`
  have hcl : ∀ x ∈ R, M.succ⁻¹ x ∈ R := by
    intro x hx
    have hxO : x ∈ O := (mem_filter.mp hx).1
    have hyO : M.succ⁻¹ x ∈ O := by
      rw [mem_orbitF] at hxO ⊢
      exact hxO.trans ⟨-1, by simp⟩
    rw [hEq]
    simp only [N, mem_filter, Inner, not_and_or, not_not]
    refine ⟨hyO, Or.inr ?_⟩
    rw [head_eq_tail_succ]
    simpa using (mem_filter.mp hx).2
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (show 0 < R.card by omega)
  have hall : O ⊆ R := by
    intro y hy
    have hrO : r ∈ O := (mem_filter.mp hr).1
    have hsc : (M.succ⁻¹).SameCycle r y := by
      rw [Perm.sameCycle_inv]
      exact ((mem_orbitF _).mp hrO).symm.trans ((mem_orbitF _).mp hy)
    obtain ⟨n, -, hn⟩ := hsc.exists_pow_eq'
    rw [← hn]
    clear hn
    induction n with
    | zero => simpa using hr
    | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hcl _ ih
  have : M.fs d ≤ M.fr d := card_le_card hall
  omega

lemma inner_add (d : M.D) : ((orbitF M.succ d).filter fun x => M.Inner x).card +
    ((orbitF M.succ d).filter fun x => ¬ M.Inner x).card = M.fs d :=
  card_filter_add_card_filter_not _

/-- General lower bound after Steps 1–3. -/
lemma fch13_ge (d : M.D) :
    M.chg4 d - ((orbitF M.succ d).filter fun x => M.Inner x).card +
      ((orbitF M.succ d).filter fun x => M.Recv13 x).card ≤ M.fch M.fl13 d := by
  unfold fch
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, face_chg4, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 : 3 * ∑ x ∈ orbitF M.succ d, ∑ r, M.fl13 r x ≤
      ((orbitF M.succ d).filter fun x => M.Inner x).card := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_le_sum; intro x _
    obtain ⟨a, b⟩ := M.out13_le x
    by_cases hx : M.Inner x
    · simp only [hx, if_true, Nat.cast_one]; linarith
    · rw [b hx]; simp [hx]
  have h2 : (((orbitF M.succ d).filter fun x => M.Recv13 x).card : ℚ) =
      3 * ∑ x ∈ orbitF M.succ d, ∑ g, M.fl13 x g := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [in13_eq]; split_ifs <;> simp
  linarith

/-- Same, when the face gives nothing (triangles, `0`-quadrilaterals). -/
lemma fch13_eq {k : ℕ} (hl : M.Local k) (hnp : M.NoParX) (hF3 : M.Faces3) (d : M.D)
    (hg : M.fs d = 3 ∨ M.Quad0 d) :
    M.fch M.fl13 d = M.chg4 d + ((orbitF M.succ d).filter fun x => M.Recv13 x).card := by
  unfold fch
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, face_chg4, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 : ∑ x ∈ orbitF M.succ d, ∑ r, M.fl13 r x = 0 := by
    apply Finset.sum_eq_zero; intro x hx
    apply M.out13_zero hl hnp hF3
    rcases hg with h | h
    · left; rw [M.fs_of_mem hx]; exact h
    · right; unfold Quad0 at h ⊢; rw [M.fs_of_mem hx, M.fr_of_mem hx]; exact h
  have h2 : (((orbitF M.succ d).filter fun x => M.Recv13 x).card : ℚ) =
      3 * ∑ x ∈ orbitF M.succ d, ∑ g, M.fl13 x g := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    rw [in13_eq]; split_ifs <;> simp
  rw [h1, h2]; ring

lemma recv_card_le_inner (d : M.D) : ((orbitF M.succ d).filter fun x => M.Recv13 x).card ≤
    ((orbitF M.succ d).filter fun x => M.Inner x).card :=
  card_le_card (fun x hx => by
    simp only [mem_filter] at hx ⊢; exact ⟨hx.1, M.recv_inner hx.2⟩)

/-- **Observation 2.8** (scaled by `3`). -/
theorem obs28 {k : ℕ} (hl : M.Local k) (hnp : M.NoParX) (hF3 : M.Faces3) (d : M.D) :
    (6 ≤ M.fs d → 2 * (M.fr d : ℚ) ≤ M.fch M.fl13 d) ∧
    (M.fs d = 5 → M.fr d = 0 → -2 ≤ M.fch M.fl13 d) ∧
    (M.fs d = 5 → 0 < M.fr d → M.fr d < 5 → 3 * (M.fr d : ℚ) - 1 ≤ M.fch M.fl13 d) ∧
    (M.Quad0 d → M.fch M.fl13 d = 0) ∧
    (M.fs d = 4 → 1 ≤ M.fr d → 3 * (M.fr d : ℚ) - 4 ≤ M.fch M.fl13 d) ∧
    (M.Tri0 d → M.fch M.fl13 d = 0) ∧
    (M.Tri1 d → M.fch M.fl13 d = -1 ∨ M.fch M.fl13 d = 0) ∧
    (M.fs d = 3 → M.fr d = 2 → M.fch M.fl13 d = 1) ∧
    (M.fs d = 3 → M.fr d = 3 → M.fch M.fl13 d = 3) := by
  have hge := M.fch13_ge d
  have hadd := M.inner_add d
  have hrl := M.recv_card_le_inner d
  have hfr : M.fr d ≤ M.fs d := card_filter_le _ _
  set I := ((orbitF M.succ d).filter fun x => M.Inner x).card
  set N := ((orbitF M.succ d).filter fun x => ¬ M.Inner x).card
  set Rc := ((orbitF M.succ d).filter fun x => M.Recv13 x).card
  have hN : ∀ (_ : 0 < M.fr d) (_ : M.fr d < M.fs d), M.fr d + 1 ≤ N :=
    fun a b => M.nInner_ge d a b
  -- all darts real-tailed ⇒ no inner dart
  have hfull : M.fr d = M.fs d → I = 0 := by
    intro he
    have hRO : (orbitF M.succ d).filter (fun x => M.real (M.tail x)) = orbitF M.succ d :=
      Finset.eq_of_subset_of_card_le (filter_subset _ _) (by
        have := he; unfold fs fr at this; omega)
    have hsub : ∀ x ∈ orbitF M.succ d, M.real (M.tail x) := by
      intro x hx; rw [← hRO] at hx; exact (mem_filter.mp hx).2
    rw [Finset.card_eq_zero, filter_eq_empty_iff]
    intro x hx hi; exact hi.1 (hsub x hx)
  unfold chg4 at hge
  refine ⟨fun h6 => ?_, fun h5 h0 => ?_, fun h5 h0 h5' => ?_, fun hq => ?_, fun h4 h1 => ?_,
    fun ht => ?_, fun ht => ?_, fun h3 h2 => ?_, fun h3 h3' => ?_⟩
  · have : (I : ℚ) ≤ M.fs d := by exact_mod_cast (show I ≤ M.fs d by omega)
    have : (6 : ℚ) ≤ M.fs d := by exact_mod_cast h6
    have : (0 : ℚ) ≤ Rc := Nat.cast_nonneg _
    linarith
  · have : (I : ℚ) ≤ 5 := by exact_mod_cast (show I ≤ 5 by omega)
    rw [h5, h0] at hge; push_cast at hge
    have : (0 : ℚ) ≤ Rc := Nat.cast_nonneg _
    linarith
  · by_cases hf : M.fr d = 5
    · exact absurd hf (by omega)
    · have := hN h0 (by omega)
      have hI : (I : ℚ) ≤ 5 - M.fr d - 1 := by
        have : I ≤ 5 - M.fr d - 1 := by omega
        have h' : ((5 - M.fr d - 1 : ℕ) : ℚ) = 5 - M.fr d - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        rw [← h']; exact_mod_cast this
      rw [h5] at hge; push_cast at hge
      have : (0 : ℚ) ≤ Rc := Nat.cast_nonneg _
      linarith
  · rw [M.fch13_eq hl hnp hF3 d (Or.inr hq)]
    have hR0 : Rc = 0 := by
      have : ∀ x ∈ orbitF M.succ d, ¬ M.Recv13 x := by
        intro x _ hx
        rcases hx with ⟨h3, -⟩ | ⟨⟨h3, -⟩, -⟩ <;>
        · rw [M.fs_of_mem (by assumption)] at h3; rw [hq.1] at h3; exact absurd h3 (by norm_num)
      rw [Finset.card_eq_zero, filter_eq_empty_iff]; exact this
    show M.chg4 d + (Rc : ℚ) = 0
    rw [hR0]; unfold chg4; rw [hq.1, hq.2]; norm_num
  · by_cases hf : M.fr d = 4
    · have := hfull (by omega)
      rw [h4, hf, this] at hge; rw [hf]; push_cast at hge ⊢
      have : (0 : ℚ) ≤ Rc := Nat.cast_nonneg _
      linarith
    · have := hN (by omega) (by omega)
      have hI : (I : ℚ) ≤ 4 - M.fr d - 1 := by
        have : I ≤ 4 - M.fr d - 1 := by omega
        have h' : ((4 - M.fr d - 1 : ℕ) : ℚ) = 4 - M.fr d - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        rw [← h']; exact_mod_cast this
      rw [h4] at hge; push_cast at hge
      have : (0 : ℚ) ≤ Rc := Nat.cast_nonneg _
      linarith
  · rw [M.fch13_eq hl hnp hF3 d (Or.inl ht.1)]
    have hR : Rc = 3 := by
      have : (orbitF M.succ d).filter (fun x => M.Recv13 x) = orbitF M.succ d := by
        apply filter_true_of_mem; intro x hx; left
        exact ⟨by rw [M.fs_of_mem hx]; exact ht.1, by rw [M.fr_of_mem hx]; exact ht.2⟩
      show ((orbitF M.succ d).filter fun x => M.Recv13 x).card = 3
      rw [this]; exact ht.1
    show M.chg4 d + (Rc : ℚ) = 0
    rw [hR]; unfold chg4; rw [ht.1, ht.2]; norm_num
  · rw [M.fch13_eq hl hnp hF3 d (Or.inl ht.1)]
    have := hN (by rw [ht.2]; norm_num) (by rw [ht.1, ht.2]; norm_num)
    have hR : Rc ≤ 1 := by have := ht.1; have := ht.2; omega
    show M.chg4 d + (Rc : ℚ) = -1 ∨ M.chg4 d + (Rc : ℚ) = 0
    unfold chg4; rw [ht.1, ht.2]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hR with h | h <;> rw [h] <;> norm_num
  · rw [M.fch13_eq hl hnp hF3 d (Or.inl h3)]
    have := hN (by rw [h2]; norm_num) (by rw [h3, h2]; norm_num)
    have hR : Rc = 0 := by omega
    show M.chg4 d + (Rc : ℚ) = 1
    rw [hR]; unfold chg4; rw [h3, h2]; norm_num
  · rw [M.fch13_eq hl hnp hF3 d (Or.inl h3)]
    have := hfull (by omega)
    have hR : Rc = 0 := by omega
    show M.chg4 d + (Rc : ℚ) = 3
    rw [hR]; unfold chg4; rw [h3, h3']; norm_num

end OMA.AlbertsonFoundations.Maps.PMap

#print axioms OMA.AlbertsonFoundations.Maps.PMap.out13_le
#print axioms OMA.AlbertsonFoundations.Maps.PMap.obs28
