/-
Bernstein-coefficient positivity on a box, with a kernel-computable checker.

Soundness: if every (scaled) tensor Bernstein coefficient of an integer polynomial on a
rational box is positive, then the polynomial is positive at every real point of the box.

Used to verify the certificates of A. Sadhu, "A Proof of Albertson's Conjecture"
(arXiv:2609.01682v3; verification archive Zenodo record 23304827).
-/
import AlbertsonCert.Poly

namespace AlbertsonCert
open Finset

/-! ### Kernel-friendly finite sums and conjunctions -/

/-- `sumTo f n = f 0 + ⋯ + f (n-1)`, by structural recursion. -/
def sumTo (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => sumTo f n + f n

/-- `allTo f n = f 0 && ⋯ && f (n-1)`, by structural recursion. -/
def allTo (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => allTo f n && f n

lemma cast_sumTo (f : ℕ → ℤ) (n : ℕ) : ((sumTo f n : ℤ) : ℝ) = ∑ k ∈ range n, (f k : ℝ) := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp [sumTo, sum_range_succ, ih]

lemma allTo_spec (f : ℕ → Bool) (n : ℕ) (h : allTo f n = true) : ∀ k < n, f k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    simp only [allTo, Bool.and_eq_true] at h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
    · exact ih h.1 k hk
    · subst hk; exact h.2

/-! ### Intervals -/

/-- The closed interval `[a/D, (a+l)/D]` (valid when `0 < l` and `0 < D`). -/
structure Ival where
  a : ℤ
  l : ℤ
  D : ℤ
deriving DecidableEq, Repr

namespace Ival
/-- Lower endpoint (rational). -/
def lo (I : Ival) : ℚ := I.a / I.D
/-- Upper endpoint (rational). -/
def hi (I : Ival) : ℚ := (I.a + I.l) / I.D
/-- Validity of the encoding. -/
def ok (I : Ival) : Bool := decide (0 < I.l) && decide (0 < I.D)
/-- Real membership. -/
def Mem (I : Ival) (t : ℝ) : Prop := ((I.lo : ℚ) : ℝ) ≤ t ∧ t ≤ ((I.hi : ℚ) : ℝ)
/-- Lower half `[lo, mid]`. -/
def lower (I : Ival) : Ival := ⟨2 * I.a, I.l, 2 * I.D⟩
/-- Upper half `[mid, hi]`. -/
def upper (I : Ival) : Ival := ⟨2 * I.a + I.l, I.l, 2 * I.D⟩
end Ival

/-! ### Univariate Bernstein weights -/

/-- Binomial coefficient via `descFactorial / factorial` (fast in the kernel). -/
def chooseK (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

lemma chooseK_eq (n k : ℕ) : chooseK n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

/-- Scaled Bernstein coefficient, at index `i` and degree `d`, of `D^d x^p` on the interval
`I`, written in the variable `t` with `x = (a + l t)/D`. -/
def wt (I : Ival) (d p i : ℕ) : ℤ :=
  sumTo (fun j => if j ≤ i then
      (chooseK p j : ℤ) * I.a ^ (p - j) * I.l ^ j * I.D ^ (d - p) * (chooseK (d - j) (i - j) : ℤ)
    else 0) (p + 1)

/-- Table of all weights `wt I d p i` for `p, i ≤ d`. -/
def wtTable (I : Ival) (d : ℕ) : List (List ℤ) :=
  (List.range (d + 1)).map fun p => (List.range (d + 1)).map fun i => wt I d p i

/-- Table lookup. -/
def look (T : List (List ℤ)) (p i : ℕ) : ℤ := (T.getD p []).getD i 0

lemma look_wtTable (I : Ival) (d p i : ℕ) (hp : p ≤ d) (hi : i ≤ d) :
    look (wtTable I d) p i = wt I d p i := by
  unfold look wtTable
  simp [List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hp,
    Nat.lt_succ_of_le hi]

/-- Bernstein basis value. -/
noncomputable def bb (d i : ℕ) (t : ℝ) : ℝ := t ^ i * (1 - t) ^ (d - i)

/-- Monomials in the Bernstein basis: `t^j = ∑_{i ≥ j} C(d-j, i-j) t^i (1-t)^(d-i)`. -/
lemma pow_eq_bernstein (t : ℝ) (d j : ℕ) (hj : j ≤ d) :
    t ^ j = ∑ i ∈ range (d + 1),
      (if j ≤ i then ((d - j).choose (i - j) : ℝ) else 0) * (t ^ i * (1 - t) ^ (d - i)) := by
  have h1 : (t + (1 - t)) ^ (d - j) = 1 := by simp
  have h2 := add_pow t (1 - t) (d - j)
  rw [h1] at h2
  have h3 := h2.symm
  calc t ^ j = t ^ j * ∑ m ∈ range (d - j + 1), t ^ m * (1 - t) ^ (d - j - m) * ((d - j).choose m : ℝ) := by
        rw [h3]; ring
    _ = ∑ m ∈ range (d - j + 1), ((d - j).choose m : ℝ) * (t ^ (j + m) * (1 - t) ^ (d - (j + m))) := by
        rw [mul_sum]
        refine sum_congr rfl fun m hm => ?_
        have : d - j - m = d - (j + m) := by omega
        rw [this, pow_add]; ring
    _ = ∑ i ∈ Ico j (d + 1), ((d - j).choose (i - j) : ℝ) * (t ^ i * (1 - t) ^ (d - i)) := by
        rw [sum_Ico_eq_sum_range]
        have : d + 1 - j = d - j + 1 := by omega
        rw [this]
        refine sum_congr rfl fun m _ => ?_
        simp
    _ = ∑ i ∈ range (d + 1),
          (if j ≤ i then ((d - j).choose (i - j) : ℝ) else 0) * (t ^ i * (1 - t) ^ (d - i)) := by
        rw [← sum_range_add_sum_Ico _ (show j ≤ d + 1 by omega)]
        have hz : ∑ i ∈ range j,
            (if j ≤ i then ((d - j).choose (i - j) : ℝ) else 0) * (t ^ i * (1 - t) ^ (d - i)) = 0 := by
          refine sum_eq_zero fun i hi => ?_
          simp only [mem_range] at hi
          simp [show ¬ j ≤ i by omega]
        rw [hz, zero_add]
        refine sum_congr rfl fun i hi => ?_
        simp only [mem_Ico] at hi
        simp [hi.1]

/-- The univariate identity behind `wt`. -/
lemma wt_spec (I : Ival) (d p : ℕ) (hp : p ≤ d) (t : ℝ) :
    ((I.a : ℝ) + I.l * t) ^ p * (I.D : ℝ) ^ (d - p) =
      ∑ i ∈ range (d + 1), (wt I d p i : ℝ) * bb d i t := by
  have hb : ((I.a : ℝ) + I.l * t) ^ p =
      ∑ m ∈ range (p + 1), ((I.l : ℝ) * t) ^ m * (I.a : ℝ) ^ (p - m) * (p.choose m : ℝ) := by
    rw [add_comm]; exact add_pow _ _ _
  rw [hb, sum_mul]
  simp only [wt, cast_sumTo, chooseK_eq]
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  simp only [mem_range] at hj
  have hj' : j ≤ d := by omega
  calc ((I.l : ℝ) * t) ^ j * (I.a : ℝ) ^ (p - j) * (p.choose j : ℝ) * (I.D : ℝ) ^ (d - p)
      = ((p.choose j : ℝ) * (I.a : ℝ) ^ (p - j) * (I.l : ℝ) ^ j * (I.D : ℝ) ^ (d - p)) * t ^ j := by
        rw [mul_pow]; ring
    _ = ((p.choose j : ℝ) * (I.a : ℝ) ^ (p - j) * (I.l : ℝ) ^ j * (I.D : ℝ) ^ (d - p)) *
          ∑ i ∈ range (d + 1),
            (if j ≤ i then ((d - j).choose (i - j) : ℝ) else 0) * (t ^ i * (1 - t) ^ (d - i)) := by
        rw [← pow_eq_bernstein t d j hj']
    _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        split_ifs with h
        · simp only [bb]; push_cast; ring
        · simp

/-! ### Tensor Bernstein coefficients -/

/-- The scaled tensor Bernstein coefficient with index `(i0,i1,i2)`. -/
def beta (T0 T1 T2 : List (List ℤ)) (i0 i1 i2 : ℕ) : IPoly → ℤ
  | [] => 0
  | t :: P => t.2 * look T0 t.1.1 i0 * look T1 t.1.2.1 i1 * look T2 t.1.2.2 i2 +
      beta T0 T1 T2 i0 i1 i2 P

/-- Per-variable degree bound of a polynomial. -/
def degs (P : IPoly) : ℕ × ℕ × ℕ :=
  P.foldr (fun t acc => (max t.1.1 acc.1, max t.1.2.1 acc.2.1, max t.1.2.2 acc.2.2)) (0, 0, 0)

lemma degs_bound (P : IPoly) : ∀ t ∈ P, t.1.1 ≤ (degs P).1 ∧ t.1.2.1 ≤ (degs P).2.1 ∧
    t.1.2.2 ≤ (degs P).2.2 := by
  induction P with
  | nil => simp
  | cons s P ih =>
    intro t ht
    simp only [degs, List.foldr_cons] at *
    rcases List.mem_cons.mp ht with h | h
    · subst h; omega
    · have := ih t h; omega

/-- Check with given degrees and tables. -/
def checkWith (P : IPoly) (d0 d1 d2 : ℕ) (T0 T1 T2 : List (List ℤ)) : Bool :=
  allTo (fun i0 => allTo (fun i1 => allTo (fun i2 =>
    decide (0 < beta T0 T1 T2 i0 i1 i2 P)) (d2 + 1)) (d1 + 1)) (d0 + 1)

/-- The Bernstein positivity checker for `P` on the box `I0 × I1 × I2`. -/
def bernCheck (I0 I1 I2 : Ival) (P : IPoly) : Bool :=
  I0.ok && I1.ok && I2.ok &&
  checkWith P (degs P).1 (degs P).2.1 (degs P).2.2
    (wtTable I0 (degs P).1) (wtTable I1 (degs P).2.1) (wtTable I2 (degs P).2.2)

/-- Expansion of a polynomial in the tensor Bernstein basis. -/
lemma expand_beta (I0 I1 I2 : Ival) (d0 d1 d2 : ℕ) (P : IPoly)
    (hP : ∀ t ∈ P, t.1.1 ≤ d0 ∧ t.1.2.1 ≤ d1 ∧ t.1.2.2 ≤ d2)
    (hD0 : (I0.D : ℝ) ≠ 0) (hD1 : (I1.D : ℝ) ≠ 0) (hD2 : (I2.D : ℝ) ≠ 0) (s0 s1 s2 : ℝ) :
    (I0.D : ℝ) ^ d0 * (I1.D : ℝ) ^ d1 * (I2.D : ℝ) ^ d2 *
      P.eval ((I0.a + I0.l * s0) / I0.D) ((I1.a + I1.l * s1) / I1.D) ((I2.a + I2.l * s2) / I2.D) =
    ∑ i0 ∈ range (d0 + 1), ∑ i1 ∈ range (d1 + 1), ∑ i2 ∈ range (d2 + 1),
      (beta (wtTable I0 d0) (wtTable I1 d1) (wtTable I2 d2) i0 i1 i2 P : ℝ) *
        (bb d0 i0 s0 * bb d1 i1 s1 * bb d2 i2 s2) := by
  induction P with
  | nil => simp [beta]
  | cons t P ih =>
    have ht := hP t (List.mem_cons_self ..)
    have ih := ih fun t' h => hP t' (List.mem_cons_of_mem _ h)
    simp only [IPoly.eval_cons, beta, mul_add, ih]
    push_cast
    simp only [add_mul, sum_add_distrib]
    congr 1
    -- the new term
    obtain ⟨⟨p0, p1, p2⟩, c⟩ := t
    simp only at ht ⊢
    have key : ∀ (I : Ival) (d p : ℕ) (s : ℝ), p ≤ d → (I.D : ℝ) ≠ 0 →
        (I.D : ℝ) ^ d * ((I.a + I.l * s) / I.D) ^ p =
          ∑ i ∈ range (d + 1), (look (wtTable I d) p i : ℝ) * bb d i s := by
      intro I d p s hp hD
      have hl : ∑ i ∈ range (d + 1), (look (wtTable I d) p i : ℝ) * bb d i s =
          ∑ i ∈ range (d + 1), (wt I d p i : ℝ) * bb d i s :=
        sum_congr rfl fun i hi => by
          rw [look_wtTable I d p i hp (by simp only [mem_range] at hi; omega)]
      rw [hl, ← wt_spec I d p hp s, div_pow]
      have : (I.D : ℝ) ^ d = (I.D : ℝ) ^ (d - p) * (I.D : ℝ) ^ p := by
        rw [← pow_add]; congr 1; omega
      rw [this]; field_simp
    have e0 := key I0 d0 p0 s0 ht.1 hD0
    have e1 := key I1 d1 p1 s1 ht.2.1 hD1
    have e2 := key I2 d2 p2 s2 ht.2.2 hD2
    calc (I0.D : ℝ) ^ d0 * (I1.D : ℝ) ^ d1 * (I2.D : ℝ) ^ d2 *
          termVal ((p0, p1, p2), c) ((I0.a + I0.l * s0) / I0.D) ((I1.a + I1.l * s1) / I1.D)
            ((I2.a + I2.l * s2) / I2.D)
        = (c : ℝ) * (((I0.D : ℝ) ^ d0 * ((I0.a + I0.l * s0) / I0.D) ^ p0) *
            ((I1.D : ℝ) ^ d1 * ((I1.a + I1.l * s1) / I1.D) ^ p1) *
            ((I2.D : ℝ) ^ d2 * ((I2.a + I2.l * s2) / I2.D) ^ p2)) := by
          simp only [termVal]; ring
      _ = _ := by
          rw [e0, e1, e2, sum_mul_sum, sum_mul, mul_sum]
          refine sum_congr rfl fun i0 _ => ?_
          rw [sum_mul, mul_sum]
          refine sum_congr rfl fun i1 _ => ?_
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun i2 _ => ?_
          ring

lemma bb_nonneg (d i : ℕ) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ bb d i t :=
  mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)

/-- At any `t ∈ [0,1]` some corner Bernstein basis function is positive. -/
lemma exists_bb_pos (d : ℕ) (t : ℝ) (h0 : 0 ≤ t) (_h1 : t ≤ 1) :
    ∃ i ∈ range (d + 1), 0 < bb d i t := by
  rcases eq_or_lt_of_le h0 with h | h
  · exact ⟨0, by simp, by simp [bb, ← h]⟩
  · exact ⟨d, by simp, by simp [bb]; positivity⟩

/-- **Soundness of the Bernstein checker.** -/
theorem bernCheck_sound (I0 I1 I2 : Ival) (P : IPoly) (h : bernCheck I0 I1 I2 P = true)
    (x y z : ℝ) (hx : I0.Mem x) (hy : I1.Mem y) (hz : I2.Mem z) : 0 < P.eval x y z := by
  simp only [bernCheck, Bool.and_eq_true, Ival.ok, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hl0, hD0⟩, hl1, hD1⟩, hl2, hD2⟩, hc⟩ := h
  set d0 := (degs P).1
  set d1 := (degs P).2.1
  set d2 := (degs P).2.2
  -- normalised coordinates
  have norm : ∀ (I : Ival) (u : ℝ), 0 < I.l → 0 < I.D → I.Mem u →
      ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ u = (I.a + I.l * s) / I.D := by
    intro I u hl hD hu
    have hl' : (0 : ℝ) < I.l := by exact_mod_cast hl
    have hD' : (0 : ℝ) < I.D := by exact_mod_cast hD
    obtain ⟨hu0, hu1⟩ := hu
    simp only [Ival.lo, Ival.hi] at hu0 hu1
    push_cast at hu0 hu1
    refine ⟨(u * I.D - I.a) / I.l, ?_, ?_, ?_⟩
    · rw [div_le_iff₀ hD'] at hu0
      apply div_nonneg _ hl'.le; linarith
    · rw [le_div_iff₀ hD'] at hu1
      rw [div_le_one hl']; linarith
    · field_simp; ring
  obtain ⟨s0, h00, h01, rfl⟩ := norm I0 x hl0 hD0 hx
  obtain ⟨s1, h10, h11, rfl⟩ := norm I1 y hl1 hD1 hy
  obtain ⟨s2, h20, h21, rfl⟩ := norm I2 z hl2 hD2 hz
  have hD0' : (0 : ℝ) < I0.D := by exact_mod_cast hD0
  have hD1' : (0 : ℝ) < I1.D := by exact_mod_cast hD1
  have hD2' : (0 : ℝ) < I2.D := by exact_mod_cast hD2
  have hE := expand_beta I0 I1 I2 d0 d1 d2 P (degs_bound P) hD0'.ne' hD1'.ne' hD2'.ne' s0 s1 s2
  have hpos : ∀ i0 < d0 + 1, ∀ i1 < d1 + 1, ∀ i2 < d2 + 1,
      0 < beta (wtTable I0 d0) (wtTable I1 d1) (wtTable I2 d2) i0 i1 i2 P := by
    intro i0 h0 i1 h1 i2 h2
    have := allTo_spec _ _ (allTo_spec _ _ (allTo_spec _ _ hc i0 h0) i1 h1) i2 h2
    simpa using this
  have hsum : 0 < ∑ i0 ∈ range (d0 + 1), ∑ i1 ∈ range (d1 + 1), ∑ i2 ∈ range (d2 + 1),
      (beta (wtTable I0 d0) (wtTable I1 d1) (wtTable I2 d2) i0 i1 i2 P : ℝ) *
        (bb d0 i0 s0 * bb d1 i1 s1 * bb d2 i2 s2) := by
    obtain ⟨j0, hj0, hp0⟩ := exists_bb_pos d0 s0 h00 h01
    obtain ⟨j1, hj1, hp1⟩ := exists_bb_pos d1 s1 h10 h11
    obtain ⟨j2, hj2, hp2⟩ := exists_bb_pos d2 s2 h20 h21
    have term_nn : ∀ i0 ∈ range (d0 + 1), ∀ i1 ∈ range (d1 + 1), ∀ i2 ∈ range (d2 + 1),
        0 ≤ (beta (wtTable I0 d0) (wtTable I1 d1) (wtTable I2 d2) i0 i1 i2 P : ℝ) *
          (bb d0 i0 s0 * bb d1 i1 s1 * bb d2 i2 s2) := by
      intro i0 h0 i1 h1 i2 h2
      simp only [mem_range] at h0 h1 h2
      have := hpos i0 h0 i1 h1 i2 h2
      apply mul_nonneg (by exact_mod_cast this.le)
      exact mul_nonneg (mul_nonneg (bb_nonneg _ _ _ h00 h01) (bb_nonneg _ _ _ h10 h11))
        (bb_nonneg _ _ _ h20 h21)
    apply sum_pos' (fun i0 h0 => sum_nonneg fun i1 h1 => sum_nonneg fun i2 h2 =>
      term_nn i0 h0 i1 h1 i2 h2)
    refine ⟨j0, hj0, sum_pos' (fun i1 h1 => sum_nonneg fun i2 h2 => term_nn j0 hj0 i1 h1 i2 h2)
      ⟨j1, hj1, sum_pos' (fun i2 h2 => term_nn j0 hj0 j1 hj1 i2 h2) ⟨j2, hj2, ?_⟩⟩⟩
    simp only [mem_range] at hj0 hj1 hj2
    have := hpos j0 hj0 j1 hj1 j2 hj2
    apply mul_pos (by exact_mod_cast this)
    positivity
  rw [← hE] at hsum
  have hDp : 0 < (I0.D : ℝ) ^ d0 * (I1.D : ℝ) ^ d1 * (I2.D : ℝ) ^ d2 := by positivity
  exact pos_of_mul_pos_right hsum hDp.le

end AlbertsonCert
