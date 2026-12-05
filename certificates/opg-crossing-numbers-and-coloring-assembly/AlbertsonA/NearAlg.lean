/-
# Near range: the arithmetic of Sadhu's Prop. 4.4

* `near_poly`, `near_arith`: the comparison `W(r,c) ≥ Λ(r,c)` for `c ≥ 6`, `r > 4c`, outside the
  residual rectangle `r ≤ 5c, r ≤ 45`. We use `⌊b/2⌋⌊(b−1)/2⌋ ≥ b(b−2)/4`, `b ≥ r − 5(c+1)/2` and
  `⌊c(c+1)/4⌋ ≤ c(c+1)/4`; the comparison then reduces to one polynomial inequality
  `(c−1)(2r−5c−5)(2r−5c−9) ≥ 5(c+1)(2r+5c−4)`. For `c ≥ 14` it has all coefficients positive in
  `u = c − 14`, `v = r − 4c` (a strengthening of Sadhu's `F_c` identity); for `6 ≤ c ≤ 13` it is a
  quadratic in `r`, checked from its threshold. This replaces the paper's table of thresholds `R_c`
  and its increment argument; the pairs it leaves are inside the rectangle where the sampling
  certificate `J` applies (they include Sadhu's 19 residual pairs).
* `near_identity`, `near_real`: in the residual rectangle, `s⁴ J(n/s, 1/s)` is the 12-vertex
  sampling inequality, so `J > 0` contradicts `cr(H) ≤ s⁴ T(1/s)`.
-/
import AlbertsonCert.Ranges
import Mathlib.Data.Nat.Cast.Order.Field

namespace AlbertsonA

open AlbertsonCert

/-- The near-range comparison, relaxed to one polynomial inequality. -/
lemma near_poly (c r : ℕ) (hc : 6 ≤ c) (hr : 4 * c + 1 ≤ r) (hout : ¬ (r ≤ 5 * c ∧ r ≤ 45)) :
    5 * ((c : ℝ) + 1) * (2 * r + 5 * c - 4) ≤
      ((c : ℝ) - 1) * (2 * r - 5 * c - 5) * (2 * r - 5 * c - 9) := by
  by_cases h14 : 14 ≤ c
  · obtain ⟨u, rfl⟩ : ∃ u, c = u + 14 := ⟨c - 14, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v, r = 4 * (u + 14) + v := ⟨r - 4 * (u + 14), by omega⟩
    have key : (((u + 14 : ℕ) : ℝ) - 1) *
          (2 * ((4 * (u + 14) + v : ℕ) : ℝ) - 5 * ((u + 14 : ℕ) : ℝ) - 5) *
          (2 * ((4 * (u + 14) + v : ℕ) : ℝ) - 5 * ((u + 14 : ℕ) : ℝ) - 9) -
        5 * (((u + 14 : ℕ) : ℝ) + 1) *
          (2 * ((4 * (u + 14) + v : ℕ) : ℝ) + 5 * ((u + 14 : ℕ) : ℝ) - 4) =
        9 * (u : ℝ) ^ 3 + 12 * (u : ℝ) ^ 2 * v + 262 * (u : ℝ) ^ 2 + 4 * (u : ℝ) * (v : ℝ) ^ 2 +
          286 * (u : ℝ) * v + 2086 * u + 52 * (v : ℝ) ^ 2 + 1670 * v + 2523 := by
      push_cast; ring
    have : (0 : ℝ) ≤ 9 * (u : ℝ) ^ 3 + 12 * (u : ℝ) ^ 2 * v + 262 * (u : ℝ) ^ 2 +
        4 * (u : ℝ) * (v : ℝ) ^ 2 + 286 * (u : ℝ) * v + 2086 * u + 52 * (v : ℝ) ^ 2 +
          1670 * v + 2523 := by
      positivity
    linarith
  · have hr' : (4 * (c : ℝ) + 1) ≤ r := by exact_mod_cast hr
    rcases (show 46 ≤ r ∨ 5 * c + 1 ≤ r by omega) with h | h
    · have h' : (46 : ℝ) ≤ r := by exact_mod_cast h
      interval_cases c <;> push_cast at hr' ⊢ <;>
        nlinarith [mul_nonneg (sub_nonneg.2 h') (sub_nonneg.2 h'),
          mul_nonneg (sub_nonneg.2 hr') (sub_nonneg.2 hr')]
    · have h' : (5 * (c : ℝ) + 1) ≤ r := by exact_mod_cast h
      interval_cases c <;> push_cast at hr' h' ⊢ <;>
        nlinarith [mul_nonneg (sub_nonneg.2 h') (sub_nonneg.2 h'),
          mul_nonneg (sub_nonneg.2 hr') (sub_nonneg.2 hr')]

/-- `⌊b/2⌋ ⌊(b−1)/2⌋ ≥ b (b−2) / 4` for every natural `b`. -/
lemma floor_prod (b : ℕ) :
    (b : ℝ) * ((b : ℝ) - 2) / 4 ≤ ((b / 2 : ℕ) : ℝ) * (((b - 1) / 2 : ℕ) : ℝ) := by
  rcases Nat.even_or_odd' b with ⟨k, rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    · have h1 : 2 * k / 2 = k := by omega
      have h2 : (2 * k - 1) / 2 = k - 1 := by omega
      rw [h1, h2]; push_cast [Nat.cast_sub (show 1 ≤ k by omega)]; nlinarith
  · have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : (2 * k + 1 - 1) / 2 = k := by omega
    rw [h1, h2]; push_cast; nlinarith

/-- **Near range, `4 W(r,c) ≥ 4 Λ(r,c)`** outside the residual rectangle, in the exact forms of
the smoothing bound (left) and of Kleitman's `K_{c,b}` bound (right). -/
lemma near_arith (c s : ℕ) (hc : 6 ≤ c) (hs : 4 * c + 1 ≤ s) (hout : ¬ (s ≤ 5 * c ∧ s ≤ 45)) :
    (((2 * s + 5 * c - 4) * (c * (c + 1) / 4) : ℕ) : ℝ) ≤
      4 * ((c : ℝ) * ((c : ℝ) - 1) / 5 * (((s - (c + 1) - 3 * (c + 1) / 2) / 2 : ℕ) : ℝ) *
        ((((s - (c + 1) - 3 * (c + 1) / 2) - 1) / 2 : ℕ) : ℝ)) := by
  generalize hb : s - (c + 1) - 3 * (c + 1) / 2 = b
  have hb2 : 2 * s ≤ 2 * b + 5 * (c + 1) := by omega
  have hbR : 2 * (s : ℝ) - 5 * ((c : ℝ) + 1) ≤ 2 * b := by
    have : ((2 * s : ℕ) : ℝ) ≤ ((2 * b + 5 * (c + 1) : ℕ) : ℝ) := by exact_mod_cast hb2
    push_cast at this; linarith
  have hcR : (6 : ℝ) ≤ c := by exact_mod_cast hc
  have hsR : 4 * (c : ℝ) + 1 ≤ s := by exact_mod_cast hs
  have hT : ((c * (c + 1) / 4 : ℕ) : ℝ) ≤ (c : ℝ) * ((c : ℝ) + 1) / 4 := by
    have := Nat.cast_div_le (α := ℝ) (m := c * (c + 1)) (n := 4); push_cast at this; exact this
  have hL : (((2 * s + 5 * c - 4) * (c * (c + 1) / 4) : ℕ) : ℝ) ≤
      (2 * (s : ℝ) + 5 * c - 4) * ((c : ℝ) * ((c : ℝ) + 1) / 4) := by
    rw [Nat.cast_mul, Nat.cast_sub (show 4 ≤ 2 * s + 5 * c by omega)]
    push_cast
    exact mul_le_mul_of_nonneg_left hT (by linarith)
  set β : ℝ := (s : ℝ) - 5 * ((c : ℝ) + 1) / 2 with hβ
  have hβ1 : 1 ≤ β := by rw [hβ]; linarith
  have hbβ : β ≤ b := by rw [hβ]; linarith
  have hprod : β * (β - 2) ≤ (b : ℝ) * ((b : ℝ) - 2) := by nlinarith
  have hfl := floor_prod b
  have hcc : 0 ≤ (c : ℝ) * ((c : ℝ) - 1) / 5 := by
    have : 0 ≤ (c : ℝ) - 1 := by linarith
    positivity
  have hpoly := near_poly c s hc hs hout
  have hR : (c : ℝ) * ((c : ℝ) - 1) / 5 * (β * (β - 2)) ≤
      4 * ((c : ℝ) * ((c : ℝ) - 1) / 5 * ((b / 2 : ℕ) : ℝ) * (((b - 1) / 2 : ℕ) : ℝ)) := by
    have h4 : β * (β - 2) ≤ 4 * (((b / 2 : ℕ) : ℝ) * (((b - 1) / 2 : ℕ) : ℝ)) := by linarith
    have := mul_le_mul_of_nonneg_left h4 hcc
    linarith
  have hmid : (2 * (s : ℝ) + 5 * c - 4) * ((c : ℝ) * ((c : ℝ) + 1) / 4) ≤
      (c : ℝ) * ((c : ℝ) - 1) / 5 * (β * (β - 2)) := by
    have e : (c : ℝ) * ((c : ℝ) - 1) / 5 * (β * (β - 2)) =
        (c : ℝ) / 20 * (((c : ℝ) - 1) * (2 * s - 5 * c - 5) * (2 * s - 5 * c - 9)) := by
      rw [hβ]; ring
    have e2 : (2 * (s : ℝ) + 5 * c - 4) * ((c : ℝ) * ((c : ℝ) + 1) / 4) =
        (c : ℝ) / 20 * (5 * ((c : ℝ) + 1) * (2 * s + 5 * c - 4)) := by ring
    rw [e, e2]
    exact mul_le_mul_of_nonneg_left hpoly (by positivity)
  linarith

/-- `s² μ_G(n/s, 1/s) = (−n² + 4ns − 2s² − n − 2)/2`: Gallai's edge bound, normalised. -/
lemma muG_scale (n s : ℝ) (hs : s ≠ 0) :
    s ^ 2 * mu .G (n / s) 0 (1 / s) = (-n ^ 2 + 4 * n * s - 2 * s ^ 2 - n - 2) / 2 := by
  simp only [mu]
  field_simp

/-- `s⁴ J(n/s, 1/s)` is the 12-vertex sampling inequality (constants `5·(12)₂ = 660`,
`⌊203·10/9⌋ = 225`, `(12)₄ = 11880`). -/
lemma near_identity (n s M : ℝ) (hs : s ≠ 0) (hM : M = s ^ 2 * mu .G (n / s) 0 (1 / s)) :
    s ^ 4 * nearPoly (n / s) (1 / s) =
      660 * M * ((n - 2) * (n - 3)) - 225 * (n * (n - 1) * (n - 2) * (n - 3)) -
        11880 * (s ^ 4 * target (1 / s)) := by
  subst hM
  simp only [nearPoly, mu, target]
  field_simp

/-- **Residual near range.** A 12-vertex sample bound (from BK 4(b), rounded), Gallai's edge
bound and `cr ≤ s⁴T(1/s)` force `J(n/s, 1/s) ≤ 0`. -/
lemma near_real (n s S m cr : ℝ) (hS : S = 12) (hn : 4 ≤ n) (hs : 0 < s)
    (hm : s ^ 2 * mu .G (n / s) 0 (1 / s) ≤ m)
    (hsamp : 5 * m * ((n - 2) * (n - 3)) / ((S - 2) * (S - 3)) -
      45 / 2 * (n * (n - 1) * (n - 2) * (n - 3)) / (S * (S - 1) * (S - 3)) ≤ cr)
    (hcr : cr ≤ s ^ 4 * target (1 / s)) (hJ : 0 < nearPoly (n / s) (1 / s)) : False := by
  subst hS
  have hid := near_identity n s _ hs.ne' rfl
  have h23 : 0 < (n - 2) * (n - 3) := by
    have : 0 < n - 3 := by linarith
    have : 0 < n - 2 := by linarith
    positivity
  have hs4 : 0 < s ^ 4 := by positivity
  norm_num at hsamp
  have hmm := mul_le_mul_of_nonneg_left hm (by linarith : (0 : ℝ) ≤ 660 * ((n - 2) * (n - 3)))
  have : s ^ 4 * nearPoly (n / s) (1 / s) ≤ 0 := by
    rw [hid]; nlinarith
  have := mul_pos hs4 hJ
  linarith

/-- Integrality: on 12 vertices, BK 4(b) `cr ≥ 5m − 2030/9` gives `cr ≥ 5m − 225`. -/
lemma bk12_int (m cr : ℕ) (h : (5 : ℝ) * m - 203 / 9 * (((12 : ℕ) : ℝ) - 2) ≤ cr) :
    (5 : ℝ) * m - 45 / 2 * (((12 : ℕ) : ℝ) - 2) ≤ cr := by
  have h' : 5 * m ≤ cr + 225 := by
    by_contra hc
    push_neg at hc
    have : ((cr + 226 : ℕ) : ℝ) ≤ ((5 * m : ℕ) : ℝ) := by exact_mod_cast hc
    push_cast at this h
    linarith
  have : ((5 * m : ℕ) : ℝ) ≤ ((cr + 225 : ℕ) : ℝ) := by exact_mod_cast h'
  push_cast at this ⊢
  linarith

end AlbertsonA

#print axioms AlbertsonA.near_arith
#print axioms AlbertsonA.near_real
