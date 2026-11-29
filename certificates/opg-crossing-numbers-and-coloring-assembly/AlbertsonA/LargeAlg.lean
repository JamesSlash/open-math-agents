/-
# Large range: the polynomial `H` is the normalised sampling inequality
-/
import AlbertsonCert.Formulas

namespace AlbertsonA

open AlbertsonCert

/-- `Z̄(r) − 1 = r⁴ T(1/r)`. -/
lemma target_scale (r : ℝ) (hr : r ≠ 0) :
    r ^ 4 * target (1 / r) = (r - 1) ^ 2 * (r - 3) ^ 2 / 64 - 1 := by
  unfold target; field_simp

/-- The large-range polynomial at the graph point `y = r/n`, `x = 1/r`, `θ = s − 12n/r` is the
sampling inequality times the positive factor `(r/n)(1−1/n)(1−2/n)(1−3/n)`. -/
lemma large_identity (n r s : ℝ) (hn : n ≠ 0) (hr : r ≠ 0) (hn1 : n - 1 ≠ 0) (hn2 : n - 2 ≠ 0)
    (hn3 : n - 3 ≠ 0) :
    largePoly 203 9 (r / n) (1 / r) (s - 12 * n / r) =
      (r / n) * ((n - 1) / n) * ((n - 2) / n) * ((n - 3) / n) *
        (5 * (r - 1) * s * (s - 1) / (2 * (n - 1)) - 203 / 9 * (s - 2) -
          s * (s - 1) * (s - 2) * (s - 3) * (r ^ 4 * target (1 / r)) /
            (n * (n - 1) * (n - 2) * (n - 3))) := by
  unfold largePoly target
  push_cast
  field_simp
  ring

/-- The real inequality behind the large range. -/
lemma large_real (n m r S T4 c : ℝ) (hn : 4 ≤ n) (hS : 4 ≤ S) (hm : (r - 1) * n ≤ 2 * m)
    (hE : 0 < 5 * (r - 1) * S * (S - 1) / (2 * (n - 1)) - 203 / 9 * (S - 2) -
      S * (S - 1) * (S - 2) * (S - 3) * T4 / (n * (n - 1) * (n - 2) * (n - 3)))
    (hc : 5 * m * ((n - 2) * (n - 3)) / ((S - 2) * (S - 3)) -
      203 / 9 * (n * (n - 1) * (n - 2) * (n - 3)) / (S * (S - 1) * (S - 3)) ≤ c) : T4 < c := by
  have hP : 0 < n * (n - 1) * (n - 2) * (n - 3) := by
    have : 0 < n - 3 := by linarith
    have : 0 < n - 2 := by linarith
    have : 0 < n - 1 := by linarith
    have : 0 < n := by linarith
    positivity
  have hQ : 0 < S * (S - 1) * (S - 2) * (S - 3) := by
    have : 0 < S - 3 := by linarith
    have : 0 < S - 2 := by linarith
    have : 0 < S - 1 := by linarith
    positivity
  have hS3 : 0 < S - 3 := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hn0 : 0 < n := by linarith
  have key : 5 * m * ((n - 2) * (n - 3)) / ((S - 2) * (S - 3)) -
      203 / 9 * (n * (n - 1) * (n - 2) * (n - 3)) / (S * (S - 1) * (S - 3)) =
      (n * (n - 1) * (n - 2) * (n - 3)) / (S * (S - 1) * (S - 2) * (S - 3)) *
        (5 * m * S * (S - 1) / (n * (n - 1)) - 203 / 9 * (S - 2)) := by
    have : S - 2 ≠ 0 := by linarith
    have : S - 1 ≠ 0 := by linarith
    have : S ≠ 0 := by linarith
    field_simp
  have hmono : 5 * (r - 1) * S * (S - 1) / (2 * (n - 1)) ≤ 5 * m * S * (S - 1) / (n * (n - 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hSS : 0 ≤ 5 * S * (S - 1) * (n - 1) := by
      have : 0 < S - 1 := by linarith
      positivity
    nlinarith [mul_le_mul_of_nonneg_left hm hSS]
  rw [key] at hc
  have hT : S * (S - 1) * (S - 2) * (S - 3) * T4 / (n * (n - 1) * (n - 2) * (n - 3)) <
      5 * m * S * (S - 1) / (n * (n - 1)) - 203 / 9 * (S - 2) := by linarith
  have := mul_lt_mul_of_pos_left hT (div_pos hP hQ)
  have e : (n * (n - 1) * (n - 2) * (n - 3)) / (S * (S - 1) * (S - 2) * (S - 3)) *
      (S * (S - 1) * (S - 2) * (S - 3) * T4 / (n * (n - 1) * (n - 2) * (n - 3))) = T4 := by
    have : n - 2 ≠ 0 := by linarith
    have : n - 3 ≠ 0 := by linarith
    have : S - 1 ≠ 0 := by linarith
    have : S - 2 ≠ 0 := by linarith
    field_simp
  linarith

end AlbertsonA

#print axioms AlbertsonA.large_identity
