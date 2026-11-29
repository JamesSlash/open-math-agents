/-
The residual near-range polynomial `J` and the large-range polynomial `H` of
A. Sadhu, "A Proof of Albertson's Conjecture" (arXiv:2609.01682v3, Sections 4 and 5.3),
verified by the Bernstein checker. (Sadhu's verifier reports minimum normalised Bernstein
coefficients 433544/91125 and 749/216 respectively.)
-/
import AlbertsonCert.Boxes

namespace AlbertsonCert

/-- The residual near-range polynomial
`J(ρ, x) = 660 μ_G (ρ-2x)(ρ-3x) - 225 ρ(ρ-x)(ρ-2x)(ρ-3x) - 11880 T(x)`
(`225 = ⌊(203/9)·10⌋`; this is the ordinary test with sample size 12). -/
noncomputable def nearPoly (ρ x : ℝ) : ℝ :=
  660 * mu .G ρ 0 x * (ρ - 2 * x) * (ρ - 3 * x)
    - 225 * (ρ * (ρ - x) * (ρ - 2 * x) * (ρ - 3 * x)) - 11880 * target x

lemma nearPoly_eq (ρ x : ℝ) : nearPoly ρ x = ordinaryPoly 12 (bkFloor 203 9 12) (mu .G ρ 0 x) ρ x := by
  have : bkFloor 203 9 12 = 225 := by decide
  rw [this]; unfold nearPoly ordinaryPoly; push_cast; ring

/-- Kernel check for `J` on `[6/5, 5/4] × [0,1] × [1/45, 1/25]`. -/
theorem near_check :
    bernCheck ⟨24, 1, 20⟩ ⟨0, 1, 1⟩ ⟨5, 4, 225⟩ (ordinaryIP 12 (bkFloor 203 9 12) (mu2 .G)) = true := by
  decide +kernel

/-- **Near-range inequality**: `J(ρ, x) > 0` on `[6/5, 5/4] × [1/45, 1/25]`. -/
theorem nearPoly_pos (ρ x : ℝ) (h1 : 6 / 5 ≤ ρ) (h2 : ρ ≤ 5 / 4) (h3 : 1 / 45 ≤ x) (h4 : x ≤ 1 / 25) :
    0 < nearPoly ρ x := by
  have := bernCheck_sound _ _ _ _ near_check ρ 0 x
    ⟨by simp [Ival.lo]; norm_num; linarith, by simp [Ival.hi]; norm_num; linarith⟩
    ⟨by simp [Ival.lo], by simp [Ival.hi]⟩
    ⟨by simp [Ival.lo]; norm_num; linarith, by simp [Ival.hi]; norm_num; linarith⟩
  rw [eval_ordinaryIP, eval_mu2] at this
  rw [nearPoly_eq]
  simp only [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at this
  linarith

/-- Kernel check for `H` on `[0, 1/3] × [0, 1/19] × [0, 1]`. -/
theorem large_check : bernCheck ⟨0, 1, 3⟩ ⟨0, 1, 19⟩ ⟨0, 1, 1⟩ (largeIP 203 9) = true := by
  decide +kernel

/-- **Large-range inequality**: `H(y, x, θ) > 0` on `[0, 1/3] × [0, 1/19] × [0, 1]`. -/
theorem largePoly_pos (y x θ : ℝ) (h1 : 0 ≤ y) (h2 : y ≤ 1 / 3) (h3 : 0 ≤ x) (h4 : x ≤ 1 / 19)
    (h5 : 0 ≤ θ) (h6 : θ ≤ 1) : 0 < largePoly 203 9 y x θ := by
  have := bernCheck_sound _ _ _ _ large_check y x θ
    ⟨by simp [Ival.lo]; linarith, by simp [Ival.hi]; linarith⟩
    ⟨by simp [Ival.lo]; linarith, by simp [Ival.hi]; linarith⟩
    ⟨by simp [Ival.lo]; linarith, by simp [Ival.hi]; linarith⟩
  rw [eval_largeIP 203 9 (by norm_num)] at this
  push_cast at this
  linarith

end AlbertsonCert
