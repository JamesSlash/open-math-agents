/-
# Plane geometry for the disc surgery: unit vectors, circular arcs, radial segments
-/
import Schoenflies.Graph.VertexSquares
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

open Set Schoenflies Real

noncomputable section

namespace AlbertsonK

/-- The unit vector at angle `θ`. -/
def uv (θ : ℝ) : Plane := !₂[cos θ, sin θ]

lemma uv_apply0 (θ : ℝ) : uv θ 0 = cos θ := by simp [uv]
lemma uv_apply1 (θ : ℝ) : uv θ 1 = sin θ := by simp [uv]

lemma norm_sq_plane (z : Plane) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)), Fin.sum_univ_two]
  simp [sq_abs]

lemma norm_uv (θ : ℝ) : ‖uv θ‖ = 1 := by
  have h := norm_sq_plane (uv θ)
  rw [uv_apply0, uv_apply1, cos_sq_add_sin_sq] at h
  have h0 : 0 ≤ ‖uv θ‖ := norm_nonneg _
  nlinarith

lemma plane_ext {a b : Plane} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i; fin_cases i
  · exact h0
  · exact h1

/-- Equal unit vectors: angles differ by a multiple of `2π`. -/
lemma uv_eq {θ ψ : ℝ} (h : uv θ = uv ψ) : ∃ k : ℤ, θ - ψ = 2 * π * k := by
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  simp only [uv_apply0, uv_apply1] at h0 h1
  exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp (Real.Angle.cos_sin_inj h0 h1)

/-- Within an interval shorter than `2π`, `uv` is injective. -/
lemma uv_injOn {α β : ℝ} (hab : β - α < 2 * π) : InjOn uv (Icc α β) := by
  intro θ hθ ψ hψ h
  obtain ⟨k, hk⟩ := uv_eq h
  have hlt : |θ - ψ| < 2 * π := by
    rw [abs_lt]; constructor <;> linarith [hθ.1, hθ.2, hψ.1, hψ.2]
  rw [hk, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)] at hlt
  have : |(k : ℝ)| < 1 := by
    by_contra hc; push Not at hc
    have : 2 * π * 1 ≤ 2 * π * |(k:ℝ)| := mul_le_mul_of_nonneg_left hc (by positivity)
    linarith
  have hk0 : k = 0 := by
    have : |k| < 1 := by exact_mod_cast this
    have := abs_lt.mp this
    omega
  rw [hk0] at hk; simp at hk; linarith

/-- Every unit vector is some `uv ψ` with `ψ ∈ (-π, π]`. -/
lemma exists_angle {d : Plane} (hd : ‖d‖ = 1) : ∃ ψ ∈ Ioc (-π) π, uv ψ = d := by
  set z : ℂ := ⟨d 0, d 1⟩
  have hz : ‖z‖ = 1 := by
    have h1 := norm_sq_plane d
    rw [hd] at h1
    have : ‖z‖ ^ 2 = d 0 ^ 2 + d 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [z]; ring
    have h0 : 0 ≤ ‖z‖ := norm_nonneg _
    nlinarith
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; exact zero_ne_one hz
  refine ⟨Complex.arg z, ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩, plane_ext ?_ ?_⟩
  · rw [uv_apply0, Complex.cos_arg hz0, hz]; simp [z]
  · rw [uv_apply1, Complex.sin_arg, hz]; simp [z]

/-- A circular arc around `w` of radius `ρ`, angles in `[α, β]`. -/
def carc (w : Plane) (ρ α β : ℝ) : Set Plane := (fun θ => w + ρ • uv θ) '' Icc α β

lemma carc_isArc (w : Plane) {ρ α β : ℝ} (hρ : 0 < ρ) (hab : α < β) (hab' : β - α < 2 * π) :
    IsArcBetween (carc w ρ α β) (w + ρ • uv α) (w + ρ • uv β) := by
  refine ⟨fun t => w + ρ • uv (α + t * (β - α)), ?_, ?_, ?_, by simp, by simp⟩
  · apply Continuous.continuousOn
    unfold uv
    fun_prop
  · intro s hs t ht hst
    simp only at hst
    have h1 : uv (α + s * (β - α)) = uv (α + t * (β - α)) := by
      have := add_left_cancel hst
      exact smul_right_injective _ hρ.ne' this
    have hmem : ∀ x ∈ unitInterval, α + x * (β - α) ∈ Icc α β := fun x hx =>
      ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
    have := uv_injOn hab' (hmem s hs) (hmem t ht) h1
    have hba : β - α ≠ 0 := by linarith
    have : s * (β - α) = t * (β - α) := by linarith
    exact mul_right_cancel₀ hba this
  · ext z; constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨α + t * (β - α), ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, rfl⟩
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨(θ - α) / (β - α), ⟨div_nonneg (by linarith [hθ.1]) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith [hθ.2])⟩, ?_⟩
      simp only
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne'), add_sub_cancel]

/-- Norm of a point on a ray. -/
lemma norm_ray (s θ : ℝ) (hs : 0 ≤ s) : ‖s • uv θ‖ = s := by
  rw [norm_smul, norm_uv, mul_one, Real.norm_of_nonneg hs]

/-- A point on a circle of radius `ρ` and on the ray at angle `ψ` (at distance `s ≥ 0`):
then `s = ρ` and the angle agrees mod `2π`. -/
lemma carc_ray {w : Plane} {ρ θ s ψ : ℝ} (hρ : 0 ≤ ρ) (hs : 0 ≤ s)
    (h : w + ρ • uv θ = w + s • uv ψ) : s = ρ ∧ (0 < ρ → ∃ k : ℤ, θ - ψ = 2 * π * k) := by
  have h' := add_left_cancel h
  have hn := congrArg norm h'
  rw [norm_ray _ _ hρ, norm_ray _ _ hs] at hn
  refine ⟨hn.symm, fun hρ' => uv_eq ?_⟩
  rw [← hn] at h'
  exact smul_right_injective _ hρ'.ne' h'

end AlbertsonK

#print axioms AlbertsonK.carc_isArc
