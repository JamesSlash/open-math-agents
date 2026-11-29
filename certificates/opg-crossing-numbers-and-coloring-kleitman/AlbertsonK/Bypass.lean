/-
# Bypasses around a vertex

At a point `w`, between two distinct unit directions `d₁ d₂`: go in along `d₁` from radius `R`
to radius `ρ`, around the circle of radius `ρ` on the chosen side, and out along `d₂`.
A ray in another direction meets the circular part only at radius `ρ`, and only if its angle is on
the chosen side (`side_of_carc`).
-/
import AlbertsonK.Chain
import AlbertsonK.Trunc

open Set Schoenflies Real

set_option linter.unusedSectionVars false

noncomputable section

namespace AlbertsonK

lemma Reach.symm {S : Set Plane} {a b : Plane} (h : Reach S a b) : Reach S b a := by
  rcases h with h | ⟨C, hC, h⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨C, hC, h.reverse⟩

/-- An angle of a unit vector, in `(-π, π]`. -/
def ang (d : Plane) : ℝ := if h : ‖d‖ = 1 then Classical.choose (exists_angle h) else 0

lemma ang_spec {d : Plane} (h : ‖d‖ = 1) : ang d ∈ Ioc (-π) π ∧ uv (ang d) = d := by
  rw [ang, dif_pos h]; exact Classical.choose_spec (exists_angle h)

def lo (d₁ d₂ : Plane) : ℝ := min (ang d₁) (ang d₂)
def hi (d₁ d₂ : Plane) : ℝ := max (ang d₁) (ang d₂)
def bα (d₁ d₂ : Plane) (sd : Bool) : ℝ := if sd then lo d₁ d₂ else hi d₁ d₂
def bβ (d₁ d₂ : Plane) (sd : Bool) : ℝ := if sd then hi d₁ d₂ else lo d₁ d₂ + 2 * π

/-- Radial segment between radii `ρ` and `R`. -/
def rseg (w d : Plane) (ρ R : ℝ) : Set Plane := segment ℝ (w + ρ • d) (w + R • d)

/-- The bypass. -/
def byp (w d₁ d₂ : Plane) (ρ R : ℝ) (sd : Bool) : Set Plane :=
  rseg w d₁ ρ R ∪ carc w ρ (bα d₁ d₂ sd) (bβ d₁ d₂ sd) ∪ rseg w d₂ ρ R

lemma uv_add_two_pi (θ : ℝ) : uv (θ + 2 * π) = uv θ := by
  apply plane_ext <;> simp [uv_apply0, uv_apply1]

lemma ang_ne {d₁ d₂ : Plane} (h1 : ‖d₁‖ = 1) (h2 : ‖d₂‖ = 1) (h : d₁ ≠ d₂) : ang d₁ ≠ ang d₂ := by
  intro e; apply h; rw [← (ang_spec h1).2, ← (ang_spec h2).2, e]

lemma lo_lt_hi {d₁ d₂ : Plane} (h1 : ‖d₁‖ = 1) (h2 : ‖d₂‖ = 1) (h : d₁ ≠ d₂) :
    lo d₁ d₂ < hi d₁ d₂ := by
  have := ang_ne h1 h2 h
  unfold lo hi
  rcases lt_or_gt_of_ne this with h | h
  · rw [min_eq_left h.le, max_eq_right h.le]; exact h
  · rw [min_eq_right h.le, max_eq_left h.le]; exact h

lemma hi_sub_lo {d₁ d₂ : Plane} (h1 : ‖d₁‖ = 1) (h2 : ‖d₂‖ = 1) : hi d₁ d₂ - lo d₁ d₂ < 2 * π := by
  have a1 := (ang_spec h1).1
  have a2 := (ang_spec h2).1
  unfold lo hi
  rcases le_total (ang d₁) (ang d₂) with h | h
  · rw [min_eq_left h, max_eq_right h]; linarith [a1.1, a2.2]
  · rw [min_eq_right h, max_eq_left h]; linarith [a1.2, a2.1]

lemma lo_hi_mem {d₁ d₂ : Plane} :
    (lo d₁ d₂ = ang d₁ ∧ hi d₁ d₂ = ang d₂) ∨ (lo d₁ d₂ = ang d₂ ∧ hi d₁ d₂ = ang d₁) := by
  unfold lo hi
  rcases le_total (ang d₁) (ang d₂) with h | h
  · left; exact ⟨min_eq_left h, max_eq_right h⟩
  · right; exact ⟨min_eq_right h, max_eq_left h⟩

lemma rseg_arc (w : Plane) {d : Plane} (hd : ‖d‖ = 1) {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) :
    IsArcBetween (rseg w d ρ R) (w + ρ • d) (w + R • d) := by
  refine isArcBetween_segment fun h => ?_
  have := congrArg (fun z => dist z w) h
  simp only [dist_ray _ _ hd hρ.le, dist_ray _ _ hd (hρ.le.trans hρR.le)] at this
  linarith

/-- The bypass connects the two outer points. -/
theorem byp_reach (w : Plane) {d₁ d₂ : Plane} (h1 : ‖d₁‖ = 1) (h2 : ‖d₂‖ = 1) (h : d₁ ≠ d₂)
    {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) (sd : Bool) :
    Reach (byp w d₁ d₂ ρ R sd) (w + R • d₁) (w + R • d₂) := by
  have hlh := lo_lt_hi h1 h2 h
  have hhl := hi_sub_lo h1 h2
  have hc : IsArcBetween (carc w ρ (bα d₁ d₂ sd) (bβ d₁ d₂ sd))
      (w + ρ • uv (bα d₁ d₂ sd)) (w + ρ • uv (bβ d₁ d₂ sd)) := by
    apply carc_isArc w hρ <;> cases sd <;> simp only [bα, bβ] <;> simp <;> linarith
  have hc' : Reach (carc w ρ (bα d₁ d₂ sd) (bβ d₁ d₂ sd)) (w + ρ • d₁) (w + ρ • d₂) := by
    have e1 := (ang_spec h1).2
    have e2 := (ang_spec h2).2
    rcases lo_hi_mem (d₁ := d₁) (d₂ := d₂) with ⟨a, b⟩ | ⟨a, b⟩ <;> cases sd <;>
      simp only [bα, bβ, Bool.false_eq_true, if_false, if_true, a, b, uv_add_two_pi, e1, e2] at hc ⊢
    · exact Reach.symm (Or.inr ⟨_, subset_rfl, hc⟩)
    · exact Or.inr ⟨_, subset_rfl, hc⟩
    · exact Or.inr ⟨_, subset_rfl, hc⟩
    · exact Reach.symm (Or.inr ⟨_, subset_rfl, hc⟩)
  have r1 : Reach (rseg w d₁ ρ R) (w + R • d₁) (w + ρ • d₁) :=
    Reach.symm (Or.inr ⟨_, subset_rfl, rseg_arc w h1 hρ hρR⟩)
  have r2 : Reach (rseg w d₂ ρ R) (w + ρ • d₂) (w + R • d₂) := Or.inr ⟨_, subset_rfl, rseg_arc w h2 hρ hρR⟩
  exact (r1.trans hc').trans r2

lemma mem_byp {w d₁ d₂ z : Plane} {ρ R : ℝ} {sd : Bool} (hρR : ρ ≤ R) (hz : z ∈ byp w d₁ d₂ ρ R sd) :
    (∃ t ∈ Icc ρ R, z = w + t • d₁) ∨ (∃ t ∈ Icc ρ R, z = w + t • d₂) ∨
      (∃ θ ∈ Icc (bα d₁ d₂ sd) (bβ d₁ d₂ sd), z = w + ρ • uv θ) := by
  rcases hz with (hz | ⟨θ, hθ, rfl⟩) | hz
  · exact Or.inl (seg_ray hρR hz)
  · exact Or.inr (Or.inr ⟨θ, hθ, rfl⟩)
  · exact Or.inr (Or.inl (seg_ray hρR hz))

/-- Two rays in different directions only meet at the origin. -/
lemma ray_ray {w d d' : Plane} (hd : ‖d‖ = 1) (hd' : ‖d'‖ = 1) (h : d ≠ d') {t t' : ℝ}
    (ht : 0 < t) (ht' : 0 ≤ t') (e : w + t • d = w + t' • d') : False := by
  have e' := add_left_cancel e
  have hn := congrArg norm e'
  rw [norm_smul, norm_smul, hd, hd', Real.norm_of_nonneg ht.le, Real.norm_of_nonneg ht'] at hn
  simp only [mul_one] at hn
  rw [← hn] at e'
  exact h (smul_right_injective _ ht.ne' e')

/-- Where a ray in another direction meets the circular part. -/
theorem side_of_carc {w d₁ d₂ d : Plane} (h1 : ‖d₁‖ = 1) (h2 : ‖d₂‖ = 1) (hd : ‖d‖ = 1)
    (h12 : d₁ ≠ d₂) (hd1 : d ≠ d₁) (hd2 : d ≠ d₂) {ρ t θ : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t) {sd : Bool}
    (hθ : θ ∈ Icc (bα d₁ d₂ sd) (bβ d₁ d₂ sd)) (e : w + ρ • uv θ = w + t • d) :
    t = ρ ∧ (sd = true ↔ (lo d₁ d₂ < ang d ∧ ang d < hi d₁ d₂)) := by
  obtain ⟨ha, hu⟩ := ang_spec hd
  rw [← hu] at e
  obtain ⟨htρ, hk⟩ := carc_ray hρ.le ht e
  obtain ⟨k, hk⟩ := hk hρ
  refine ⟨htρ, ?_⟩
  have hlo : ang d ≠ lo d₁ d₂ := by
    rcases lo_hi_mem (d₁ := d₁) (d₂ := d₂) with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a] <;> intro e' <;>
      [exact hd1 (by rw [← hu, e', (ang_spec h1).2]); exact hd2 (by rw [← hu, e', (ang_spec h2).2])]
  have hhi : ang d ≠ hi d₁ d₂ := by
    rcases lo_hi_mem (d₁ := d₁) (d₂ := d₂) with ⟨-, a⟩ | ⟨-, a⟩ <;> rw [a] <;> intro e' <;>
      [exact hd2 (by rw [← hu, e', (ang_spec h2).2]); exact hd1 (by rw [← hu, e', (ang_spec h1).2])]
  have l1 := (ang_spec h1).1
  have l2 := (ang_spec h2).1
  have hlo_m : -π < lo d₁ d₂ := by unfold lo; exact lt_min l1.1 l2.1
  have hhi_m : hi d₁ d₂ ≤ π := by unfold hi; exact max_le l1.2 l2.2
  have hlh := lo_lt_hi h1 h2 h12
  have pp := pi_pos
  cases sd
  · simp only [bα, bβ, Bool.false_eq_true, if_false] at hθ
    simp only [Bool.false_eq_true, false_iff, not_and, not_lt]
    intro hl
    by_contra hh; push Not at hh
    have a1 : 0 < θ - ang d := by linarith [hθ.1]
    have a2 : θ - ang d < 2 * π := by linarith [hθ.2]
    rw [hk] at a1 a2
    have k1 : (0 : ℝ) < k := by nlinarith
    have k2 : (k : ℝ) < 1 := by nlinarith
    have : (0 : ℤ) < k := by exact_mod_cast k1
    have : k < (1 : ℤ) := by exact_mod_cast k2
    omega
  · simp only [bα, bβ, if_true] at hθ
    simp only [true_iff]
    have a1 : -(2 * π) < θ - ang d := by linarith [hθ.1, ha.2]
    have a2 : θ - ang d < 2 * π := by linarith [hθ.2, ha.1]
    rw [hk] at a1 a2
    have k1 : (-1 : ℝ) < k := by nlinarith
    have k2 : (k : ℝ) < 1 := by nlinarith
    have : (-1 : ℤ) < k := by exact_mod_cast k1
    have : k < (1 : ℤ) := by exact_mod_cast k2
    have hk0 : k = 0 := by omega
    rw [hk0] at hk; simp at hk
    have : θ = ang d := by linarith
    rw [this] at hθ
    exact ⟨lt_of_le_of_ne hθ.1 (Ne.symm hlo), lt_of_le_of_ne hθ.2 hhi⟩

end AlbertsonK

#print axioms AlbertsonK.byp_reach
#print axioms AlbertsonK.side_of_carc
