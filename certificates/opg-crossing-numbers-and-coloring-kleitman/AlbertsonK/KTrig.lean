/-
# Cyclic order of three directions from their angles
-/
import AlbertsonK.KDraw
import AlbertsonK.Bypass

open Set Real Schoenflies

noncomputable section

namespace AlbertsonK

/-- Counterclockwise cyclic order of three reals. -/
def cycR (a b c : ℝ) : Bool :=
  (decide (a < b) && decide (b < c)) || (decide (b < c) && decide (c < a)) ||
    (decide (c < a) && decide (a < b))

lemma cycB_rot (a b c : ℝ) : cycB a b c = cycB b c a := by
  unfold cycB; cases sg a <;> cases sg b <;> cases sg c <;> rfl

lemma sg_pos {x : ℝ} (h : 0 < x) : sg x = true := by simp [sg, h]
lemma sg_npos {x : ℝ} (h : x ≤ 0) : sg x = false := by simp [sg, not_lt.2 h]

lemma sin_neg_of {t : ℝ} (h1 : π < t) (h2 : t < 2 * π) : sin t < 0 := by
  have : 0 < sin (t - π) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [sin_sub_pi] at this; linarith

lemma big_of {t : ℝ} (h0 : 0 < t) (h : sin t ≤ 0) : π ≤ t := by
  by_contra h'; push_neg at h'; linarith [sin_pos_of_pos_of_lt_pi h0 h']

lemma cyc_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x + y < 2 * π) :
    cycB (sin x) (sin y) (-sin (x + y)) = true := by
  have hz : -sin (x + y) = sin (2 * π - x - y) := by
    rw [show 2 * π - x - y = -(x + y) + 2 * π by ring, sin_add_two_pi, sin_neg]
  rw [hz]
  unfold cycB
  by_cases h1 : x < π
  · by_cases h2 : y < π
    · simp [sg_pos (sin_pos_of_pos_of_lt_pi hx h1), sg_pos (sin_pos_of_pos_of_lt_pi hy h2)]
    · have : 0 < sin (2 * π - x - y) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      simp [sg_pos this, sg_pos (sin_pos_of_pos_of_lt_pi hx h1)]
  · have : 0 < sin (2 * π - x - y) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hy' : 0 < sin y := sin_pos_of_pos_of_lt_pi hy (by linarith)
    simp [sg_pos this, sg_pos hy']

lemma cyc_neg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x + y < 2 * π) :
    cycB (sin (x + y)) (-sin y) (-sin x) = false := by
  unfold cycB
  by_cases h1 : 0 < -sin y
  · have hy' : π < y := lt_of_le_of_ne (big_of hy (by linarith)) (fun e => by
      rw [← e, sin_pi] at h1; linarith)
    have hx' : 0 < sin x := sin_pos_of_pos_of_lt_pi hx (by linarith)
    have h3 : sin (x + y) < 0 := sin_neg_of (by linarith) hxy
    simp [sg_npos h3.le, sg_npos (by linarith : -sin x ≤ 0)]
  · by_cases h2 : 0 < -sin x
    · have hx' : π < x := lt_of_le_of_ne (big_of hx (by linarith)) (fun e => by
        rw [← e, sin_pi] at h2; linarith)
      have h3 : sin (x + y) < 0 := sin_neg_of (by linarith) hxy
      simp [sg_npos h3.le, sg_npos (not_lt.1 h1)]
    · simp [sg_npos (not_lt.1 h1), sg_npos (not_lt.1 h2)]

/-- **Three angles**: the sign pattern of the sines of differences is their cyclic order. -/
theorem trig3 {a b c : ℝ} (ha : a ∈ Ioc (-π) π) (hb : b ∈ Ioc (-π) π) (hc : c ∈ Ioc (-π) π)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    cycB (sin (b - a)) (sin (c - b)) (sin (a - c)) = cycR a b c := by
  obtain ⟨ha1, ha2⟩ := ha; obtain ⟨hb1, hb2⟩ := hb; obtain ⟨hc1, hc2⟩ := hc
  have s : ∀ u v : ℝ, sin (u - v) = - sin (v - u) := fun u v => by rw [← sin_neg]; ring_nf
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
    rcases lt_or_gt_of_ne hac with h3 | h3
  · -- a < b < c
    have := cyc_pos (x := b - a) (y := c - b) (by linarith) (by linarith) (by linarith)
    rw [show b - a + (c - b) = c - a by ring, ← s] at this
    rw [this]; simp [cycR, h1, h2]
  · exfalso; linarith
  · -- a < c < b
    have := cyc_neg (x := c - a) (y := b - c) (by linarith) (by linarith) (by linarith)
    rw [show c - a + (b - c) = b - a by ring, ← s, ← s] at this
    rw [this]; simp [cycR, h1, h3, lt_asymm h2, lt_asymm h1, lt_asymm h3]
  · -- c < a < b
    have := cyc_pos (x := a - c) (y := b - a) (by linarith) (by linarith) (by linarith)
    rw [show a - c + (b - a) = b - c by ring, ← s] at this
    rw [cycB_rot, cycB_rot, this]; simp [cycR, h1, h3]
  · -- b < a < c
    have := cyc_neg (x := a - b) (y := c - a) (by linarith) (by linarith) (by linarith)
    rw [show a - b + (c - a) = c - b by ring, ← s, ← s] at this
    rw [cycB_rot, this]; simp [cycR, h1, h2, h3, lt_asymm h1, lt_asymm h3]
  · -- b < c < a
    have := cyc_pos (x := c - b) (y := a - c) (by linarith) (by linarith) (by linarith)
    rw [show c - b + (a - c) = a - b by ring, ← s] at this
    rw [cycB_rot, this]; simp [cycR, h2, h3]
  · exfalso; linarith
  · -- c < b < a
    have := cyc_neg (x := b - c) (y := a - b) (by linarith) (by linarith) (by linarith)
    rw [show b - c + (a - b) = a - c by ring, ← s, ← s] at this
    rw [cycB_rot, cycB_rot, this]; simp [cycR, h1, h2, h3, lt_asymm h1, lt_asymm h2, lt_asymm h3]

lemma cr2_uv (α β : ℝ) : cr2 (uv α) (uv β) = sin (β - α) := by
  simp only [cr2, uv_apply0, uv_apply1, sin_sub]; ring

lemma sub_eq_ud {w a : Plane} (h : w ≠ a) : a - w = ‖a - w‖ • uv (ang (ud w a)) := by
  rw [(ang_spec (norm_ud h)).2, ud, smul_smul, mul_inv_cancel₀ (by
    rw [norm_ne_zero_iff, sub_ne_zero]; exact h.symm), one_smul]

lemma sg_mul_pos {r x : ℝ} (hr : 0 < r) : sg (r * x) = sg x := by
  unfold sg; congr 1; exact propext ⟨fun h => pos_of_mul_pos_right h hr.le, fun h => mul_pos hr h⟩

lemma cr2_sg {w a b : Plane} (ha : w ≠ a) (hb : w ≠ b) :
    sg (cr2 (a - w) (b - w)) = sg (sin (ang (ud w b) - ang (ud w a))) := by
  rw [sub_eq_ud ha, sub_eq_ud hb]
  have : ∀ (r s : ℝ) (u v : Plane), cr2 (r • u) (s • v) = (r * s) * cr2 u v := fun r s u v => by
    simp only [cr2, PiLp.smul_apply, smul_eq_mul]; ring
  rw [this, cr2_uv, sg_mul_pos (mul_pos (norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm ha)))
    (norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hb))))]

lemma cycB_sg {a b c a' b' c' : ℝ} (h1 : sg a = sg a') (h2 : sg b = sg b') (h3 : sg c = sg c') :
    cycB a b c = cycB a' b' c' := by unfold cycB; rw [h1, h2, h3]

/-- **cyc3 is the angular cyclic order.** -/
theorem cyc3_ang {w a b c : Plane} (ha : w ≠ a) (hb : w ≠ b) (hc : w ≠ c)
    (hab : ud w a ≠ ud w b) (hbc : ud w b ≠ ud w c) (hac : ud w a ≠ ud w c) :
    cyc3 w a b c = cycR (ang (ud w a)) (ang (ud w b)) (ang (ud w c)) := by
  unfold cyc3
  rw [cycB_sg (cr2_sg ha hb) (cr2_sg hb hc) (cr2_sg hc ha)]
  exact trig3 (ang_spec (norm_ud ha)).1 (ang_spec (norm_ud hb)).1 (ang_spec (norm_ud hc)).1
    (ang_ne (norm_ud ha) (norm_ud hb) hab) (ang_ne (norm_ud hb) (norm_ud hc) hbc)
    (ang_ne (norm_ud ha) (norm_ud hc) hac)

end AlbertsonK

#print axioms AlbertsonK.trig3
#print axioms AlbertsonK.cyc3_ang
