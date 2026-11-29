import Mathlib.Tactic
import Tablet.PlanarRot90CoefficientUniqueness

/-!
(Albertson project addition, not part of Pegden's original tablet.)
If the clockwise successor of a germ ray is the opposite ray, the sector between them is an open
half-disk. So no germ ray lies strictly on its clockwise side.
-/

open Classical
noncomputable section

lemma AntipodalNextHalfPlane {ι : Type*} [DecidableEq ι] (p : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ)
    (u : ι → EuclideanSpace ℝ (Fin 2)) (hu : ∀ i, u i ≠ 0) (next : ι → ι) (i : ι)
    (S : Set (EuclideanSpace ℝ (Fin 2)))
    (hS : if h : next i = i then
            S = Metric.ball p ρ \
                ({q | ∃ t : ℝ, 0 < t ∧ q = p + t • u i} ∪
                  ({p} : Set (EuclideanSpace ℝ (Fin 2))))
          else
            ∃ c s : ℝ,
              (s ≠ 0 ∨ c < 0) ∧
              u (next i) = c • u i - s • PlanarRot90 (u i) ∧
              S =
                (let base : EuclideanSpace ℝ (Fin 2) := u i
                 let baseChart : EuclideanSpace ℝ (Fin 2) →
                    EuclideanSpace ℝ (Fin 2) :=
                  fun z => p + z 0 • base + z 1 • PlanarRot90 base
                 if 0 < s then
                   baseChart ''
                    {z : EuclideanSpace ℝ (Fin 2) |
                      z 0 ^ 2 + z 1 ^ 2 < (ρ / ‖base‖) ^ 2 ∧
                      z 1 < 0 ∧ 0 < c * z 1 + s * z 0}
                 else if s < 0 then
                   baseChart ''
                    {z : EuclideanSpace ℝ (Fin 2) |
                      z 0 ^ 2 + z 1 ^ 2 < (ρ / ‖base‖) ^ 2 ∧
                      (z 1 < 0 ∨ 0 < c * z 1 + s * z 0)}
                 else
                   baseChart ''
                    {z : EuclideanSpace ℝ (Fin 2) |
                      z 0 ^ 2 + z 1 ^ 2 < (ρ / ‖base‖) ^ 2 ∧
                      z 1 < 0}))
    (hρ : 0 < ρ)
    (hdisj : ∀ j, Disjoint S {q | ∃ t : ℝ, 0 < t ∧ q = p + t • u j})
    (hanti : ∃ t : ℝ, 0 < t ∧ u (next i) = (-t) • u i)
    (j : ι) (a b : ℝ) (hj : u j = a • u i + b • PlanarRot90 (u i)) : 0 ≤ b := by
  obtain ⟨t, ht, hnt⟩ := hanti
  have hui := hu i
  by_cases hfix : next i = i
  · exfalso
    rw [hfix] at hnt
    have : (1 + t) • u i = 0 := by rw [add_smul, one_smul]; nth_rw 1 [hnt]; simp
    rcases smul_eq_zero.mp this with h | h
    · linarith
    · exact hui h
  rw [dif_neg hfix] at hS
  obtain ⟨c, s, -, hnext, hSdef⟩ := hS
  have hcs : u (next i) = c • u i + (-s) • PlanarRot90 (u i) := by
    rw [hnext, neg_smul, sub_eq_add_neg]
  have hts : u (next i) = (-t) • u i + (0 : ℝ) • PlanarRot90 (u i) := by
    rw [hnt, zero_smul, add_zero]
  have h1 := PlanarRot90CoefficientUniqueness hui hcs
  have h2 := PlanarRot90CoefficientUniqueness hui hts
  have hs0 : s = 0 := by linarith [h1.2, h2.2]
  subst hs0
  simp only [lt_irrefl, if_false] at hSdef
  by_contra hb
  push_neg at hb
  have hn : 0 < ‖u i‖ := norm_pos_iff.mpr hui
  have hR : 0 < (ρ / ‖u i‖) ^ 2 := by positivity
  -- a small multiple of `(a, b)` lies in the half-disk
  obtain ⟨τ, hτ, hτsmall⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ^ 2 * (a ^ 2 + b ^ 2) < (ρ / ‖u i‖) ^ 2 := by
    refine ⟨Real.sqrt ((ρ / ‖u i‖) ^ 2 / (2 * (a ^ 2 + b ^ 2))), ?_, ?_⟩
    · have : 0 < b ^ 2 := by nlinarith
      apply Real.sqrt_pos.mpr
      have : 0 < a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg a]
      positivity
    · have hpos : 0 < a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg a]
      rw [Real.sq_sqrt (by positivity)]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![τ * a, τ * b]
  have hz0 : z 0 = τ * a := rfl
  have hz1 : z 1 = τ * b := rfl
  have hmem : p + τ • u j ∈ S := by
    rw [hSdef]
    refine ⟨z, ⟨?_, ?_⟩, ?_⟩
    · rw [hz0, hz1]; nlinarith
    · rw [hz1]; exact mul_neg_of_pos_of_neg hτ hb
    · simp only [hz0, hz1]
      rw [hj, smul_add, smul_smul, smul_smul, add_assoc]
  exact Set.disjoint_left.mp (hdisj j) hmem ⟨τ, hτ, rfl⟩
