/-
# Choosing the translation vector

A property that holds eventually as `δ → 0`, together with finitely many conditions
`o x y δ ≠ 0` (`x ≠ y`), is satisfied by some `δ`: take `δ = ε • w` with `w` off the
finitely many lines through the origin parallel to the `y - x`, and `ε > 0` small.
-/
import AlbertsonK.KBlk

open Set Filter Topology Schoenflies

noncomputable section

namespace AlbertsonK

/-- Genericity of `δ` with respect to finitely many lines. -/
def GenL (L : List (Plane × Plane)) (δ : Plane) : Prop := ∀ x ∈ L, o x.1 x.2 δ ≠ 0

lemma o_smul (x y w : Plane) (ε : ℝ) : o x y (ε • w) = o x y 0 + ε * cr2 (y - x) w := by
  simp only [o, cr2, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.zero_apply]; ring

lemma o_zero_left (v w : Plane) : o 0 v w = cr2 v w := by
  simp only [o, cr2, PiLp.zero_apply, sub_zero]

theorem exists_good (L : List (Plane × Plane)) (hL : ∀ x ∈ L, x.1 ≠ x.2) {F : Plane → Prop}
    (hF : ∀ᶠ δ in 𝓝 (0 : Plane), F δ) : ∃ δ, F δ ∧ GenL L δ := by
  -- a direction off all the lines
  obtain ⟨w, hw⟩ := exists_gen (L.map fun x => ((0 : Plane), x.2 - x.1)) (by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact fun h => hL y hy (sub_eq_zero.1 h.symm).symm)
  have hw' : ∀ x ∈ L, cr2 (x.2 - x.1) w ≠ 0 := fun x hx => by
    have := hw _ (List.mem_map.2 ⟨x, hx, rfl⟩); rwa [o_zero_left] at this
  have ht : Tendsto (fun ε : ℝ => ε • w) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => ε • w) (𝓝 0) (𝓝 ((0 : ℝ) • w)) :=
      (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F (ε • w) := ht.eventually hF
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ L, o x.1 x.2 (ε • w) ≠ 0 := by
    refine (Filter.eventually_all_finite (I := {x | x ∈ L}) L.finite_toSet).2 ?_
    intro x hx
    change x ∈ L at hx
    by_cases ha : o x.1 x.2 0 = 0
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      rw [o_smul, ha, zero_add]; exact mul_ne_zero hε.ne' (hw' x hx)
    · have hc : Continuous fun ε : ℝ => o x.1 x.2 0 + ε * cr2 (x.2 - x.1) w := by fun_prop
      have := (hc.tendsto 0).eventually_ne (by simpa using ha)
      filter_upwards [this.filter_mono nhdsWithin_le_nhds] with ε hε
      rw [o_smul]; exact hε
  obtain ⟨ε, h1, h2⟩ := (h1.and h2).exists
  exact ⟨ε • w, h1, h2⟩

end AlbertsonK

#print axioms AlbertsonK.exists_good
