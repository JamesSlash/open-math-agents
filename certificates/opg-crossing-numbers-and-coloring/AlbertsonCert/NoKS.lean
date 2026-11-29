/-
Avoiding Kostochka–Stiebitz (audit item G3).

Sadhu's edge primitive `μ_G` is Gallai's bound `2m ≥ (r-1)n + (n-r)(2r-n) - 2`, valid by
Gallai (1963) for `r + 2 ≤ n ≤ 2r - 2`; at `n = 2r - 1` it is a theorem of
Kostochka–Stiebitz (1999). For `n ≥ 2r` it is weaker than `μ_D`. A box tagged `G`
therefore avoids Kostochka–Stiebitz as soon as it contains no graph point with `n = 2r - 1`,
i.e. no point `(ρ, x) = ((2r-1)/r, 1/r)` with an integer `r ≥ 19`.
-/
import AlbertsonCert.BoundedDefs

namespace AlbertsonCert

/-- The box contains no graph point with `n = 2r - 1` (`ρ = 2 - 1/r`, `x = 1/r`, `r ≥ 19`). -/
def NoKSPoint (B : Box) : Prop :=
  ∀ r : ℕ, 19 ≤ r → B.x.lo ≤ 1 / (r : ℚ) → 1 / (r : ℚ) ≤ B.x.hi →
    B.r.lo ≤ 2 - 1 / (r : ℚ) → 2 - 1 / (r : ℚ) ≤ B.r.hi → False

/-- Leaves tagged `G` must avoid the `n = 2r - 1` graph points. -/
def GallaiOK (B : Box) (t : Tag) : Prop := t = .G → NoKSPoint B

/-- Kernel-computable sufficient check for `GallaiOK`. -/
def gallaiCheck (B : Box) (t : Tag) : Bool :=
  decide (t ≠ .G) || decide (B.r.hi + 2 * B.x.hi ≤ 2) || decide (2 ≤ B.r.lo) ||
  (decide (0 < B.x.a) && decide (0 < B.x.D) &&
    allTo (fun r => decide (r < 19) ||
      !(decide (B.x.lo ≤ 1 / (r : ℚ) ∧ 1 / (r : ℚ) ≤ B.x.hi ∧
        B.r.lo ≤ 2 - 1 / (r : ℚ) ∧ 2 - 1 / (r : ℚ) ≤ B.r.hi)))
      ((B.x.D / B.x.a).toNat + 1))

theorem gallaiCheck_sound (B : Box) (t : Tag) (h : gallaiCheck B t = true) : GallaiOK B t := by
  intro ht r hr hx0 hx1 hr0 hr1
  have hrpos : (0 : ℚ) < 1 / (r : ℚ) := by
    have : (0 : ℚ) < r := by exact_mod_cast (show 0 < r by omega)
    positivity
  simp only [gallaiCheck, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ((h | h) | h) | ⟨⟨ha, hD⟩, hall⟩
  · exact h ht
  · linarith
  · linarith
  · have hle : (r : ℤ) ≤ B.x.D / B.x.a := by
      apply Int.le_ediv_of_mul_le ha
      have : (B.x.a : ℚ) / B.x.D ≤ 1 / (r : ℚ) := hx0
      have hD' : (0 : ℚ) < B.x.D := by exact_mod_cast hD
      have hr' : (0 : ℚ) < r := by exact_mod_cast (show 0 < r by omega)
      rw [div_le_div_iff₀ hD' hr'] at this
      exact_mod_cast (by linarith : (r : ℚ) * B.x.a ≤ B.x.D)
    have hlt : r < (B.x.D / B.x.a).toNat + 1 := by omega
    have := allTo_spec _ _ hall r hlt
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at this
    rcases this with h | h
    · omega
    · exact h ⟨hx0, hx1, hr0, hr1⟩

/-- Leaf checker for certificates that avoid Kostochka–Stiebitz. -/
def leafCheckNK (kn kd : ℕ) (L : Box × Witness) : Bool :=
  gallaiCheck L.1 L.2.tag && leafCheck kn kd L

lemma leafCheck_of_eq {kn kd : ℕ} {L L' : Box × Witness} (h : L = L')
    (hc : leafCheck kn kd L' = true) : leafCheck kn kd L = true := h ▸ hc

lemma leafCheckNK_of_eq {kn kd : ℕ} {L L' : Box × Witness} (h : L = L')
    (hg : gallaiCheck L'.1 L'.2.tag = true) (hc : leafCheck kn kd L' = true) :
    leafCheckNK kn kd L = true := by
  subst h; simp [leafCheckNK, hg, hc]

end AlbertsonCert
