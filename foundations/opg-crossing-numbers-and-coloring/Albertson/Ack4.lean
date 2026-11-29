import Albertson.PRTT
import Albertson.MapDensity

/-!
# Ackerman's `4`-planar density `m ≤ 6(n−2)`: map-level reduction

Route (see PLAN.md): Büngener's simplified proof (arXiv 2509.20999, building on Ackerman,
Comput. Geom. 85 (2019)).  Charge `|f| + v(f) − 4` per face (total `4n − 8`); it suffices that
after redistribution every face keeps `≥ v(f)/3`, i.e. `Σ_f (3|f| + 2v(f) − 12) ≥ 0`.
This file proves the Euler/counting reduction: on any map with `Local k` and Euler,
`Σ_f (3|f| + 2v(f) − 12) ≥ 0 ⇒ |E| ≤ 6(n−2)`.  The discharging itself is pending.
-/

set_option linter.unusedSectionVars false

open Finset Classical Equiv
noncomputable section

universe u

namespace OMA.AlbertsonFoundations.Maps.PMap

open Discharge2

variable (M : PMap.{u})

/-- Face weight `3|f| + 2v(f) − 12` (Büngener: final charge `≥ v(f)/3`). -/
def chg4 (d : M.D) : ℚ := 3 * (M.fs d : ℚ) + 2 * M.fr d - 12

lemma chg4_sum {k : ℕ} (hl : M.Local k) :
    ∑ d, M.chg4 d / (M.fs d : ℚ) = 10 * M.nE + 12 * M.nX - 12 * M.nfaces := by
  have D : (Fintype.card M.D : ℚ) = 2 * M.nE + 4 * M.nX := by
    rw [← card_real_darts' M hl, ← card_dummy_darts M hl]
    have := card_filter_add_card_filter_not (s := (univ : Finset M.D))
      (fun d => M.real (M.tail d))
    rw [card_univ] at this; exact_mod_cast this.symm
  have e : ∀ d, M.chg4 d / (M.fs d : ℚ) = 3 + 2 * ((M.fr d : ℚ) / M.fs d) - 12 * (1 / M.fs d) := by
    intro d; have := fs_pos M d; unfold chg4; field_simp
  simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_fr M hl, ← nfaces_eq]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  rw [D]; ring

/-- Euler reduction: nonnegative total face weight gives `|E| ≤ 6(n−2)`. -/
theorem dens6_of_chg4 {k : ℕ} (he : M.Euler) (hl : M.Local k)
    (hc : 0 ≤ ∑ d, M.chg4 d / (M.fs d : ℚ)) : M.nE ≤ 6 * (M.nR - 2) := by
  rw [chg4_sum M hl] at hc
  have W : (Fintype.card M.W : ℚ) = M.nR + M.nX := by
    unfold nR nX
    have := card_filter_add_card_filter_not (s := (univ : Finset M.W)) M.real
    rw [card_univ] at this; exact_mod_cast this.symm
  have Dc : (Fintype.card M.D : ℚ) = 2 * M.nE + 4 * M.nX := by
    rw [← card_real_darts' M hl, ← card_dummy_darts M hl]
    have := card_filter_add_card_filter_not (s := (univ : Finset M.D))
      (fun d => M.real (M.tail d))
    rw [card_univ] at this; exact_mod_cast this.symm
  have Eu : (4 : ℚ) ≤ 2 * (Fintype.card M.W : ℚ) - Fintype.card M.D + 2 * M.nfaces := by
    unfold Euler at he; exact_mod_cast he
  linarith

end OMA.AlbertsonFoundations.Maps.PMap

#print axioms OMA.AlbertsonFoundations.Maps.PMap.dens6_of_chg4
