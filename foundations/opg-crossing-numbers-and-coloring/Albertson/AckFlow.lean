import Albertson.Wedge

/-!
# Charge flows for Ackerman's discharging

A discharging step is a flow `fl r g`: the face of dart `g` sends `fl r g` to the face of
dart `r`.  Flows conserve the total, so if every face ends with nonnegative charge then
`|E| ≤ 6(n − 2)` (via `dens6_of_chg4`).  Face charge after Step 2 (vertices took `1/3` from
each incident face), scaled by `3`: `3|f| + 2|V(f)| − 12` (`chg4`).
-/

set_option linter.unusedSectionVars false

open Finset Classical Equiv
noncomputable section

universe u

namespace OMA.AlbertsonFoundations.Maps.PMap

open Discharge2

variable (M : PMap.{u})

lemma sum_nonneg_of_faces (q : M.D → ℚ) (h : ∀ d, 0 ≤ ∑ x ∈ orbitF M.succ d, q x) :
    0 ≤ ∑ d, q d := by
  rw [M.sum_avg q]
  exact Finset.sum_nonneg fun d _ => mul_nonneg (by positivity) (h d)

/-- Final (scaled) face charge after a flow. -/
def fch (fl : M.D → M.D → ℚ) (d : M.D) : ℚ :=
  ∑ x ∈ orbitF M.succ d, (M.chg4 x / (M.fs x : ℚ) - 3 * ∑ r, fl r x + 3 * ∑ g, fl x g)

/-- **Discharging reduction**: any flow leaving every face nonnegative gives `|E| ≤ 6(n−2)`. -/
theorem dens6_of_flow {k : ℕ} (he : M.Euler) (hl : M.Local k) (fl : M.D → M.D → ℚ)
    (hf : ∀ d, 0 ≤ M.fch fl d) : M.nE ≤ 6 * (M.nR - 2) := by
  apply M.dens6_of_chg4 he hl
  have h := M.sum_nonneg_of_faces _ hf
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_comm (f := fun x r => fl r x)] at h
  linarith

end OMA.AlbertsonFoundations.Maps.PMap

#print axioms OMA.AlbertsonFoundations.Maps.PMap.dens6_of_flow
