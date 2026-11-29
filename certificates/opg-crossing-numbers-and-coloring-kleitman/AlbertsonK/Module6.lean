/-
# Module 6 closed: Sadhu's Lemma 4.4 (smoothing) with no hypothesis
-/
import AlbertsonK.AsmE
import AlbertsonK.Super

open AlbertsonComb Classical

/-- **Lemma 4.4 (smoothing)**, unconditionally, for Pegden's `CrossingNumber`. -/
theorem AlbertsonK.smoothing {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {r : ℕ} (c b : ℕ) (hr : 3 ≤ r) :
    SmoothingHyp G r c b (fun H => CrossingNumber H) (CrossingNumber (⊤ : SimpleGraph (Fin r))) :=
  AlbertsonK.smoothingHyp_of_local (AlbertsonK.localSmoothing G r) hr

#print axioms AlbertsonK.smoothing
#print axioms AlbertsonK.cr_superadd
#print axioms AlbertsonK.crossingNumber_eq
