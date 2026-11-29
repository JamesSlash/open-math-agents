/-
# Albertson's conjecture: assembled theorem

See `AlbertsonA.Defs` for the statement, the reduction to critical graphs and the named inputs.
-/
import AlbertsonA.Defs
import AlbertsonA.Large

open OMA.S_opg_crossing_numbers_and_coloring OMA.AlbertsonRegression AlbertsonComb

namespace AlbertsonA

/-! ## The assembled theorem -/

/-- **Albertson's conjecture**, the genuine statement, from the open inputs only.
Proved inputs (Kleitman, smoothing, certificates, critical subgraphs, monotonicity,
`cr(K₄) = 0`, BK 4(b) from 4(a) + Ackerman, the large range `largeGlue`) are discharged inside. -/
theorem albertson_of
    (hSmall : SmallCasesHyp) (h4a : BK4aHyp) (hack : AckermanHyp) (hHH : HararyHillHyp)
    (hTK : SmallExcessHyp) (hN : NearGlue) (hB : BoundedGlue) :
    AlbertsonStatement :=
  of_critical <| crit_of_ranges hSmall hTK
    (hN kleitmanAll smoothingAll (bk4b h4a hack) nearCert)
    (hB kleitmanAll (bk4b h4a hack) hHH boundedCert)
    (largeGlue (bk4b h4a hack) hHH largeCert)

/-- The same theorem with the type of `main` written out exactly as in the PR #58236 file. -/
theorem main_of
    (hSmall : SmallCasesHyp) (h4a : BK4aHyp) (hack : AckermanHyp) (hHH : HararyHillHyp)
    (hTK : SmallExcessHyp) (hN : NearGlue) (hB : BoundedGlue) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (t : ℕ),
      (t : ℕ∞) ≤ G.chromaticNumber →
        crossingNumber (⊤ : SimpleGraph (Fin t)) ≤ crossingNumber G :=
  albertson_of hSmall h4a hack hHH hTK hN hB

end AlbertsonA

#print axioms AlbertsonA.of_critical
#print axioms AlbertsonA.albertson_of
#print axioms AlbertsonA.main_of
