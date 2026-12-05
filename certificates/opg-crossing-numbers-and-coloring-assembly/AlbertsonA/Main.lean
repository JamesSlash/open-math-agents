/-
# Albertson's conjecture: assembled theorem

See `AlbertsonA.Defs` for the statement, the reduction to critical graphs and the named inputs.
-/
import AlbertsonA.Defs
import AlbertsonA.Large
import AlbertsonA.Near
import AlbertsonA.Bounded

open OMA.S_opg_crossing_numbers_and_coloring OMA.AlbertsonRegression AlbertsonComb

namespace AlbertsonA

/-! ## The assembled theorem -/

/-- **Albertson's conjecture**, the genuine statement, from the open inputs only.
Proved inputs (Kleitman, smoothing, certificates, critical subgraphs, monotonicity,
`cr(K₄) = 0`, BK 4(b) from 4(a) + Ackerman, the near range `nearGlue`, the bounded range
`boundedGlue`, the large range `largeGlue`) are discharged inside. -/
theorem albertson_of
    (hSmall : SmallCasesHyp) (h4a : BK4aHyp) (hack : AckermanHyp) (hHH : HararyHillHyp)
    (hTK : SmallExcessHyp) :
    AlbertsonStatement :=
  of_critical <| crit_of_ranges hSmall hTK
    (nearGlue kleitmanAll smoothingAll (bk4b h4a hack) hHH nearCert)
    (boundedGlue kleitmanAll (bk4b h4a hack) hHH boundedCert)
    (largeGlue (bk4b h4a hack) hHH largeCert)

/-- The same theorem with the type of `main` written out exactly as in the PR #58236 file. -/
theorem main_of
    (hSmall : SmallCasesHyp) (h4a : BK4aHyp) (hack : AckermanHyp) (hHH : HararyHillHyp)
    (hTK : SmallExcessHyp) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (t : ℕ),
      (t : ℕ∞) ≤ G.chromaticNumber →
        crossingNumber (⊤ : SimpleGraph (Fin t)) ≤ crossingNumber G :=
  albertson_of hSmall h4a hack hHH hTK

/-- **Albertson's conjecture with Ackerman's theorem reduced to its `0`-pentagon lemmas**:
the open inputs are the small cases, BK 4(a), Ackerman's Lemmas 2.19–2.27 (`AckPentHyp`),
the Harary–Hill drawing and the small-excess subdivision lemma. -/
theorem main_of_pent
    (hSmall : SmallCasesHyp) (h4a : BK4aHyp) (hpent : AckPentHyp) (hHH : HararyHillHyp)
    (hTK : SmallExcessHyp) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (t : ℕ),
      (t : ℕ∞) ≤ G.chromaticNumber →
        crossingNumber (⊤ : SimpleGraph (Fin t)) ≤ crossingNumber G :=
  albertson_of hSmall h4a (ackerman_of_pent hpent) hHH hTK

end AlbertsonA

#print axioms AlbertsonA.of_critical
#print axioms AlbertsonA.albertson_of
#print axioms AlbertsonA.main_of
#print axioms AlbertsonA.main_of_pent
