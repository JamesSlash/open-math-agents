/-
# The sampling bounds of the foundations without the Kleitman hypothesis

`Albertson.Sampling` (foundations tree, not modified here) states (2.5) `cq_bound` and
Lemma 2.7 `kct_bound` under `hK : KleitmanHyp V`. `AlbertsonK.kleitmanHyp` proves that
hypothesis for every finite vertex type, so both bounds hold unconditionally.
-/
import AlbertsonK.KMain

open Classical OMA.AlbertsonFoundations.Sampling

namespace AlbertsonK

/-- **(2.5)** `cr(K_q) ≥ q(q−1)(q−2)(q−3)(q−7) / (80 (q−6))` for `q ≥ 7`, unconditionally. -/
theorem cq_bound {V : Type*} [Fintype V] [Nonempty V] (hq : 7 ≤ Fintype.card V) :
    (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) *
        ((Fintype.card V : ℝ) - 3) * ((Fintype.card V : ℝ) - 7) / (80 * ((Fintype.card V : ℝ) - 6)) ≤
      CrossingNumber (⊤ : SimpleGraph V) :=
  OMA.AlbertsonFoundations.Sampling.cq_bound (kleitmanHyp V) hq

/-- **Lemma 2.7** `cr(K_{c,t}) ≥ (c(c−1)/5) ⌊t/2⌋ ⌊(t−1)/2⌋` for `c ≥ 5`, unconditionally. -/
theorem kct_bound {V : Type*} [Fintype V] [Nonempty V]
    (A B : Finset V) (hAB : Disjoint A B) (hc : 5 ≤ A.card) :
    (A.card : ℝ) * ((A.card : ℝ) - 1) / 5 * ((B.card / 2 : ℕ) : ℝ) * (((B.card - 1) / 2 : ℕ) : ℝ) ≤
      CrossingNumber (bip A B) :=
  OMA.AlbertsonFoundations.Sampling.kct_bound (kleitmanHyp V) A B hAB hc

end AlbertsonK

#print axioms AlbertsonK.kleitmanHyp
#print axioms AlbertsonK.cq_bound
#print axioms AlbertsonK.kct_bound
