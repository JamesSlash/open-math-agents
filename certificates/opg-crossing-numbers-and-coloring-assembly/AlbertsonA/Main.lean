/-
# Albertson's conjecture: assembly skeleton

Target: the genuine statement of `statements/opg-crossing-numbers-and-coloring.lean`
(corrected statement, open-math-agents PR #58236), restated verbatim as
`AlbertsonStatement` (the definitions are those of `Albertson.Statement`, identical to the PR
file without `main`).

Route: A. Sadhu, "A Proof of Albertson's Conjecture", arXiv:2609.01682v3 (Section 6).
Every input that is not yet formalized is an explicit, named hypothesis (a `Prop`), never an
axiom. Proved inputs used here: critical subgraphs and Gallai-type combinatorics
(`AlbertsonComb`), crossing-number monotonicity and `cr(K₄) = 0` (`Albertson.Regression`),
`bk4b_of` (`Albertson.KPlanar`), Kleitman (`AlbertsonK.kleitmanHyp`), smoothing
(`AlbertsonK.smoothing`), and the kernel-checked certificates (`AlbertsonCert`).
-/
import AlbertsonK.KUncond
import AlbertsonK.Module6
import Albertson.Regression
import Albertson.KPlanar
import AlbertsonCert.Main

open OMA.S_opg_crossing_numbers_and_coloring OMA.AlbertsonRegression AlbertsonComb

namespace AlbertsonA

/-- The genuine statement (`main` of the PR #58236 file), verbatim. -/
def AlbertsonStatement : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (t : ℕ),
    (t : ℕ∞) ≤ G.chromaticNumber →
      crossingNumber (⊤ : SimpleGraph (Fin t)) ≤ crossingNumber G

/-- Albertson for `s`-critical graphs on `n` vertices with `(s, n)` in the region `P`. -/
def CritCase (P : ℕ → ℕ → Prop) : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (s : ℕ), IsCritical H s →
    P s (Fintype.card W) → crossingNumber (⊤ : SimpleGraph (Fin s)) ≤ crossingNumber H

/-! ## Top level: reduction to critical graphs with `s ≥ 5` (proved) -/

/-- Sadhu §6, first step: take an `s`-critical subgraph, `s = χ(G)`, and use monotonicity
twice. The cases `s ≤ 4` are closed by `cr(K₄) = 0`. -/
theorem of_critical (h : CritCase fun s _ => 5 ≤ s) : AlbertsonStatement := by
  intro V _ G t ht
  classical
  obtain ⟨s, hs⟩ := exists_chromaticNumber_eq G
  have hts : t ≤ s := by rw [hs] at ht; exact_mod_cast ht
  refine (crossingNumber_complete_mono hts).trans ?_
  by_cases h4 : s ≤ 4
  · refine (crossingNumber_complete_mono h4).trans ?_
    rw [crossingNumber_K4]; exact bot_le
  · have hnc : ¬ G.Colorable (s - 1) := fun hc => by
      have := hc.chromaticNumber_le; rw [hs] at this
      have : s ≤ s - 1 := by exact_mod_cast this
      omega
    obtain ⟨H, hH⟩ := exists_critical_subgraph (by omega : 0 < s) hnc
    exact (h _ H.coe s hH (by omega)).trans
      (crossingNumber_le_of_injective_hom H.hom (fun a b hab => Subtype.ext hab))

/-- Sadhu §6, case split: `s ≤ 18` (small cases), and for `s ≥ 19` the near range
(`n ≤ s + 5` and `s + 6 ≤ n < 5s/4`), the bounded range `5s/4 ≤ n ≤ 3s`, the large range
`n ≥ 3s`. -/
theorem crit_of_ranges
    (hS : CritCase fun s _ => 5 ≤ s ∧ s ≤ 18)
    (hT : CritCase fun s n => 19 ≤ s ∧ n ≤ s + 5)
    (hN : CritCase fun s n => 19 ≤ s ∧ s + 6 ≤ n ∧ 4 * n < 5 * s)
    (hB : CritCase fun s n => 19 ≤ s ∧ 5 * s ≤ 4 * n ∧ n ≤ 3 * s)
    (hL : CritCase fun s n => 19 ≤ s ∧ 3 * s ≤ n) :
    CritCase fun s _ => 5 ≤ s := by
  intro W _ H s hH h5
  by_cases h18 : s ≤ 18
  · exact hS W H s hH ⟨h5, h18⟩
  by_cases h1 : Fintype.card W ≤ s + 5
  · exact hT W H s hH ⟨by omega, h1⟩
  by_cases h2 : 4 * Fintype.card W < 5 * s
  · exact hN W H s hH ⟨by omega, by omega, h2⟩
  by_cases h3 : Fintype.card W ≤ 3 * s
  · exact hB W H s hH ⟨by omega, by omega, h3⟩
  · exact hL W H s hH ⟨by omega, by omega⟩

/-! ## Inputs: proved ones (as `Prop`s, discharged below) and open ones (hypotheses) -/

/-- BK Theorem 4(a) (Büngener–Kaufmann, JGAA 29(3) 2025): `cr ≥ 37/9 m − 155/9 (n−2)`.
**Open** (k-planar density/structure theory). -/
def BK4aHyp : Prop :=
  ∀ (W : Type) [Fintype W], 3 ≤ Fintype.card W → ∀ (H : SimpleGraph W) [Fintype H.edgeSet],
    (37 / 9 : ℝ) * H.edgeFinset.card - 155 / 9 * ((Fintype.card W : ℝ) - 2) ≤ CrossingNumber H

/-- Ackerman (CGTA 2019; Büngener arXiv:2509.20999): a 4-planar good drawing has at most
`6(n−2)` edges. **Open.** -/
def AckermanHyp : Prop := ∀ (W : Type) [Fintype W], OMA.AlbertsonFoundations.KPlanar.KPlanarDensity W 4 6

/-- BK Theorem 4(b): `cr ≥ 5m − 203/9 (n−2)`. Derived from 4(a) and Ackerman (`bk4b`). -/
def BK4bHyp : Prop :=
  ∀ (W : Type) [Fintype W], 3 ≤ Fintype.card W → ∀ (G : SimpleGraph W) [Fintype G.edgeSet],
    (5 : ℝ) * G.edgeFinset.card - 203 / 9 * ((Fintype.card W : ℝ) - 2) ≤ CrossingNumber G

theorem bk4b (h4a : BK4aHyp) (hack : AckermanHyp) : BK4bHyp := fun W _ hn G _ =>
  OMA.AlbertsonFoundations.KPlanar.bk4b_of hn (fun H _ => h4a W hn H) (hack W) G

/-- Zarankiewicz/Harary–Hill number `Z(r) = ¼⌊r/2⌋⌊(r−1)/2⌋⌊(r−2)/2⌋⌊(r−3)/2⌋`. -/
def Zr (r : ℕ) : ℕ := (r / 2) * ((r - 1) / 2) * ((r - 2) / 2) * ((r - 3) / 2) / 4

/-- Harary–Hill upper bound: a drawing of `K_r` with `Z(r)` crossings. **Open.** -/
def HararyHillHyp : Prop := ∀ r : ℕ, crossingNumber (⊤ : SimpleGraph (Fin r)) ≤ (Zr r : ℕ∞)

/-- Kleitman's theorem for every finite type (**proved**: `AlbertsonK.kleitmanHyp`). -/
def KleitmanAll : Prop := ∀ (W : Type) [Fintype W], OMA.AlbertsonFoundations.Sampling.KleitmanHyp W

open Classical in
/-- Sadhu's Lemma 4.4, smoothing (**proved**: `AlbertsonK.smoothing`). -/
def SmoothingAll : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W) (r c b : ℕ), 3 ≤ r →
    SmoothingHyp G r c b (fun H => CrossingNumber H) (CrossingNumber (⊤ : SimpleGraph (Fin r)))

/-- Bounded-range certificate, Kostochka–Stiebitz-free (**proved**: `AlbertsonCert`). -/
def BoundedCert : Prop :=
  ∀ ρ β x : ℝ, 5 / 4 ≤ ρ → ρ ≤ 3 → 0 ≤ β → β ≤ 1 → 0 ≤ x → x ≤ 1 / 19 →
    ∃ L ∈ AlbertsonCert.noKSLeaves, AlbertsonCert.GallaiOK L.1 L.2.tag ∧
      AlbertsonCert.PointCert 203 9 L ρ β x

/-- Near-range residual certificate `J > 0` (**proved**). -/
def NearCert : Prop :=
  ∀ ρ x : ℝ, 6 / 5 ≤ ρ → ρ ≤ 5 / 4 → 1 / 45 ≤ x → x ≤ 1 / 25 → 0 < AlbertsonCert.nearPoly ρ x

/-- Large-range certificate `H > 0` (**proved**). -/
def LargeCert : Prop :=
  ∀ y x θ : ℝ, 0 ≤ y → y ≤ 1 / 3 → 0 ≤ x → x ≤ 1 / 19 → 0 ≤ θ → θ ≤ 1 →
    0 < AlbertsonCert.largePoly 203 9 y x θ

theorem kleitmanAll : KleitmanAll := fun W _ => AlbertsonK.kleitmanHyp W
theorem smoothingAll : SmoothingAll := fun W _ _ G r c b hr => AlbertsonK.smoothing G c b hr
theorem boundedCert : BoundedCert := fun ρ β x h1 h2 h3 h4 h5 h6 =>
  AlbertsonCert.bounded_range_certificate_noKS ρ β x h1 h2 h3 h4 h5 h6
theorem nearCert : NearCert := fun ρ x h1 h2 h3 h4 => AlbertsonCert.near_range_certificate ρ x h1 h2 h3 h4
theorem largeCert : LargeCert := fun y x θ h1 h2 h3 h4 h5 h6 =>
  AlbertsonCert.large_range_certificate y x θ h1 h2 h3 h4 h5 h6

/-! ## Open inputs for the ranges (named hypotheses) -/

/-- **Module 9 (small cases)**: Albertson for `5 ≤ s ≤ 18` (Ackerman 2019 §3.1, via 4CT,
Oporowski–Zhao, Albertson–Cranston–Fox, Barát–Tóth). `s ≤ 4` is proved above. -/
def SmallCasesHyp : Prop := CritCase fun s _ => 5 ≤ s ∧ s ≤ 18

/-- **Near range, excess `c ≤ 5`** (Sadhu L2.6: Barát–Tóth Cor. 11 / Luiz–Richter Thm 1
give a subdivision of `K_s` when `n ≤ s + 5`, `s ≥ 7`; plus `cr(TK_s) ≥ cr(K_s)`). -/
def SmallExcessHyp : Prop := CritCase fun s n => 19 ≤ s ∧ n ≤ s + 5

/-- **Near range glue, `c ≥ 6`** (Sadhu Prop. 4.4: Gallai join, reserved routing
`AlbertsonComb.reserved_routing`, smoothing, `cr_superadd`, Lemma 2.7 via Kleitman,
`W(r,c) ≥ Λ(r,c)` arithmetic, 19 residual pairs by sampling + `J`). -/
def NearGlue : Prop :=
  KleitmanAll → SmoothingAll → BK4bHyp → NearCert →
    CritCase fun s n => 19 ≤ s ∧ s + 6 ≤ n ∧ 4 * n < 5 * s

/-- **Bounded range glue** (Sadhu Prop. 5.2 + Lemma 5.1 + module 7 translation: at the graph
point `(n/s, ω/s, 1/s)` the certified test polynomial's positivity contradicts
`cr(H) ≤ Z(s) − 1`, using BK, sampling (L2.3), (2.5) `C_w` via Kleitman, and Theorem 3.4). -/
def BoundedGlue : Prop :=
  KleitmanAll → BK4bHyp → HararyHillHyp → BoundedCert →
    CritCase fun s n => 19 ≤ s ∧ 5 * s ≤ 4 * n ∧ n ≤ 3 * s

/-- **Large range glue** (Sadhu Prop. 5.3: sample of size `⌈12n/s⌉`, minimum-degree edge
bound, unrounded BK, certificate `H`). -/
def LargeGlue : Prop :=
  BK4bHyp → HararyHillHyp → LargeCert → CritCase fun s n => 19 ≤ s ∧ 3 * s ≤ n

/-! ## The assembled theorem -/

/-- **Albertson's conjecture**, the genuine statement, from the open inputs only.
Proved inputs (Kleitman, smoothing, certificates, critical subgraphs, monotonicity,
`cr(K₄) = 0`, BK 4(b) from 4(a) + Ackerman) are discharged inside. -/
theorem albertson_of
    (hSmall : SmallCasesHyp) (h4a : BK4aHyp) (hack : AckermanHyp) (hHH : HararyHillHyp)
    (hTK : SmallExcessHyp) (hN : NearGlue) (hB : BoundedGlue) (hL : LargeGlue) :
    AlbertsonStatement :=
  of_critical <| crit_of_ranges hSmall hTK
    (hN kleitmanAll smoothingAll (bk4b h4a hack) nearCert)
    (hB kleitmanAll (bk4b h4a hack) hHH boundedCert)
    (hL (bk4b h4a hack) hHH largeCert)

/-- The same theorem with the type of `main` written out exactly as in the PR #58236 file. -/
theorem main_of
    (hSmall : SmallCasesHyp) (h4a : BK4aHyp) (hack : AckermanHyp) (hHH : HararyHillHyp)
    (hTK : SmallExcessHyp) (hN : NearGlue) (hB : BoundedGlue) (hL : LargeGlue) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (t : ℕ),
      (t : ℕ∞) ≤ G.chromaticNumber →
        crossingNumber (⊤ : SimpleGraph (Fin t)) ≤ crossingNumber G :=
  albertson_of hSmall h4a hack hHH hTK hN hB hL

end AlbertsonA

#print axioms AlbertsonA.of_critical
#print axioms AlbertsonA.albertson_of
#print axioms AlbertsonA.main_of
