import Albertson.AckStep6

/-!
# Ackerman's Proposition 2.14 and receiving lemmas for Step 6

`P'(f)` (`Pv`) is the set of crossing corners of the face `f` at which the opposite face is a
negative `0`-pentagon.  Each face of `P(f)` (`Pset`) is the opposite face at some corner of
`P'(f)`, so `|P(f)| ≤ |P'(f)|` (`pset_card_le`).  With `ch5_gen` this gives the lower bound on the
share of a face (`share_ge`), and **Proposition 2.14** (`p214`): a face with `|f| ≥ 4` and at least
two real corners gives every face of `P(f)` at least `1/3` (scaled: `1`).

`recv_one`/`recv_two`: what a negative `0`-pentagon receives in Step 6 is at least the share of
one, or the sum of the shares of two distinct, giving faces.  These are the bookkeeping steps of
Ackerman's Lemmas 2.19–2.27.

Credit: Ackerman, Comput. Geom. 85 (2019), arXiv:1509.01932, Proposition 2.14.
-/

set_option linter.unusedSectionVars false

open Finset Classical Equiv
noncomputable section

universe u

namespace OMA.AlbertsonFoundations.Maps.PMap

open Discharge2

variable {M : PMap.{u}}

lemma fs_congr {a b : M.D} (h : M.succ.SameCycle a b) : M.fs a = M.fs b := by
  unfold fs; rw [orbitF_eq _ ((mem_orbitF _).mpr h)]

lemma fr_congr {a b : M.D} (h : M.succ.SameCycle a b) : M.fr a = M.fr b := by
  unfold fr; rw [orbitF_eq _ ((mem_orbitF _).mpr h)]

lemma ch5_congr {a b : M.D} (h : M.succ.SameCycle a b) : M.ch5 a = M.ch5 b :=
  (ch5_orbit ((mem_orbitF _).mpr h)).symm

lemma negP_congr {a b : M.D} (h : M.succ.SameCycle a b) : M.NegP a ↔ M.NegP b := by
  unfold NegP Pent0; rw [fs_congr h, fr_congr h, ch5_congr h]

variable (M) in
/-- `P'(f)`: crossing corners of the face of `g` opposite a negative `0`-pentagon. -/
def Pv (g : M.D) : Finset M.D :=
  (orbitF M.succ g).filter fun x => ¬ M.real (M.tail x) ∧ M.NegP (M.rot (M.rot x))

lemma pset_sub (g : M.D) :
    M.Pset g ⊆ (M.Pv g).image fun x => M.frep (M.rot (M.rot x)) := by
  intro r hr
  simp only [Pset, mem_filter, mem_univ, true_and] at hr
  obtain ⟨hrep, hneg, x, hx, hxr, hrx⟩ := hr
  rw [mem_image]
  refine ⟨x, ?_, ?_⟩
  · simp only [Pv, mem_filter]
    exact ⟨(mem_orbitF _).mpr hx, hxr, (negP_congr hrx).mp hneg⟩
  · rw [← frep_eq hrx, hrep]

/-- `|P(f)| ≤ |P'(f)|`. -/
lemma pset_card_le (g : M.D) : (M.Pset g).card ≤ (M.Pv g).card :=
  (card_le_card (pset_sub g)).trans card_image_le

/-- `P'(f)` contains only crossing corners. -/
lemma pv_card_le (g : M.D) : (M.Pv g).card + M.fr g ≤ M.fs g := by
  unfold Pv fr fs
  have h1 : ((orbitF M.succ g).filter fun x => ¬ M.real (M.tail x) ∧
      M.NegP (M.rot (M.rot x))).card ≤
      ((orbitF M.succ g).filter fun x => ¬ M.real (M.tail x)).card :=
    card_le_card (monotone_filter_right _ fun x _ h => h.1)
  have h2 := card_filter_add_card_filter_not (s := orbitF M.succ g)
    (fun x => M.real (M.tail x))
  omega

/-- **Share bound**: a face with `ch₅ ≥ 0` gives each face of `P(f)` at least
`(2|f| + 3|V(f)| − 12) / |P'(f)|` (scaled by `3`). -/
theorem share_ge {k : ℕ} (hl : M.Local k) (hnp : M.NoParX) (hF3 : M.Faces3) {g : M.D}
    (h0 : 0 ≤ M.ch5 g) (hP : 0 < (M.Pset g).card) :
    (2 * (M.fs g : ℚ) + 3 * M.fr g - 12) / (M.Pv g).card ≤ M.ch5 g / (M.Pset g).card := by
  have hg := ch5_gen hl hnp hF3 g
  have hc : ((M.Pset g).card : ℚ) ≤ (M.Pv g).card := by exact_mod_cast pset_card_le g
  have hp : (0 : ℚ) < (M.Pset g).card := by exact_mod_cast hP
  have hp' : (0 : ℚ) < (M.Pv g).card := lt_of_lt_of_le hp hc
  by_cases hN : 0 ≤ 2 * (M.fs g : ℚ) + 3 * M.fr g - 12
  · calc (2 * (M.fs g : ℚ) + 3 * M.fr g - 12) / (M.Pv g).card
        ≤ (2 * (M.fs g : ℚ) + 3 * M.fr g - 12) / (M.Pset g).card :=
          div_le_div_of_nonneg_left hN hp hc
      _ ≤ M.ch5 g / (M.Pset g).card := div_le_div_of_nonneg_right hg hp.le
  · push Not at hN
    exact (div_neg_of_neg_of_pos hN hp').le.trans (div_nonneg h0 hp.le)

/-- **Proposition 2.14** (Ackerman), case `|V(f)| ≥ 2`: a face with `|f| ≥ 4` and at least two
real corners gives each face of `P(f)` at least `1/3` in Step 6 (scaled by `3`: at least `1`). -/
theorem p214 {k : ℕ} (hl : M.Local k) (hnp : M.NoParX) (hF3 : M.Faces3) {g : M.D}
    (hV : 2 ≤ M.fr g) (hf : 4 ≤ M.fs g) (hP : 0 < (M.Pset g).card) :
    1 ≤ M.ch5 g / (M.Pset g).card := by
  have hg := ch5_gen hl hnp hF3 g
  have hc := pset_card_le g
  have hv := pv_card_le g
  have hc' : ((M.Pset g).card : ℚ) + 2 ≤ M.fs g := by
    have : (M.Pset g).card + 2 ≤ M.fs g := by omega
    exact_mod_cast this
  have hV' : (2 : ℚ) ≤ M.fr g := by exact_mod_cast hV
  have hf' : (4 : ℚ) ≤ M.fs g := by exact_mod_cast hf
  have hp : (0 : ℚ) < (M.Pset g).card := by exact_mod_cast hP
  rw [le_div_iff₀ hp]
  linarith

/-- **Proposition 2.14**, general form: `|P(f)| ≤ |f| − |V(f)|`, so the share is at least
`(2|f| + 3|V(f)| − 12) / (|f| − |V(f)|)` (scaled by `3`). -/
theorem p214_gen {k : ℕ} (hl : M.Local k) (hnp : M.NoParX) (hF3 : M.Faces3) {g : M.D}
    (h0 : 0 ≤ M.ch5 g) (hP : 0 < (M.Pset g).card) :
    (2 * (M.fs g : ℚ) + 3 * M.fr g - 12) / ((M.fs g : ℚ) - M.fr g) ≤
      M.ch5 g / (M.Pset g).card := by
  have hg := ch5_gen hl hnp hF3 g
  have hc := pset_card_le g
  have hv := pv_card_le g
  have hc' : ((M.Pset g).card : ℚ) ≤ (M.fs g : ℚ) - M.fr g := by
    have : (M.Pset g).card + M.fr g ≤ M.fs g := by omega
    have : ((M.Pset g).card : ℚ) + M.fr g ≤ M.fs g := by exact_mod_cast this
    linarith
  have hp : (0 : ℚ) < (M.Pset g).card := by exact_mod_cast hP
  have hp' : (0 : ℚ) < (M.fs g : ℚ) - M.fr g := lt_of_lt_of_le hp hc'
  by_cases hN : 0 ≤ 2 * (M.fs g : ℚ) + 3 * M.fr g - 12
  · calc (2 * (M.fs g : ℚ) + 3 * M.fr g - 12) / ((M.fs g : ℚ) - M.fr g)
        ≤ (2 * (M.fs g : ℚ) + 3 * M.fr g - 12) / (M.Pset g).card :=
          div_le_div_of_nonneg_left hN hp hc'
      _ ≤ M.ch5 g / (M.Pset g).card := div_le_div_of_nonneg_right hg hp.le
  · push Not at hN
    exact (div_neg_of_neg_of_pos hN hp').le.trans (div_nonneg h0 hp.le)

/-! ## Receiving in Step 6 -/

variable (M) in
/-- The share the face of `g` gives the face of `r` in Step 6 (scaled by `3`; counted once per
face, at its canonical dart). -/
def term6 (r g : M.D) : ℚ :=
  if M.frep g = g ∧ 0 ≤ M.ch5 g ∧ M.frep r ∈ M.Pset g then M.ch5 g / (M.Pset g).card else 0

variable (M) in
/-- What the face of `r` receives in Step 6 (scaled by `3`), as in `Pent6`. -/
def recv6 (r : M.D) : ℚ := ∑ g, M.term6 r g

lemma term6_nonneg (r g : M.D) : 0 ≤ M.term6 r g := by
  unfold term6
  split_ifs with h
  · exact div_nonneg h.2.1 (Nat.cast_nonneg _)
  · exact le_refl _

lemma recv6_nonneg (r : M.D) : 0 ≤ M.recv6 r :=
  Finset.sum_nonneg fun g _ => term6_nonneg r g

lemma frep_frep (g : M.D) : M.frep (M.frep g) = M.frep g := frep_eq (frep_same g)

lemma recv6_term_eq {r g : M.D} (h0 : 0 ≤ M.ch5 g) (hm : M.frep r ∈ M.Pset g) :
    M.term6 r (M.frep g) = M.ch5 g / (M.Pset g).card := by
  have e1 : M.ch5 (M.frep g) = M.ch5 g := ch5_congr (frep_same g)
  have e2 : M.Pset (M.frep g) = M.Pset g := pset_congr (frep_same g)
  unfold term6
  rw [if_pos ⟨frep_frep g, by rw [e1]; exact h0, by rw [e2]; exact hm⟩, e1, e2]

/-- A negative `0`-pentagon receives at least the share of each giving face. -/
lemma recv_one {r g : M.D} (h0 : 0 ≤ M.ch5 g) (hm : M.frep r ∈ M.Pset g) :
    M.ch5 g / (M.Pset g).card ≤ M.recv6 r := by
  unfold recv6
  rw [← recv6_term_eq h0 hm]
  exact Finset.single_le_sum (fun g _ => term6_nonneg r g) (mem_univ _)

/-- A negative `0`-pentagon receives at least the shares of two distinct giving faces. -/
lemma recv_two {r g₁ g₂ : M.D} (hne : ¬ M.succ.SameCycle g₁ g₂)
    (h₁ : 0 ≤ M.ch5 g₁) (hm₁ : M.frep r ∈ M.Pset g₁)
    (h₂ : 0 ≤ M.ch5 g₂) (hm₂ : M.frep r ∈ M.Pset g₂) :
    M.ch5 g₁ / (M.Pset g₁).card + M.ch5 g₂ / (M.Pset g₂).card ≤ M.recv6 r := by
  have hne' : M.frep g₁ ≠ M.frep g₂ := by
    intro h; apply hne
    exact ((frep_same g₁).symm.trans (h ▸ frep_same g₂))
  unfold recv6
  rw [← recv6_term_eq h₁ hm₁, ← recv6_term_eq h₂ hm₂, ← sum_pair hne']
  exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun g _ _ => term6_nonneg r g)

/-- `Pent6` in terms of `recv6`. -/
lemma pent6_iff : M.Pent6 ↔ ∀ r, M.NegP r → 0 ≤ M.ch5 r + M.recv6 r := Iff.rfl

/-- A face is in `P(g)` as soon as it is a negative `0`-pentagon opposite `g` at a crossing
corner. -/
lemma mem_pset_of {g x : M.D} (hx : M.succ.SameCycle g x) (hxr : ¬ M.real (M.tail x))
    (hneg : M.NegP (M.rot (M.rot x))) : M.frep (M.rot (M.rot x)) ∈ M.Pset g := by
  simp only [Pset, mem_filter, mem_univ, true_and]
  refine ⟨frep_frep _, (negP_congr (frep_same _)).mpr hneg, x, hx, hxr, ?_⟩
  exact frep_same _

end OMA.AlbertsonFoundations.Maps.PMap

#print axioms OMA.AlbertsonFoundations.Maps.PMap.p214
#print axioms OMA.AlbertsonFoundations.Maps.PMap.p214_gen
#print axioms OMA.AlbertsonFoundations.Maps.PMap.recv_two
