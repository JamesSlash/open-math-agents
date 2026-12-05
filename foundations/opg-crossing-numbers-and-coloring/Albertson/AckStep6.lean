import Albertson.AckQ1

/-!
# Ackerman's Step 6 and the reduction of the density bound to the `0`-pentagon lemmas

Step 6 (Ackerman, Table 1): every face `f` with `ch₅(f) ≥ 0` shares `ch₅(f)` equally among the set
`P(f)` of its vertex-neighbours (faces opposite to `f` at a crossing) that are `0`-pentagons with
negative charge.  Faces with `ch₅ ≥ 0` stay non-negative, and by Proposition 2.13 (`ch5_nonneg`)
only `0`-pentagons can be negative after Step 5.  So the density bound `|E| ≤ 6(n − 2)` follows
once every negative `0`-pentagon `f` satisfies

  `ch₅(f) + Σ_{f' : f ∈ P(f')} ch₅(f') / |P(f')| ≥ 0`,

which is the content of Ackerman's Lemmas 2.19, 2.20, 2.21, 2.26 and 2.27 (with Props. 2.14–2.25).
`Pent6` states this inequality for a map; `dens6_of_pent6` proves the density bound from it.

Credit: Ackerman, Comput. Geom. 85 (2019), arXiv:1509.01932, Step 6 and Section 2.
-/

set_option linter.unusedSectionVars false

open Finset Classical Equiv
noncomputable section

universe u

namespace OMA.AlbertsonFoundations.Maps.PMap

open Discharge2

variable (M : PMap.{u})

/-- No parallel edges at all (crossed or not): distinct owners never join the same two real
vertices.  `G` is a simple graph (Ackerman's lemmas use this, e.g. "two parallel edges between
`A₂` and `A₄`"). -/
def NoPar : Prop :=
  ∀ x y x' y' : M.D, M.real (M.tail x) → M.real (M.tail y) → M.tail x ≠ M.tail y →
    M.tail x' = M.tail x → M.tail y' = M.tail y → M.own y = M.own x → M.own y' = M.own x' →
    M.own x ≠ M.own x' → False

/-- Faces never repeat a vertex (Ackerman, Obs. 2.2: `M(G)` is `2`-connected). -/
def FaceSimple : Prop := ∀ x y : M.D, x ≠ y → M.tail x = M.tail y → ¬ M.succ.SameCycle x y

/-- A canonical dart of the face of `d`. -/
def frep (d : M.D) : M.D := (Quotient.mk (Perm.SameCycle.setoid M.succ) d).out

/-- The faces of `g` and `r` are vertex-neighbours: opposite corners at a crossing. -/
def VN (g r : M.D) : Prop :=
  ∃ x, M.succ.SameCycle g x ∧ ¬ M.real (M.tail x) ∧ M.succ.SameCycle r (M.rot (M.rot x))

/-- A `0`-pentagon with negative charge after Step 5. -/
def NegP (r : M.D) : Prop := M.Pent0 r ∧ M.ch5 r < 0

/-- `P(f)` for the face of `g`, as canonical darts. -/
def Pset (g : M.D) : Finset M.D := univ.filter fun r => M.frep r = r ∧ M.NegP r ∧ M.VN g r

/-- Step 6 as a flow (`fch` scales by `3`): the face of `g` sends `ch₅/|P|` to each face in `P`. -/
def fl6 (r g : M.D) : ℚ :=
  if M.frep g = g ∧ 0 ≤ M.ch5 g ∧ r ∈ M.Pset g then M.ch5 g / (3 * (M.Pset g).card) else 0

/-- Steps 1–6. -/
def fl16 (r g : M.D) : ℚ := M.fl1345 r g + M.fl6 r g

/-- Charge after Step 6 (scaled by `3`). -/
def ch6 (d : M.D) : ℚ := M.fch M.fl16 d

/-- **The `0`-pentagon inequality** (Ackerman, Lemmas 2.19–2.27): every negative `0`-pentagon
is made non-negative by its share of Step 6. -/
def Pent6 : Prop :=
  ∀ r, M.NegP r → 0 ≤ M.ch5 r + ∑ g, (if M.frep g = g ∧ 0 ≤ M.ch5 g ∧ M.frep r ∈ M.Pset g then
    M.ch5 g / (M.Pset g).card else 0)

variable {M}

lemma frep_same (d : M.D) : M.succ.SameCycle (M.frep d) d :=
  Quotient.mk_out (s := Perm.SameCycle.setoid M.succ) d

lemma frep_eq {x y : M.D} (h : M.succ.SameCycle x y) : M.frep x = M.frep y := by
  unfold frep
  congr 1
  exact Quotient.sound h

lemma frep_mem (d : M.D) : M.frep d ∈ orbitF M.succ d := (mem_orbitF _).mpr (frep_same d).symm

lemma vn_congr {g g' r : M.D} (h : M.succ.SameCycle g g') : M.VN g r ↔ M.VN g' r :=
  ⟨fun ⟨x, hx, h1, h2⟩ => ⟨x, h.symm.trans hx, h1, h2⟩,
    fun ⟨x, hx, h1, h2⟩ => ⟨x, h.trans hx, h1, h2⟩⟩

lemma pset_congr {g g' : M.D} (h : M.succ.SameCycle g g') : M.Pset g = M.Pset g' := by
  unfold Pset; ext r; simp only [mem_filter, mem_univ, true_and, vn_congr h]

lemma fch_add (fl fl' : M.D → M.D → ℚ) (d : M.D) :
    M.fch (fun r g => fl r g + fl' r g) d = M.fch fl d -
      3 * ∑ x ∈ orbitF M.succ d, ∑ r, fl' r x + 3 * ∑ x ∈ orbitF M.succ d, ∑ g, fl' x g := by
  unfold fch
  simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_sub_distrib, mul_add]
  ring

lemma fl6_nonneg (r g : M.D) : 0 ≤ M.fl6 r g := by
  unfold fl6; split_ifs with h
  · exact div_nonneg h.2.1 (by positivity)
  · exact le_refl _

/-- Only the canonical dart of a face gives in Step 6. -/
lemma out6_eq (d : M.D) :
    ∑ x ∈ orbitF M.succ d, ∑ r, M.fl6 r x = ∑ r, M.fl6 r (M.frep d) := by
  rw [Finset.sum_eq_single_of_mem (M.frep d) (frep_mem d)]
  intro x hx hne
  apply Finset.sum_eq_zero; intro r _
  unfold fl6; rw [if_neg]; rintro ⟨hr, -⟩
  apply hne
  rw [← hr]; exact frep_eq ((mem_orbitF _).mp hx).symm

/-- Only the canonical dart of a face receives in Step 6. -/
lemma in6_eq (d : M.D) :
    ∑ x ∈ orbitF M.succ d, ∑ g, M.fl6 x g = ∑ g, M.fl6 (M.frep d) g := by
  rw [Finset.sum_eq_single_of_mem (M.frep d) (frep_mem d)]
  intro x hx hne
  apply Finset.sum_eq_zero; intro g _
  unfold fl6; rw [if_neg]; rintro ⟨-, -, hr⟩
  simp only [Pset, mem_filter, mem_univ, true_and] at hr
  apply hne
  rw [← hr.1]; exact frep_eq ((mem_orbitF _).mp hx).symm

lemma out6_le (d : M.D) (h : 0 ≤ M.ch5 d) : 3 * ∑ r, M.fl6 r (M.frep d) ≤ M.ch5 d := by
  have hc : M.ch5 (M.frep d) = M.ch5 d := ch5_orbit (frep_mem d)
  have hr : M.frep (M.frep d) = M.frep d := frep_eq (frep_same d)
  have e : ∑ r, M.fl6 r (M.frep d) =
      ∑ r, (if r ∈ M.Pset (M.frep d) then M.ch5 d / (3 * (M.Pset (M.frep d)).card) else 0) := by
    apply Finset.sum_congr rfl; intro r _
    unfold fl6
    by_cases hm : r ∈ M.Pset (M.frep d)
    · rw [if_pos ⟨hr, by rw [hc]; exact h, hm⟩, if_pos hm, hc]
    · rw [if_neg (fun h' => hm h'.2.2), if_neg hm]
  rw [e, Finset.sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  set n := ((M.Pset (M.frep d)).card : ℚ) with hn
  by_cases h0 : n = 0
  · rw [h0]; simp; exact h
  · have : 3 * (n * (M.ch5 d / (3 * n))) = M.ch5 d := by field_simp
    rw [this]

lemma out6_zero (d : M.D) (h : M.ch5 d < 0) : ∑ r, M.fl6 r (M.frep d) = 0 := by
  apply Finset.sum_eq_zero; intro r _
  unfold fl6; rw [if_neg]; rintro ⟨-, h', -⟩
  rw [ch5_orbit (frep_mem d)] at h'; linarith

lemma in6_val (d : M.D) : 3 * ∑ g, M.fl6 (M.frep d) g = ∑ g, (if M.frep g = g ∧ 0 ≤ M.ch5 g ∧
    M.frep d ∈ M.Pset g then M.ch5 g / (M.Pset g).card else 0) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro g _
  unfold fl6
  split_ifs with h
  · field_simp
  · simp

/-- **Step 6 works**: with Prop. 2.13 and the `0`-pentagon inequality, every face ends
non-negative. -/
theorem ch6_nonneg (hl : M.Local 4) (hnp : M.NoParX) (hF3 : M.Faces3) (hP : M.Pent6) (d : M.D) :
    0 ≤ M.ch6 d := by
  unfold ch6 fl16
  rw [fch_add, out6_eq, in6_eq]
  have hin : 0 ≤ ∑ g, M.fl6 (M.frep d) g := Finset.sum_nonneg fun g _ => fl6_nonneg _ g
  by_cases h : 0 ≤ M.ch5 d
  · have := out6_le d h
    have e5 : M.ch5 d = M.fch M.fl1345 d := rfl
    linarith
  · push Not at h
    rw [out6_zero d h]
    have hp : M.Pent0 d := by
      by_contra hp; exact absurd (ch5_nonneg hl hnp hF3 d hp) (not_le.mpr h)
    have := hP d ⟨hp, h⟩
    rw [← in6_val d] at this
    have e5 : M.ch5 d = M.fch M.fl1345 d := rfl
    linarith

/-- **Ackerman's density bound from the `0`-pentagon inequality.** -/
theorem dens6_of_pent6 (he : M.Euler) (hl : M.Local 4) (hnp : M.NoParX) (hF3 : M.Faces3)
    (hP : M.Pent6) : M.nE ≤ 6 * (M.nR - 2) :=
  M.dens6_of_flow he hl M.fl16 (ch6_nonneg hl hnp hF3 hP)

end OMA.AlbertsonFoundations.Maps.PMap

namespace OMA.AlbertsonFoundations.Maps

/-- **Ackerman's `0`-pentagon lemmas** (Lemmas 2.19, 2.20, 2.21, 2.26, 2.27 of arXiv:1509.01932),
as a hypothesis on plane maps: on every `4`-plane map of a simple graph (no parallel edges)
whose faces are simple and have length `≥ 3`, every negative `0`-pentagon is repaid in Step 6.
(The planarization of every graph in Ackerman's setting has all these properties:
`Ack4.ackCore_of_pent6`.) -/
def AckPent6Hyp : Prop :=
  ∀ M : PMap.{u}, M.Local 4 → M.NoParX → M.NoPar → M.Faces3 → M.Euler → M.FaceSimple → M.Pent6

end OMA.AlbertsonFoundations.Maps

#print axioms OMA.AlbertsonFoundations.Maps.PMap.ch6_nonneg
#print axioms OMA.AlbertsonFoundations.Maps.PMap.dens6_of_pent6
