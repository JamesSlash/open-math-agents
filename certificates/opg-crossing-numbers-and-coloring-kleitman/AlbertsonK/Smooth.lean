/-
# Smoothing (Sadhu, Lemma 4.4) wired to Pegden's `CrossingNumber`

The drawing-side content of Lemma 4.4 is isolated as `LocalSmoothing G r`, a statement about
*arbitrary* weak immersions of `K_r` (edge-disjoint paths `route` between branch vertices):
from any ordinary polygonal drawing of the path union one gets a drawing of `K_r` with at most
`Σ_{x ∉ br} C(f x, 2) + Σ_{p ∈ br} (⌊(r-3)/2⌋ f p + f p (f p + 1)/2)` extra crossings, `f v` being the
number of routes passing internally through `v` (Fox–Pach–Suk, SoCG 2025, proof of Lemma 8: chords
inside vertex discs; bypasses in shrinking discs at internal branch vertices; loop removal).

Everything else is proved here: the passage bounds of `ReservedImmersion` give
`4 · cost ≤ (2r+5c-4) ⌊c(c+1)/4⌋` (`cost_le`), hence `LocalSmoothing → SmoothingHyp` with
`crV = CrossingNumber`, `crK = CrossingNumber K_r` (`smoothingHyp_of_local`).
-/
import AlbertsonComb.Routing7
import Tablet.NoAdjacentMinimalDrawing

open Finset Classical AlbertsonComb

set_option linter.unusedSectionVars false

noncomputable section

namespace AlbertsonK

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A weak immersion of `K_r` in `G` (no reserve, no shape constraints). -/
structure WeakImm (G : SimpleGraph V) (r : ℕ) where
  br : Finset V
  route : Sym2 V → List V
  card_br : #br = r
  ends_ok : ∀ u ∈ br, ∀ v ∈ br, u ≠ v →
    ((route s(u, v)).head? = some u ∧ (route s(u, v)).getLast? = some v) ∨
    ((route s(u, v)).head? = some v ∧ (route s(u, v)).getLast? = some u)
  walk : ∀ e ∈ pairs br, (route e).IsChain G.Adj
  nodup : ∀ e ∈ pairs br, (route e).Nodup
  edge_disj : ∀ e₁ ∈ pairs br, ∀ e₂ ∈ pairs br, e₁ ≠ e₂ →
    ∀ s ∈ ledges (route e₁), s ∉ ledges (route e₂)

/-- Number of routes through `x` internally. -/
def passes (br : Finset V) (route : Sym2 V → List V) (x : V) : ℕ :=
  #((pairs br).filter (fun e => x ∈ inner (route e)))

/-- The local smoothing cost (Sadhu, proof of Lemma 4.4). -/
def cost (br : Finset V) (route : Sym2 V → List V) (r : ℕ) : ℕ :=
  ∑ x ∈ brᶜ, (passes br route x).choose 2 +
    ∑ p ∈ br, ((r - 3) / 2 * passes br route p + passes br route p * (passes br route p + 1) / 2)

/-- The union of the routes. -/
def WeakImm.pathGraph {G : SimpleGraph V} {r : ℕ} (W : WeakImm G r) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {s | ∃ e ∈ pairs W.br, s ∈ ledges (W.route e)}

/-- **The geometric fact (local smoothing), as the only remaining hypothesis.** -/
def LocalSmoothing (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ W : WeakImm G r, ∀ D : OrdinaryPolygonalDrawing W.pathGraph,
    ∃ D' : OrdinaryPolygonalDrawing (⊤ : SimpleGraph (Fin r)),
      D'.crossingSet.card ≤ D.crossingSet.card + cost W.br W.route r

variable {G : SimpleGraph V} {r c b : ℕ}

/-- Forget the reserve. -/
def _root_.AlbertsonComb.ReservedImmersion.toWeak (I : ReservedImmersion G r c b) : WeakImm G r :=
  ⟨I.br, I.route, I.card_br, I.ends_ok, I.walk, I.nodup, I.edge_disj⟩

lemma passes_zero (I : ReservedImmersion G r c b) {p : V} (hp : p ∈ I.br) (hP : p ∉ I.P) :
    passes I.br I.route p = 0 := by
  rw [passes, card_eq_zero, filter_eq_empty_iff]
  intro e he hin
  obtain ⟨h1, h2⟩ := I.inner_ok e he
  by_cases hE : e ∈ G.edgeSet
  · rw [h1 hE] at hin; simp at hin
  · rcases h2 hE with ⟨x, hx, hl⟩ | ⟨x, hx, q, hq, y, hy, hl⟩
    · rw [hl, List.mem_singleton] at hin; exact hx (hin ▸ hp)
    · rw [hl] at hin
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hin
      rcases hin with rfl | rfl | rfl
      · exact hx hp
      · exact hP hq
      · exact hy hp

/-- **The counting half of Lemma 4.4.** -/
theorem cost_le (I : ReservedImmersion G r c b) (hr : 3 ≤ r) :
    4 * cost I.br I.route r ≤ (2 * r + 5 * c - 4) * (c * (c + 1) / 4) := by
  set τ := #((pairs I.br).filter (· ∉ G.edgeSet)) with hτ
  set f := passes I.br I.route with hf
  have hW : 2 * ∑ x ∈ I.brᶜ, (f x).choose 2 ≤ c * (2 * τ) := by
    rw [mul_sum]
    calc ∑ x ∈ I.brᶜ, 2 * (f x).choose 2 ≤ ∑ x ∈ I.brᶜ, c * f x := by
          refine sum_le_sum fun x hx => ?_
          have h1 := I.pass_W x (mem_compl.mp hx)
          have h2 : f x ≤ c + 1 := h1
          rw [Nat.choose_two_right]
          have : 2 * (f x * (f x - 1) / 2) ≤ f x * (f x - 1) := Nat.mul_div_le _ _
          have h3 : f x * (f x - 1) ≤ f x * c := Nat.mul_le_mul_left _ (by omega)
          linarith [mul_comm (f x) c]
      _ = c * ∑ x ∈ I.brᶜ, f x := (mul_sum _ _ _).symm
      _ ≤ c * (2 * τ) := Nat.mul_le_mul_left _ I.sum_W
  have hPp : ∀ p ∈ I.br, 4 * ((r - 3) / 2 * f p + f p * (f p + 1) / 2) ≤ (2 * r + c - 4) * f p := by
    intro p hp
    have h2f : 2 * f p ≤ c := by
      by_cases hPm : p ∈ I.P
      · exact I.pass_P p hPm
      · have : f p = 0 := passes_zero I hp hPm
        rw [this]; omega
    have hq : 2 * ((r - 3) / 2) ≤ r - 3 := Nat.mul_div_le _ _
    have hm : 2 * (f p * (f p + 1) / 2) ≤ f p * (f p + 1) := Nat.mul_div_le _ _
    have e1 : 2 * r + c - 4 = 2 * (r - 3) + c + 2 := by omega
    rw [e1]
    have hA : 2 * ((r - 3) / 2) * f p ≤ (r - 3) * f p := Nat.mul_le_mul_right _ hq
    have hB : 2 * f p * f p ≤ c * f p := Nat.mul_le_mul_right _ h2f
    nlinarith
  have hP : 4 * ∑ p ∈ I.br, ((r - 3) / 2 * f p + f p * (f p + 1) / 2) ≤ (2 * r + c - 4) * τ := by
    rw [mul_sum]
    calc ∑ p ∈ I.br, 4 * ((r - 3) / 2 * f p + f p * (f p + 1) / 2)
        ≤ ∑ p ∈ I.br, (2 * r + c - 4) * f p := sum_le_sum hPp
      _ = (2 * r + c - 4) * ∑ p ∈ I.P, f p := by
          rw [← mul_sum, ← sum_subset I.P_sub fun p hp hn => passes_zero I hp hn]
      _ ≤ (2 * r + c - 4) * τ := Nat.mul_le_mul_left _ I.sum_P
  have hτc : τ ≤ c * (c + 1) / 4 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by
    have := I.ntriv; rw [← hτ] at this; linarith)
  have hcost : 4 * cost I.br I.route r ≤ (2 * r + 5 * c - 4) * τ := by
    unfold cost
    rw [← hf]
    have e2 : 2 * r + 5 * c - 4 = 4 * c + (2 * r + c - 4) := by omega
    rw [e2, add_mul]
    have : 4 * ∑ x ∈ I.brᶜ, (f x).choose 2 ≤ 4 * c * τ := by linarith
    linarith
  exact hcost.trans (Nat.mul_le_mul_left _ hτc)

/-- **Lemma 4.4 from the local smoothing fact.** -/
theorem smoothingHyp_of_local (hL : LocalSmoothing G r) (hr : 3 ≤ r) :
    SmoothingHyp G r c b (fun H => CrossingNumber H) (CrossingNumber (⊤ : SimpleGraph (Fin r))) := by
  intro I
  obtain ⟨D, hD, -⟩ := NoAdjacentMinimalDrawing I.toWeak.pathGraph
  obtain ⟨D', hD'⟩ := hL I.toWeak D
  have h1 : CrossingNumber (⊤ : SimpleGraph (Fin r)) ≤ D'.crossingSet.card := by
    unfold CrossingNumber; exact Nat.sInf_le ⟨D', rfl⟩
  have h2 := cost_le I hr
  have e : I.toWeak.pathGraph = I.pathGraph := rfl
  have h3 : D.crossingSet.card = CrossingNumber I.pathGraph := by
    rw [hD]; rfl
  change 4 * CrossingNumber (⊤ : SimpleGraph (Fin r)) ≤
    4 * CrossingNumber I.pathGraph + (2 * r + 5 * c - 4) * (c * (c + 1) / 4)
  have : cost I.toWeak.br I.toWeak.route r = cost I.br I.route r := rfl
  omega

end AlbertsonK

#print axioms AlbertsonK.cost_le
#print axioms AlbertsonK.smoothingHyp_of_local
