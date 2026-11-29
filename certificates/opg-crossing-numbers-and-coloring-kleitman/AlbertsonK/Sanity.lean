/-
# Sanity instance for `LocalSmoothing`

The trivial weak immersion of `K_r` in itself (route `s(a,b) ↦ [min a b, max a b]`) has
`pathGraph = ⊤` and smoothing cost `0`, so `localSmoothing` specialises to the tight statement
"every ordinary drawing of `K_r` yields one with no more crossings". This shows the hypotheses of
`LocalSmoothing` are satisfiable and the bound is not vacuous.
-/
import AlbertsonK.Module6

open Finset Classical AlbertsonComb

namespace AlbertsonK

variable (r : ℕ)

/-- Sorted two-vertex route. -/
def triv : Sym2 (Fin r) → List (Fin r) :=
  Sym2.lift ⟨fun a b => [min a b, max a b], fun a b => by simp [min_comm, max_comm]⟩

lemma triv_mk (a b : Fin r) : triv r s(a, b) = [min a b, max a b] := rfl

/-- The trivial weak immersion of `K_r` in `K_r`. -/
def trivImm : WeakImm (⊤ : SimpleGraph (Fin r)) r where
  br := univ
  route := triv r
  card_br := by simp
  ends_ok := by
    intro u _ v _ huv
    rw [triv_mk]
    rcases le_total u v with h | h
    · left; simp [min_eq_left h, max_eq_right h]
    · right; simp [min_eq_right h, max_eq_left h]
  walk := by
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      rw [mem_pairs_mk] at he
      rw [triv_mk]
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true,
        SimpleGraph.top_adj]
      intro h
      rcases le_total a b with h' | h'
      · rw [min_eq_left h', max_eq_right h'] at h; exact he.2.2 h
      · rw [min_eq_right h', max_eq_left h'] at h; exact he.2.2 h.symm
  nodup := by
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      rw [mem_pairs_mk] at he
      rw [triv_mk]
      simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      intro h
      rcases le_total a b with h' | h'
      · rw [min_eq_left h', max_eq_right h'] at h; exact he.2.2 h
      · rw [min_eq_right h', max_eq_left h'] at h; exact he.2.2 h.symm
  edge_disj := by
    intro e₁ _ e₂ _ hne s hs1 hs2
    induction e₁ using Sym2.ind with
    | h a b =>
    induction e₂ using Sym2.ind with
    | h c d =>
      rw [triv_mk] at hs1 hs2
      simp only [ledges, List.mem_singleton] at hs1 hs2
      apply hne
      have e1 : s(min a b, max a b) = s(a, b) := by
        rcases le_total a b with h | h
        · simp [min_eq_left h, max_eq_right h]
        · simp [min_eq_right h, max_eq_left h, Sym2.eq_swap]
      have e2 : s(min c d, max c d) = s(c, d) := by
        rcases le_total c d with h | h
        · simp [min_eq_left h, max_eq_right h]
        · simp [min_eq_right h, max_eq_left h, Sym2.eq_swap]
      rw [← e1, ← e2, ← hs1, ← hs2]

lemma trivImm_passes (x : Fin r) : passes (trivImm r).br (trivImm r).route x = 0 := by
  rw [passes, card_eq_zero, filter_eq_empty_iff]
  intro e _
  induction e using Sym2.ind with
  | h a b => simp [trivImm, triv_mk, AlbertsonComb.inner]

lemma trivImm_cost : cost (trivImm r).br (trivImm r).route r = 0 := by
  simp [cost, trivImm_passes]

/-- **Sanity instance.** `LocalSmoothing` applied to the trivial immersion. -/
theorem sanity (D : OrdinaryPolygonalDrawing (trivImm r).pathGraph) :
    ∃ D' : OrdinaryPolygonalDrawing (⊤ : SimpleGraph (Fin r)),
      D'.crossingSet.card ≤ D.crossingSet.card := by
  obtain ⟨D', h⟩ := localSmoothing (⊤ : SimpleGraph (Fin r)) r (trivImm r) D
  exact ⟨D', by rw [trivImm_cost] at h; simpa using h⟩

end AlbertsonK

#print axioms AlbertsonK.sanity
