/-
# Descent, part 1: Sadhu, Lemma 3.1 (deletion bounds)

`H` with minimum degree `≥ s`, `S` an independent triple, `T` a vertex set disjoint from `S`
carrying a subgraph with `m_J` edges, `|V| = 3 + e + |T|`. Then
`2(m(H) - m_J) ≥ 6s + e(2s - e - 5)` and `2(m(H) - m_J) ≥ 6s + (s - 3)e`.
-/
import AlbertsonComb.E6

open Finset

set_option linter.unusedSectionVars false

namespace AlbertsonComb

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

/-- Double counting of the edges between two vertex sets. -/
lemma sum_cross (A B : Finset V) :
    ∑ v ∈ A, #(B.filter (H.Adj v)) = ∑ u ∈ B, #(A.filter (H.Adj u)) := by
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp [H.adj_comm]

lemma degree_split (T : Finset V) (v : V) :
    H.degree v = #(T.filter (H.Adj v)) + #(Tᶜ.filter (H.Adj v)) := by
  rw [← H.card_neighborFinset_eq_degree, H.neighborFinset_eq_filter,
    ← card_filter_add_card_filter_not (s := univ.filter (H.Adj v)) (fun x => x ∈ T)]
  congr 2 <;> ext x <;> simp [and_comm]

/-- **Sadhu, Lemma 3.1 (deletion bounds).** -/
theorem deletion_bounds {s : ℕ} (hδ : ∀ v, s ≤ H.degree v) (S T : Finset V) (hS3 : #S = 3)
    (hSind : ∀ x ∈ S, ∀ y ∈ S, ¬ H.Adj x y) (hST : Disjoint S T) (mJ : ℕ)
    (hmJ : 2 * mJ ≤ ∑ v ∈ T, #(T.filter (H.Adj v))) :
    6 * (s : ℤ) + ((Fintype.card V - 3 - #T : ℕ) : ℤ) *
        (2 * s - ((Fintype.card V - 3 - #T : ℕ) : ℤ) - 5) ≤ 2 * (#H.edgeFinset - (mJ : ℤ)) ∧
    6 * (s : ℤ) + ((s : ℤ) - 3) * ((Fintype.card V - 3 - #T : ℕ) : ℤ) ≤
        2 * (#H.edgeFinset - (mJ : ℤ)) := by
  set U := Tᶜ with hU
  have hSU : S ⊆ U := fun x hx => mem_compl.mpr (disjoint_left.mp hST hx)
  have hUc : #U = Fintype.card V - #T := card_compl T
  have hTle : #T + 3 ≤ Fintype.card V := by
    have := card_le_card hSU; have := card_le_univ T; omega
  set e := Fintype.card V - 3 - #T with he
  have hUe : #U = 3 + e := by omega
  -- degree sum
  have h2m : 2 * #H.edgeFinset = ∑ v ∈ U, H.degree v + ∑ v ∈ T, H.degree v := by
    rw [← H.sum_degrees_eq_twice_card_edges, hU, add_comm, sum_add_sum_compl]
  have hT : ∑ v ∈ T, H.degree v = ∑ v ∈ T, #(T.filter (H.Adj v)) + ∑ u ∈ U, #(T.filter (H.Adj u)) := by
    rw [← sum_cross T U, ← sum_add_distrib]; exact sum_congr rfl fun v _ => degree_split T v
  have hUd : ∑ v ∈ U, H.degree v = ∑ u ∈ U, #(U.filter (H.Adj u)) + ∑ u ∈ U, #(T.filter (H.Adj u)) := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun v _ => ?_
    rw [degree_split T v, add_comm]
  have hdeg : s * (3 + e) ≤ ∑ v ∈ U, H.degree v := by
    rw [← hUe, mul_comm, ← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ fun v _ => hδ v
  -- inside-`U` bound
  have hS_in : ∀ u ∈ S, #(U.filter (H.Adj u)) ≤ e := by
    intro u hu
    calc #(U.filter (H.Adj u)) ≤ #(U \ S) := card_le_card fun x hx => by
            rw [mem_filter] at hx; exact mem_sdiff.mpr ⟨hx.1, fun h => hSind u hu x h hx.2⟩
      _ = e := by rw [card_sdiff_of_subset hSU]; omega
  have hA : ∑ u ∈ U, #(U.filter (H.Adj u)) ≤ 3 * e + e * (e + 2) := by
    rw [← sum_sdiff hSU]
    have h1 : ∑ u ∈ U \ S, #(U.filter (H.Adj u)) ≤ #(U \ S) * (e + 2) := by
      refine (sum_le_card_nsmul (U \ S) (fun u => #(U.filter (H.Adj u))) (e + 2)
        fun u hu => ?_).trans (by rw [smul_eq_mul])
      calc #(U.filter (H.Adj u)) ≤ #(U.erase u) := card_le_card fun x hx => by
              rw [mem_filter] at hx; exact mem_erase.mpr ⟨fun h => H.irrefl (h ▸ hx.2), hx.1⟩
        _ = e + 2 := by rw [card_erase_of_mem (mem_sdiff.mp hu).1]; omega
    have h2 : ∑ u ∈ S, #(U.filter (H.Adj u)) ≤ #S * e := by
      exact (sum_le_card_nsmul S (fun u => #(U.filter (H.Adj u))) e hS_in).trans (by rw [smul_eq_mul])
    rw [card_sdiff_of_subset hSU, hUe, hS3] at h1; rw [hS3] at h2
    have : 3 + e - 3 = e := by omega
    rw [this] at h1; omega
  -- cross bound
  have hB : 3 * s ≤ ∑ u ∈ U, #(T.filter (H.Adj u)) + 3 * e := by
    have h1 : ∑ u ∈ S, #(T.filter (H.Adj u)) ≤ ∑ u ∈ U, #(T.filter (H.Adj u)) :=
      sum_le_sum_of_subset hSU
    have h2 : #S • s ≤ ∑ u ∈ S, (#(T.filter (H.Adj u)) + e) := by
      refine card_nsmul_le_sum _ _ _ fun u hu => ?_
      have h3 := hδ u; have h4 := hS_in u hu; have h5 := degree_split (H := H) T u
      rw [← hU] at h5; omega
    rw [sum_add_distrib, sum_const, hS3, smul_eq_mul, smul_eq_mul] at h2
    omega
  generalize ∑ u ∈ U, #(U.filter (H.Adj u)) = A at *
  generalize ∑ u ∈ U, #(T.filter (H.Adj u)) = B at *
  generalize ∑ v ∈ T, #(T.filter (H.Adj v)) = C at *
  generalize ∑ v ∈ U, H.degree v = DU at *
  generalize ∑ v ∈ T, H.degree v = DT at *
  generalize #H.edgeFinset = m at *
  clear_value e
  constructor
  · have : 2 * s * (3 + e) + 2 * mJ ≤ 2 * m + 3 * e + e * (e + 2) := by nlinarith
    zify at this; nlinarith
  · have : s * (3 + e) + 3 * s + 2 * mJ ≤ 2 * m + 3 * e := by nlinarith
    zify at this; nlinarith

end AlbertsonComb
