/-
# Near range I: Sadhu, Lemma 4.1 (few missing branch pairs), and factor facts

* `avg_branch`: a graph on `n` vertices with minimum degree `≥ k - 1` and `n ≥ 2k - 1` has a
  `k`-set `U` with at most `(n-k)(n-k+1)/4` non-adjacent pairs (averaging over all `k`-sets,
  as in Sadhu's proof); we count ordered pairs `om`, `2·om(U) ≤ (n-k)(n-k+1)`.
* `factor_ge_three`: a factor of the Gallai decomposition with `≥ 2` vertices has `k_i ≥ 3`.
-/
import AlbertsonComb.Shannon
import AlbertsonComb.Descent3

open Finset

set_option linter.unusedSectionVars false

namespace AlbertsonComb

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Ordered non-adjacent pairs inside `U`. -/
def om (H : SimpleGraph X) [DecidableRel H.Adj] (U : Finset X) : ℕ :=
  #((U ×ˢ U).filter (fun p => p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2))

lemma card_sets_containing {n k : ℕ} (hn : Fintype.card X = n) {a b : X} (hab : a ≠ b) :
    #(((univ : Finset X).powersetCard k).filter (fun U => a ∈ U ∧ b ∈ U)) =
      (n - 2).choose (k - 2) ∨ k < 2 := by
  rcases lt_or_ge k 2 with hk | hk
  · exact Or.inr hk
  left
  have hcard : #((univ : Finset X) \ {a, b}) = n - 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_pair hab, card_univ, hn]
  rw [← hcard, ← card_powersetCard]
  refine card_nbij' (fun U => U \ {a, b}) (fun T => T ∪ {a, b}) ?_ ?_ ?_ ?_
  · intro U hU
    simp only [mem_coe, mem_filter, mem_powersetCard] at hU ⊢
    refine ⟨sdiff_subset_sdiff (subset_univ _) le_rfl, ?_⟩
    rw [card_sdiff_of_subset (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> tauto),
      hU.1.2, card_pair hab]
  · intro T hT
    simp only [mem_coe, mem_powersetCard] at hT
    simp only [mem_coe, mem_filter, mem_powersetCard, mem_union, mem_insert,
      mem_singleton, true_or, or_true, and_true]
    refine ⟨subset_univ _, ?_⟩
    rw [card_union_of_disjoint, hT.2, card_pair hab]
    · omega
    · exact disjoint_left.mpr fun x hx hx' => by
        have := hT.1 hx; simp at this hx'; tauto
  · intro U hU
    simp only [mem_coe, mem_filter, mem_powersetCard] at hU
    simp only [sdiff_union_self_eq_union]
    exact union_eq_left.mpr (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> tauto)
  · intro T hT
    simp only [mem_coe, mem_powersetCard] at hT
    simp only [union_sdiff_right]
    exact sdiff_eq_self_of_disjoint (disjoint_left.mpr fun x hx hx' => by
      have := hT.1 hx; simp at this hx'; tauto)

/-- **Sadhu, Lemma 4.1 (one factor).** -/
theorem avg_branch (H : SimpleGraph X) [DecidableRel H.Adj] {k : ℕ} (hk : 1 ≤ k)
    (hn : 2 * k - 1 ≤ Fintype.card X) (hδ : ∀ a, k - 1 ≤ H.degree a) :
    ∃ U : Finset X, #U = k ∧
      2 * om H U ≤ (Fintype.card X - k) * (Fintype.card X - k + 1) := by
  set n := Fintype.card X with hndef
  have hkn : k ≤ n := by omega
  rcases eq_or_lt_of_le hk with rfl | hk2
  · obtain ⟨U, -, hU⟩ := exists_subset_card_eq (s := (univ : Finset X)) (n := 1)
      (by rw [card_univ]; omega)
    refine ⟨U, hU, ?_⟩
    obtain ⟨a, rfl⟩ := card_eq_one.mp hU
    have : om H {a} = 0 := by
      simp only [om, card_eq_zero, filter_eq_empty_iff, mem_product, mem_singleton]
      rintro ⟨x, y⟩ ⟨h1, h2⟩; simp_all
    rw [this]; omega
  let 𝒰 := (univ : Finset X).powersetCard k
  let NA := (univ : Finset (X × X)).filter (fun p => p.1 ≠ p.2 ∧ ¬ H.Adj p.1 p.2)
  have hne : 𝒰.Nonempty := powersetCard_nonempty.mpr (by rw [card_univ]; exact hkn)
  obtain ⟨U, hU, hmin⟩ := exists_min_image 𝒰 (om H) hne
  have hUk : #U = k := (mem_powersetCard.mp hU).2
  refine ⟨U, hUk, ?_⟩
  -- double counting
  have hom : ∀ V' : Finset X, om H V' = #(NA.filter (fun p => p.1 ∈ V' ∧ p.2 ∈ V')) := by
    intro V'; unfold om; congr 1; ext p; simp [NA]; tauto
  have hsum : ∑ V' ∈ 𝒰, om H V' = ∑ p ∈ NA, #(𝒰.filter (fun V' => p.1 ∈ V' ∧ p.2 ∈ V')) := by
    simp only [hom, card_filter]; exact sum_comm
  have hcnt : ∀ p ∈ NA, #(𝒰.filter (fun V' => p.1 ∈ V' ∧ p.2 ∈ V')) = (n - 2).choose (k - 2) := by
    intro p hp
    have hp' := (mem_filter.mp hp).2.1
    exact (card_sets_containing hndef.symm hp').resolve_right (by omega)
  rw [sum_congr rfl hcnt, sum_const, smul_eq_mul] at hsum
  have hNA : #NA ≤ n * (n - k) := by
    have h1 : #NA = ∑ a : X, #(univ.filter (fun b => a ≠ b ∧ ¬ H.Adj a b)) := by
      simp only [NA, card_filter, Fintype.sum_prod_type]
    rw [h1]
    calc ∑ a : X, #(univ.filter (fun b => a ≠ b ∧ ¬ H.Adj a b)) ≤ ∑ _a : X, (n - k) := by
          refine sum_le_sum fun a _ => ?_
          have hsub : univ.filter (fun b => a ≠ b ∧ ¬ H.Adj a b) ⊆
              (insert a (H.neighborFinset a))ᶜ := by
            intro b hb; simp only [mem_filter] at hb
            simp only [mem_compl, mem_insert, SimpleGraph.mem_neighborFinset, not_or]
            exact ⟨Ne.symm hb.2.1, hb.2.2⟩
          have := card_le_card hsub
          rw [card_compl, card_insert_of_notMem (by simp), H.card_neighborFinset_eq_degree] at this
          have := hδ a; omega
      _ = n * (n - k) := by rw [sum_const, card_univ, smul_eq_mul]
  have hle : #𝒰 * om H U ≤ ∑ V' ∈ 𝒰, om H V' := by
    rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ hmin
  rw [card_powersetCard, card_univ, ← hndef, hsum] at hle
  set C := (n - 2).choose (k - 2) with hC
  have hCpos : 0 < C := Nat.choose_pos (by omega)
  have hid : n.choose k * (k * (k - 1)) = n * (n - 1) * C := by
    have h1 := Nat.choose_mul (n := n) (k := k) (s := 2) (by omega)
    have h2 : k.choose 2 * 2 = k * (k - 1) := by
      rw [Nat.choose_two_right]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd
    have h3 : n.choose 2 * 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd
    calc n.choose k * (k * (k - 1)) = n.choose k * k.choose 2 * 2 := by rw [← h2]; ring
      _ = n.choose 2 * 2 * C := by rw [h1]; ring
      _ = _ := by rw [h3]
  have step1 : (n * C) * (om H U * (n - 1)) ≤ (n * C) * ((n - k) * k * (k - 1)) := by
    have := Nat.mul_le_mul_right (k * (k - 1)) hle
    have e1 : n.choose k * om H U * (k * (k - 1)) = (n * C) * (om H U * (n - 1)) := by
      calc n.choose k * om H U * (k * (k - 1)) = om H U * (n.choose k * (k * (k - 1))) := by ring
        _ = _ := by rw [hid]; ring
    have e2 : #NA * C * (k * (k - 1)) ≤ (n * C) * ((n - k) * k * (k - 1)) := by
      have := Nat.mul_le_mul_right (C * (k * (k - 1))) hNA
      calc #NA * C * (k * (k - 1)) = #NA * (C * (k * (k - 1))) := by ring
        _ ≤ n * (n - k) * (C * (k * (k - 1))) := this
        _ = _ := by ring
    rw [e1] at this; exact this.trans e2
  have step2 := Nat.le_of_mul_le_mul_left step1 (Nat.mul_pos (by omega) hCpos)
  have step3 : (k - 1) * (2 * om H U) ≤ (k - 1) * ((n - k) * k) := by
    have : (k - 1) * (2 * om H U) ≤ om H U * (n - 1) := by
      have : 2 * (k - 1) ≤ n - 1 := by omega
      calc (k - 1) * (2 * om H U) = om H U * (2 * (k - 1)) := by ring
        _ ≤ om H U * (n - 1) := Nat.mul_le_mul_left _ this
    calc _ ≤ om H U * (n - 1) := this
      _ ≤ (n - k) * k * (k - 1) := step2
      _ = _ := by ring
  have step4 := Nat.le_of_mul_le_mul_left step3 (by omega : 0 < k - 1)
  calc 2 * om H U ≤ (n - k) * k := step4
    _ ≤ (n - k) * (n - k + 1) := Nat.mul_le_mul_left _ (by omega)

end AlbertsonComb
