import Mathlib.Tactic
import Tablet.Preamble

/-!
Added for the Albertson formalization: the angular clockwise successor on finitely many distinct
angles is a single cycle (every element is reached from every other by iteration).
-/

open Classical

lemma CyclicAngleSuccessorTransitive {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (θ : ι → ℝ) (hθ_mem : ∀ i : ι, 0 ≤ θ i ∧ θ i < 2 * Real.pi)
    (hθ_inj : Function.Injective θ)
    (clockwiseNext : Equiv.Perm ι) (clockwiseTurn : ι → ι → ℝ)
    (hturn : ∀ i j : ι, clockwiseTurn i j =
      if j = i then 2 * Real.pi
      else if θ j < θ i then θ i - θ j
      else θ i - θ j + 2 * Real.pi)
    (hstrict : ∀ i j : ι, j ≠ i → j ≠ clockwiseNext i →
      clockwiseTurn i (clockwiseNext i) < clockwiseTurn i j)
    (hiso : ∀ i : ι, clockwiseNext i = i ↔ ∀ j : ι, j = i) :
    ∀ i j : ι, ∃ n : ℕ, (clockwiseNext ^ n) i = j := by
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ θ Finset.univ_nonempty
  have hpi := Real.pi_pos
  -- key step: the successor of `j'` is the element just below it
  have hnext : ∀ j j' : ι, θ j < θ j' → (∀ k, θ j < θ k → θ j' ≤ θ k) → clockwiseNext j' = j := by
    intro j j' hjj' hmin
    have hne : j ≠ j' := fun h => by rw [h] at hjj'; exact lt_irrefl _ hjj'
    have hlt : ∀ k, k ≠ j' → k ≠ j → clockwiseTurn j' j < clockwiseTurn j' k := by
      intro k hk1 hk2
      rw [hturn, hturn, if_neg hne, if_pos hjj', if_neg hk1]
      have hθk : θ k ≠ θ j := fun h => hk2 (hθ_inj h)
      have hθk' : θ k ≠ θ j' := fun h => hk1 (hθ_inj h)
      split_ifs with h
      · rcases lt_or_gt_of_ne hθk with h' | h'
        · linarith
        · have := hmin k h'; exact absurd h (not_lt.mpr this)
      · linarith [(hθ_mem j).1, (hθ_mem k).2]
    by_contra hc
    have hn1 : clockwiseNext j' ≠ j' := fun h => hne ((hiso j').mp h j)
    have a := hstrict j' j hne (Ne.symm hc)
    have b := hlt _ hn1 hc
    linarith
  -- every element is reached from the maximum
  have hreach : ∀ j : ι, ∃ n : ℕ, (clockwiseNext ^ n) m = j := by
    intro j
    induction h : (Finset.univ.filter fun k => θ j < θ k).card using Nat.strong_induction_on
      generalizing j with
    | _ r ih =>
      by_cases hr : (Finset.univ.filter fun k => θ j < θ k).Nonempty
      · obtain ⟨j', hj'm, hj'⟩ := Finset.exists_min_image _ θ hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'm hj'
        have hsub : (Finset.univ.filter fun k => θ j' < θ k) ⊂
            (Finset.univ.filter fun k => θ j < θ k) := by
          refine Finset.ssubset_iff_of_subset (fun k hk => ?_) |>.mpr ⟨j', ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; linarith
          · simpa using hj'm
          · simp
        obtain ⟨n, hn⟩ := ih _ (h ▸ Finset.card_lt_card hsub) j' rfl
        refine ⟨n + 1, ?_⟩
        rw [pow_succ', Equiv.Perm.mul_apply, hn]
        exact hnext j j' hj'm hj'
      · refine ⟨0, ?_⟩
        have hr' : ∀ k, θ k ≤ θ j := fun k => not_lt.mp fun hk => hr ⟨k, by simp [hk]⟩
        exact hθ_inj (le_antisymm (hm j (Finset.mem_univ _)) (hr' m)) |>.symm
  intro i j
  obtain ⟨a, ha⟩ := hreach i
  obtain ⟨b, hb⟩ := hreach j
  refine ⟨b + (orderOf clockwiseNext - 1) * a, ?_⟩
  have hN := pow_orderOf_eq_one clockwiseNext
  have hpos := orderOf_pos clockwiseNext
  rw [← ha, ← Equiv.Perm.mul_apply, ← pow_add]
  have : b + (orderOf clockwiseNext - 1) * a + a = b + orderOf clockwiseNext * a := by
    have : (orderOf clockwiseNext - 1) * a + a = orderOf clockwiseNext * a := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
    omega
  rw [this, pow_add, pow_mul, hN, one_pow, mul_one, hb]
