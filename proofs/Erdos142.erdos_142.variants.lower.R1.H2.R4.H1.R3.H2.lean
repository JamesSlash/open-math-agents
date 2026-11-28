import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R3
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R4.H1.R3.H2: hypothesis H2 of reduction
-- Erdos142.erdos_142.variants.lower.R1.H2.R4.H1.R3
-- Credit: @JamesSlash
-- Block j contributes at most card * (j + 1) / (4 * 4 ^ j) <= C / (4 * (j + 1) ^ 2) to the
-- logarithmic moment, and the sum of 1 / (j + 1) ^ 2 is at most 2.

namespace OMA.P35block

lemma sum_inv_sq (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have key : 1 / (((N + 1 : ℕ) : ℝ) + 1) ^ 2 ≤
        1 / ((N : ℝ) + 1) - 1 / (((N + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma sum_inv_sq_le (N : ℕ) : ∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 := by
  cases N with
  | zero => norm_num
  | succ N =>
    have h := sum_inv_sq N
    have : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
    linarith

lemma block_bound (A : Set ℕ) (C : ℝ) (j N : ℕ)
    (h : ((j : ℝ) + 1) ^ 3 * ((A ∩ Set.Ioc (4 * 4 ^ j) (5 * 4 ^ j)).ncard : ℝ) ≤
      C * (4 : ℝ) ^ j) :
    ∑ n ∈ Finset.range N, (if n ∈ Set.Ioc (4 * 4 ^ j) (5 * 4 ^ j) then
      A.indicator (fun n : ℕ ↦ (Nat.log 4 n : ℝ) / n) n else 0) ≤
      C / 4 * (1 / ((j : ℝ) + 1) ^ 2) := by
  classical
  set T : Finset ℕ := (Finset.Ioc (4 * 4 ^ j) (5 * 4 ^ j)).filter (· ∈ A) with hT
  have hTset : A ∩ Set.Ioc (4 * 4 ^ j) (5 * 4 ^ j) = (T : Set ℕ) := by
    ext x
    simp only [hT, Set.mem_inter_iff, Set.mem_Ioc, Finset.coe_filter, Finset.mem_Ioc,
      Set.mem_setOf_eq]
    tauto
  rw [hTset, Set.ncard_coe_finset] at h
  have h4 : (0 : ℝ) < (4 : ℝ) ^ j := by positivity
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  set c : ℝ := ((j : ℝ) + 1) / (4 * (4 : ℝ) ^ j) with hc
  have hc0 : 0 ≤ c := by positivity
  have hterm : ∀ n ∈ Finset.range N, (if n ∈ Set.Ioc (4 * 4 ^ j) (5 * 4 ^ j) then
      A.indicator (fun n : ℕ ↦ (Nat.log 4 n : ℝ) / n) n else 0) ≤
      (if n ∈ T then c else 0) := by
    intro n _
    by_cases hn : n ∈ Set.Ioc (4 * 4 ^ j) (5 * 4 ^ j)
    · by_cases hA : n ∈ A
      · have hnT : n ∈ T := by
          rw [hT, Finset.mem_filter, Finset.mem_Ioc]
          exact ⟨hn, hA⟩
        rw [if_pos hn, if_pos hnT, Set.indicator_of_mem hA]
        have hn1 : 4 * 4 ^ j < n := hn.1
        have hn2 : n ≤ 5 * 4 ^ j := hn.2
        have hpos : 0 < 4 ^ j := by positivity
        have hlog : Nat.log 4 n < j + 2 := by
          apply Nat.log_lt_of_lt_pow (by omega)
          have : (4 : ℕ) ^ (j + 2) = 16 * 4 ^ j := by ring
          omega
        have hlogR : (Nat.log 4 n : ℝ) ≤ (j : ℝ) + 1 := by
          have : Nat.log 4 n ≤ j + 1 := by omega
          exact_mod_cast this
        have hnR : 4 * (4 : ℝ) ^ j ≤ (n : ℝ) := by
          have : 4 * 4 ^ j ≤ n := hn1.le
          exact_mod_cast this
        rw [hc]
        exact div_le_div₀ hj.le hlogR (by positivity) hnR
      · rw [if_pos hn, Set.indicator_of_notMem hA]
        by_cases hnT : n ∈ T
        · rw [if_pos hnT]; exact hc0
        · rw [if_neg hnT]
    · rw [if_neg hn]
      by_cases hnT : n ∈ T
      · rw [if_pos hnT]; exact hc0
      · rw [if_neg hnT]
  have hcard : (((Finset.range N).filter (· ∈ T)).card : ℝ) ≤ (T.card : ℝ) := by
    have : ((Finset.range N).filter (· ∈ T)).card ≤ T.card :=
      Finset.card_le_card (fun x hx ↦ (Finset.mem_filter.mp hx).2)
    exact_mod_cast this
  have hfinal : (T.card : ℝ) * c ≤ C / 4 * (1 / ((j : ℝ) + 1) ^ 2) := by
    have hT0 : (0 : ℝ) ≤ (T.card : ℝ) := Nat.cast_nonneg _
    have e1 : (T.card : ℝ) * c = ((j : ℝ) + 1) ^ 3 * (T.card : ℝ) /
        (4 * (4 : ℝ) ^ j * ((j : ℝ) + 1) ^ 2) := by
      rw [hc]; field_simp
    have e2 : C / 4 * (1 / ((j : ℝ) + 1) ^ 2) = C * (4 : ℝ) ^ j /
        (4 * (4 : ℝ) ^ j * ((j : ℝ) + 1) ^ 2) := by
      field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right h (by positivity)
  calc ∑ n ∈ Finset.range N, (if n ∈ Set.Ioc (4 * 4 ^ j) (5 * 4 ^ j) then
        A.indicator (fun n : ℕ ↦ (Nat.log 4 n : ℝ) / n) n else 0)
      ≤ ∑ n ∈ Finset.range N, (if n ∈ T then c else 0) := Finset.sum_le_sum hterm
    _ = (((Finset.range N).filter (· ∈ T)).card : ℝ) * c := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (T.card : ℝ) * c := mul_le_mul_of_nonneg_right hcard hc0
    _ ≤ C / 4 * (1 / ((j : ℝ) + 1) ^ 2) := hfinal

end OMA.P35block

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R3.H2 := by
  intro A hsupp C hC
  have hf0 : ∀ n, 0 ≤ A.indicator (fun n : ℕ ↦ (Nat.log 4 n : ℝ) / n) n := by
    intro n
    exact Set.indicator_nonneg (fun x _ ↦ by positivity) n
  have hC0 : 0 ≤ C := by
    have h := hC 0
    have h0 : (0 : ℝ) ≤ ((A ∩ Set.Ioc (4 * 4 ^ 0) (5 * 4 ^ 0)).ncard : ℝ) := Nat.cast_nonneg _
    norm_num at h
    norm_num at h0
    linarith
  refine summable_of_sum_range_le (c := C / 4 * 2) hf0 fun N ↦ ?_
  have hstep : ∀ n ∈ Finset.range N, A.indicator (fun n : ℕ ↦ (Nat.log 4 n : ℝ) / n) n ≤
      ∑ j ∈ Finset.range N, (if n ∈ Set.Ioc (4 * 4 ^ j) (5 * 4 ^ j) then
        A.indicator (fun n : ℕ ↦ (Nat.log 4 n : ℝ) / n) n else 0) := by
    intro n hn
    have hnn : ∀ j ∈ Finset.range N,
        0 ≤ (if n ∈ Set.Ioc (4 * 4 ^ j) (5 * 4 ^ j) then
          A.indicator (fun n : ℕ ↦ (Nat.log 4 n : ℝ) / n) n else 0) := by
      intro j _
      by_cases hm : n ∈ Set.Ioc (4 * 4 ^ j) (5 * 4 ^ j)
      · rw [if_pos hm]; exact hf0 n
      · rw [if_neg hm]
    by_cases hA : n ∈ A
    · obtain ⟨j, hj1, hj2⟩ := hsupp n hA
      have hjN : j ∈ Finset.range N := by
        rw [Finset.mem_range]
        have h1 : j < 4 ^ j := Nat.lt_pow_self (by norm_num)
        have h2 : n < N := Finset.mem_range.mp hn
        omega
      have hsingle := Finset.single_le_sum hnn hjN
      rwa [if_pos (show n ∈ Set.Ioc (4 * 4 ^ j) (5 * 4 ^ j) from ⟨hj1, hj2⟩)] at hsingle
    · rw [Set.indicator_of_notMem hA]
      exact Finset.sum_nonneg (fun j _ ↦ by simp)
  calc ∑ n ∈ Finset.range N, A.indicator (fun n : ℕ ↦ (Nat.log 4 n : ℝ) / n) n
      ≤ ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range N,
          (if n ∈ Set.Ioc (4 * 4 ^ j) (5 * 4 ^ j) then
            A.indicator (fun n : ℕ ↦ (Nat.log 4 n : ℝ) / n) n else 0) :=
        Finset.sum_le_sum hstep
    _ = ∑ j ∈ Finset.range N, ∑ n ∈ Finset.range N,
          (if n ∈ Set.Ioc (4 * 4 ^ j) (5 * 4 ^ j) then
            A.indicator (fun n : ℕ ↦ (Nat.log 4 n : ℝ) / n) n else 0) := Finset.sum_comm
    _ ≤ ∑ j ∈ Finset.range N, C / 4 * (1 / ((j : ℝ) + 1) ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ OMA.P35block.block_bound A C j N (hC j)
    _ = C / 4 * ∑ j ∈ Finset.range N, 1 / ((j : ℝ) + 1) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ C / 4 * 2 :=
        mul_le_mul_of_nonneg_left (OMA.P35block.sum_inv_sq_le N) (by positivity)
