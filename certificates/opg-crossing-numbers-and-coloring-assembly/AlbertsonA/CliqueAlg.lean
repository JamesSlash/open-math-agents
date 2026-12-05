/-
# Bounded range (Sadhu, §5.1–5.2): the algebra of the maximum-clique test

Graph parameters: `t = n − w` vertices outside a maximum clique `Q` (`|Q| = w`), sample sizes
`u` (outside) and `v` (inside). With `(a)_k` the falling factorial:

* `P j = (u)_j (v)_{4−j} / ((t)_j (w)_{4−j})` is the survival probability of a crossing with
  `j` endpoints outside `Q` (Sadhu (5.5)); `cnt_div` identifies it with the sample counts.
* `index_max`: under the edge-coefficient guard `f₁ ≥ 0` and the paper's index rule, the
  selected `j ∈ {2,3,4}` maximises `P` (Sadhu's log-concavity argument, (5.7)).
* `clique_identity`, `clique_real`: at the graph point `(n/r, w/r, 1/r)`, the certificate's
  `Π_j` (`AlbertsonCert.cliquePoly`) is `hΔD_j > 0` times
  `5E₀ − I − P_j r⁴T(1/r) + (P_j − P₀) C_w` (Sadhu (5.10)–(5.11)), so `Π_j > 0` contradicts
  the sampled inequality `5E₀ − I ≤ P_j cr − (P_j − P₀) C_w` and `cr ≤ r⁴T(1/r)`.
-/
import AlbertsonCert.Boxes
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination

namespace AlbertsonA

open AlbertsonCert

/-- Positivity of products and quotients of factors `a − c` with linear lower bounds. -/
syntax "dpos" : tactic
macro_rules
  | `(tactic| dpos) => `(tactic| first
      | linarith
      | (apply div_pos <;> dpos)
      | (apply mul_pos <;> dpos)
      | (norm_num; done))

/-! ### Falling factorials and binomial ratios -/

lemma fallR_eq (a k : ℕ) : fallR a k = (a.descFactorial k : ℝ) := by
  induction k with
  | zero => simp [fallR]
  | succ k ih =>
    rw [fallR, Finset.prod_range_succ, ← fallR, ih, Nat.descFactorial_succ]
    rcases le_or_gt k a with h | h
    · push_cast [Nat.cast_sub h]; ring
    · rw [(Nat.descFactorial_eq_zero_iff_lt).mpr h]; simp

/-- `C(t,u) (u)_k = C(t−k, u−k) (t)_k`. -/
lemma choose_fall (t u k : ℕ) (hku : k ≤ u) (hut : u ≤ t) :
    (t.choose u : ℝ) * fallR u k = ((t - k).choose (u - k) : ℝ) * fallR t k := by
  rw [fallR_eq, fallR_eq, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose]
  have h := Nat.choose_mul (n := t) (k := u) (s := k) hku
  have h' : ((t.choose u * u.choose k : ℕ) : ℝ) = ((t.choose k * (t - k).choose (u - k) : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at h' ⊢
  linear_combination (k.factorial : ℝ) * h'

/-- Survival probability of a crossing with `j` endpoints outside the clique. -/
noncomputable def P (t w u v j : ℕ) : ℝ :=
  fallR u j * fallR v (4 - j) / (fallR t j * fallR w (4 - j))

/-- Sample counts divided by the number of samples are the probabilities `P`. -/
lemma cnt_div (t w u v j : ℕ) (hj : j ≤ 4) (hu : 4 ≤ u) (hut : u ≤ t) (hv : 4 ≤ v)
    (hvw : v ≤ w) :
    (((t - j).choose (u - j) * (w - (4 - j)).choose (v - (4 - j)) : ℕ) : ℝ) /
      ((t.choose u * w.choose v : ℕ) : ℝ) = P t w u v j := by
  have h1 := choose_fall t u j (by omega) hut
  have h2 := choose_fall w v (4 - j) (by omega) hvw
  have ht : (0 : ℝ) < fallR t j := by
    rw [fallR_eq]; exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
  have hw : (0 : ℝ) < fallR w (4 - j) := by
    rw [fallR_eq]; exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
  have hc1 : (0 : ℝ) < t.choose u := by exact_mod_cast Nat.choose_pos hut
  have hc2 : (0 : ℝ) < w.choose v := by exact_mod_cast Nat.choose_pos hvw
  unfold P
  rw [div_eq_div_iff (by push_cast; exact (mul_pos hc1 hc2).ne') (mul_pos ht hw).ne']
  push_cast
  linear_combination (-((w.choose v : ℝ) * fallR v (4 - j))) * h1 +
    (-(((t - j).choose (u - j) : ℝ) * fallR t j)) * h2

/-- Edge-sample counts over the number of samples. -/
lemma ecnt_div (t w u v k : ℕ) (hk : k ≤ 2) (hu : 4 ≤ u) (hut : u ≤ t) (hv : 4 ≤ v)
    (hvw : v ≤ w) :
    (((t - k).choose (u - k) * (w - (2 - k)).choose (v - (2 - k)) : ℕ) : ℝ) /
      ((t.choose u * w.choose v : ℕ) : ℝ) =
      fallR u k * fallR v (2 - k) / (fallR t k * fallR w (2 - k)) := by
  have h1 := choose_fall t u k (by omega) hut
  have h2 := choose_fall w v (2 - k) (by omega) hvw
  have ht : (0 : ℝ) < fallR t k := by
    rw [fallR_eq]; exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
  have hw : (0 : ℝ) < fallR w (2 - k) := by
    rw [fallR_eq]; exact_mod_cast Nat.descFactorial_pos.mpr (by omega)
  have hc1 : (0 : ℝ) < t.choose u := by exact_mod_cast Nat.choose_pos hut
  have hc2 : (0 : ℝ) < w.choose v := by exact_mod_cast Nat.choose_pos hvw
  rw [div_eq_div_iff (by push_cast; exact (mul_pos hc1 hc2).ne') (mul_pos ht hw).ne']
  push_cast
  linear_combination (-((w.choose v : ℝ) * fallR v (2 - k))) * h1 +
    (-(((t - k).choose (u - k) : ℝ) * fallR t k)) * h2

lemma P_nonneg (t w u v j : ℕ) : 0 ≤ P t w u v j := by
  unfold P
  rw [fallR_eq, fallR_eq, fallR_eq, fallR_eq]
  positivity

/-! ### Explicit forms -/

lemma fallR_four (a : ℕ) : fallR a 4 = (a : ℝ) * ((a : ℝ) - 1) * ((a : ℝ) - 2) * ((a : ℝ) - 3) := by
  simp [fallR, Finset.prod_range_succ]

lemma fallR_three (a : ℕ) : fallR a 3 = (a : ℝ) * ((a : ℝ) - 1) * ((a : ℝ) - 2) := by
  simp [fallR, Finset.prod_range_succ]

lemma fallR_two (a : ℕ) : fallR a 2 = (a : ℝ) * ((a : ℝ) - 1) := by
  simp [fallR, Finset.prod_range_succ]

lemma fallR_one (a : ℕ) : fallR a 1 = (a : ℝ) := by
  simp [fallR, Finset.prod_range_succ]

lemma fallR_zero (a : ℕ) : fallR a 0 = 1 := by
  simp [fallR]

/-! ### The index rule selects a maximiser (log-concavity) -/

section order
variable {t w u v : ℕ}

private lemma frac_le {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    a / b ≤ c / d := by
  rw [div_le_div_iff₀ hb hd]; exact h

/-- `P₀ ≤ P₁ ≤ P₂` under `f₁ ≥ 0`, i.e. `(u−1) w ≥ v (t−1)` (Sadhu: `A ≥ B`). -/
lemma P_012 (hu : 4 ≤ u) (hut : u ≤ t) (hv : 4 ≤ v) (hvw : v ≤ w)
    (hf1 : (v : ℝ) * ((t : ℝ) - 1) ≤ ((u : ℝ) - 1) * w) :
    P t w u v 0 ≤ P t w u v 1 ∧ P t w u v 1 ≤ P t w u v 2 := by
  have hu' : (4 : ℝ) ≤ u := by exact_mod_cast hu
  have hv' : (4 : ℝ) ≤ v := by exact_mod_cast hv
  have hut' : (u : ℝ) ≤ t := by exact_mod_cast hut
  have hvw' : (v : ℝ) ≤ w := by exact_mod_cast hvw
  unfold P
  simp only [show 4 - 0 = 4 from rfl, show 4 - 1 = 3 from rfl, show 4 - 2 = 2 from rfl,
    fallR_four, fallR_three, fallR_two, fallR_one, fallR_zero]
  -- `Z₁ = (u−1)(w−2) − (t−1)(v−2) ≥ 0`, `Z₀ = u(w−3) − t(v−3) ≥ Z₁`
  have hZ1 : ((t : ℝ) - 1) * ((v : ℝ) - 2) ≤ ((u : ℝ) - 1) * ((w : ℝ) - 2) := by nlinarith
  have hZ0 : (t : ℝ) * ((v : ℝ) - 3) ≤ (u : ℝ) * ((w : ℝ) - 3) := by nlinarith
  constructor
  · apply frac_le (by dpos) (by dpos)
    have hK : 0 ≤ (v : ℝ) * ((v : ℝ) - 1) * ((v : ℝ) - 2) * (w * ((w : ℝ) - 1) * ((w : ℝ) - 2)) := by
      exact le_of_lt (by dpos)
    have := mul_le_mul_of_nonneg_left hZ0 hK
    nlinarith
  · apply frac_le (by dpos) (by dpos)
    have hK : 0 ≤ (u : ℝ) * (v : ℝ) * ((v : ℝ) - 1) * ((t : ℝ) * (w * ((w : ℝ) - 1))) := by
      exact le_of_lt (by dpos)
    have := mul_le_mul_of_nonneg_left hZ1 hK
    nlinarith

/-- `P₂ ≤ P₃ ↔`-direction: `Y = (u−2)(w−1) − (v−1)(t−2) ≥ 0` gives `P₂ ≤ P₃`. -/
lemma P_23 (hu : 4 ≤ u) (hut : u ≤ t) (hv : 4 ≤ v) (hvw : v ≤ w)
    (hY : ((v : ℝ) - 1) * ((t : ℝ) - 2) ≤ ((u : ℝ) - 2) * ((w : ℝ) - 1)) :
    P t w u v 2 ≤ P t w u v 3 := by
  have hu' : (4 : ℝ) ≤ u := by exact_mod_cast hu
  have hv' : (4 : ℝ) ≤ v := by exact_mod_cast hv
  have hut' : (u : ℝ) ≤ t := by exact_mod_cast hut
  have hvw' : (v : ℝ) ≤ w := by exact_mod_cast hvw
  unfold P
  simp only [show 4 - 2 = 2 from rfl, show 4 - 3 = 1 from rfl, fallR_three, fallR_two, fallR_one]
  apply frac_le (by dpos) (by dpos)
  have hK : 0 ≤ (u : ℝ) * ((u : ℝ) - 1) * (v : ℝ) * ((t : ℝ) * ((t : ℝ) - 1) * w) := by
    exact le_of_lt (by dpos)
  have := mul_le_mul_of_nonneg_left hY hK
  nlinarith

/-- `Y ≤ 0` gives `P₃ ≤ P₂`. -/
lemma P_32 (hu : 4 ≤ u) (hut : u ≤ t) (hv : 4 ≤ v) (hvw : v ≤ w)
    (hY : ((u : ℝ) - 2) * ((w : ℝ) - 1) ≤ ((v : ℝ) - 1) * ((t : ℝ) - 2)) :
    P t w u v 3 ≤ P t w u v 2 := by
  have hu' : (4 : ℝ) ≤ u := by exact_mod_cast hu
  have hv' : (4 : ℝ) ≤ v := by exact_mod_cast hv
  have hut' : (u : ℝ) ≤ t := by exact_mod_cast hut
  have hvw' : (v : ℝ) ≤ w := by exact_mod_cast hvw
  unfold P
  simp only [show 4 - 2 = 2 from rfl, show 4 - 3 = 1 from rfl, fallR_three, fallR_two, fallR_one]
  apply frac_le (by dpos) (by dpos)
  have hK : 0 ≤ (u : ℝ) * ((u : ℝ) - 1) * (v : ℝ) * ((t : ℝ) * ((t : ℝ) - 1) * w) := by
    exact le_of_lt (by dpos)
  have := mul_le_mul_of_nonneg_left hY hK
  nlinarith

/-- `X = (u−3) w − v (t−3) ≥ 0` gives `P₃ ≤ P₄`. -/
lemma P_34 (hu : 4 ≤ u) (hut : u ≤ t) (hv : 4 ≤ v) (hvw : v ≤ w)
    (hX : (v : ℝ) * ((t : ℝ) - 3) ≤ ((u : ℝ) - 3) * w) :
    P t w u v 3 ≤ P t w u v 4 := by
  have hu' : (4 : ℝ) ≤ u := by exact_mod_cast hu
  have hv' : (4 : ℝ) ≤ v := by exact_mod_cast hv
  have hut' : (u : ℝ) ≤ t := by exact_mod_cast hut
  have hvw' : (v : ℝ) ≤ w := by exact_mod_cast hvw
  unfold P
  simp only [show 4 - 3 = 1 from rfl, show 4 - 4 = 0 from rfl, fallR_four, fallR_three,
    fallR_one, fallR_zero]
  apply frac_le (by dpos) (by dpos)
  have hK : 0 ≤ (u : ℝ) * ((u : ℝ) - 1) * ((u : ℝ) - 2) * ((t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - 2)) := by
    exact le_of_lt (by dpos)
  have := mul_le_mul_of_nonneg_left hX hK
  nlinarith

/-- `X ≤ 0` gives `P₄ ≤ P₃`. -/
lemma P_43 (hu : 4 ≤ u) (hut : u ≤ t) (hv : 4 ≤ v) (hvw : v ≤ w)
    (hX : ((u : ℝ) - 3) * w ≤ (v : ℝ) * ((t : ℝ) - 3)) :
    P t w u v 4 ≤ P t w u v 3 := by
  have hu' : (4 : ℝ) ≤ u := by exact_mod_cast hu
  have hv' : (4 : ℝ) ≤ v := by exact_mod_cast hv
  have hut' : (u : ℝ) ≤ t := by exact_mod_cast hut
  have hvw' : (v : ℝ) ≤ w := by exact_mod_cast hvw
  unfold P
  simp only [show 4 - 3 = 1 from rfl, show 4 - 4 = 0 from rfl, fallR_four, fallR_three,
    fallR_one, fallR_zero]
  apply frac_le (by dpos) (by dpos)
  have hK : 0 ≤ (u : ℝ) * ((u : ℝ) - 1) * ((u : ℝ) - 2) * ((t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - 2)) := by
    exact le_of_lt (by dpos)
  have := mul_le_mul_of_nonneg_left hX hK
  nlinarith

/-- **The index rule picks a maximiser.** `U₂ r = (u−2)(w−1) − (v−1)(t−2)` and
`U₃ r = (u−3) w − v (t−3)` at the graph point. -/
lemma index_max (hu : 4 ≤ u) (hut : u ≤ t) (hv : 4 ≤ v) (hvw : v ≤ w)
    (hf1 : (v : ℝ) * ((t : ℝ) - 1) ≤ ((u : ℝ) - 1) * w) (j : ℕ)
    (hj : (j = 2 ∧ ((u : ℝ) - 2) * ((w : ℝ) - 1) - ((v : ℝ) - 1) * ((t : ℝ) - 2) ≤ 0) ∨
      (j = 3 ∧ 0 ≤ ((u : ℝ) - 2) * ((w : ℝ) - 1) - ((v : ℝ) - 1) * ((t : ℝ) - 2) ∧
        ((u : ℝ) - 3) * w - (v : ℝ) * ((t : ℝ) - 3) ≤ 0) ∨
      (j = 4 ∧ 0 ≤ ((u : ℝ) - 3) * w - (v : ℝ) * ((t : ℝ) - 3))) :
    ∀ i ≤ 4, P t w u v i ≤ P t w u v j := by
  have hut' : (u : ℝ) ≤ t := by exact_mod_cast hut
  have hvw' : (v : ℝ) ≤ w := by exact_mod_cast hvw
  obtain ⟨h01, h12⟩ := P_012 hu hut hv hvw hf1
  -- `Y − X = (w − v) + (t − u) ≥ 0`
  have hYX : ((u : ℝ) - 3) * w - (v : ℝ) * ((t : ℝ) - 3) ≤
      ((u : ℝ) - 2) * ((w : ℝ) - 1) - ((v : ℝ) - 1) * ((t : ℝ) - 2) := by nlinarith
  intro i hi
  rcases hj with ⟨rfl, hY⟩ | ⟨rfl, hY, hX⟩ | ⟨rfl, hX⟩
  · have h32 := P_32 hu hut hv hvw (by linarith)
    have h43 := P_43 hu hut hv hvw (by linarith)
    interval_cases i <;> linarith
  · have h23 := P_23 hu hut hv hvw (by linarith)
    have h43 := P_43 hu hut hv hvw (by linarith)
    interval_cases i <;> linarith
  · have h34 := P_34 hu hut hv hvw (by linarith)
    have h23 := P_23 hu hut hv hvw (by linarith)
    interval_cases i <;> linarith

end order

/-! ### The clique polynomial at a graph point -/

/-- Sadhu's `E₀` (5.4): expected sampled edges, from `m ≥ M`, `M = r² μ`. -/
noncomputable def E0 (t w u v : ℕ) (r μ : ℝ) : ℝ :=
  (v : ℝ) * ((v : ℝ) - 1) / 2 +
    ((u : ℝ) * ((u : ℝ) - 1) / ((t : ℝ) * ((t : ℝ) - 1)) - (u : ℝ) * v / ((w : ℝ) * t)) *
      ((t : ℝ) * (r - 1)) +
    (2 * ((u : ℝ) * v / ((w : ℝ) * t)) - (u : ℝ) * ((u : ℝ) - 1) / ((t : ℝ) * ((t : ℝ) - 1))) *
      (r ^ 2 * μ - (w : ℝ) * ((w : ℝ) - 1) / 2)

/-- `C_w` (2.5): `w(w−1)(w−2)(w−3)(w−7) / (80 (w−6))`. -/
noncomputable def Cw (w : ℕ) : ℝ :=
  (w : ℝ) * ((w : ℝ) - 1) * ((w : ℝ) - 2) * ((w : ℝ) - 3) * ((w : ℝ) - 7) / (80 * ((w : ℝ) - 6))

/-- The positive factor `h Δ D_j` at the graph point. -/
noncomputable def hDD (t w : ℕ) (r : ℝ) (j : ℕ) : ℝ :=
  80 * ((w : ℝ) - 6) / r * ((w : ℝ) / r * ((t : ℝ) / r) * (((t : ℝ) - 1) / r)) *
    (cliquePair j (((t : ℝ) + w) / r) ((w : ℝ) / r) (1 / r)).1

section identity
variable (t w u v I : ℕ) (r μ : ℝ)

private lemma clique_identity_aux (j : ℕ) (hj : j = 2 ∨ j = 3 ∨ j = 4) (hr : r ≠ 0)
    (ht0 : (t : ℝ) ≠ 0) (ht1 : (t : ℝ) - 1 ≠ 0) (ht2 : (t : ℝ) - 2 ≠ 0) (ht3 : (t : ℝ) - 3 ≠ 0)
    (hw0 : (w : ℝ) ≠ 0) (hw1 : (w : ℝ) - 1 ≠ 0) (hw2 : (w : ℝ) - 2 ≠ 0) (hw3 : (w : ℝ) - 3 ≠ 0)
    (hw6 : (w : ℝ) - 6 ≠ 0) :
    cliquePoly j u v I μ (((t : ℝ) + w) / r) ((w : ℝ) / r) (1 / r) =
      hDD t w r j * (5 * E0 t w u v r μ - I - P t w u v j * (r ^ 4 * target (1 / r)) +
        (P t w u v j - P t w u v 0) * Cw w) := by
  rcases hj with rfl | rfl | rfl
  all_goals
    simp only [cliquePoly, hDD, cliquePair, E0, P, Cw, target, fallR_four, fallR_three,
      fallR_two, fallR_one, fallR_zero, show (4 : ℕ) - 0 = 4 from rfl, show (4 : ℕ) - 2 = 2 from rfl,
      show (4 : ℕ) - 3 = 1 from rfl, show (4 : ℕ) - 4 = 0 from rfl]
    norm_num
    field_simp
    ring

/-- **`Π_j` at a graph point** (Sadhu (5.11)). -/
lemma clique_identity (j : ℕ) (hj : j = 2 ∨ j = 3 ∨ j = 4) (hr : 0 < r) (ht : 4 ≤ t)
    (hw : 7 ≤ w) :
    cliquePoly j u v I μ (((t : ℝ) + w) / r) ((w : ℝ) / r) (1 / r) =
      hDD t w r j * (5 * E0 t w u v r μ - I - P t w u v j * (r ^ 4 * target (1 / r)) +
        (P t w u v j - P t w u v 0) * Cw w) := by
  have ht' : (4 : ℝ) ≤ t := by exact_mod_cast ht
  have hw' : (7 : ℝ) ≤ w := by exact_mod_cast hw
  exact clique_identity_aux t w u v I r μ j hj hr.ne' (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

lemma hDD_pos (j : ℕ) (hj : j = 2 ∨ j = 3 ∨ j = 4) (hr : 0 < r) (ht : 4 ≤ t) (hw : 7 ≤ w) :
    0 < hDD t w r j := by
  have ht' : (4 : ℝ) ≤ t := by exact_mod_cast ht
  have hw' : (7 : ℝ) ≤ w := by exact_mod_cast hw
  have h6 : 0 < (w : ℝ) - 6 := by linarith
  have h1 : 0 < (t : ℝ) - 1 := by linarith
  have hb : 0 < 80 * ((w : ℝ) - 6) / r * ((w : ℝ) / r * ((t : ℝ) / r) * (((t : ℝ) - 1) / r)) := by
    dpos
  unfold hDD
  refine mul_pos hb ?_
  rcases hj with rfl | rfl | rfl
  · simp only [cliquePair, if_pos rfl]
    rw [div_sub_div_same]
    exact div_pos (by linarith) hr
  · simp only [cliquePair, show (3 : ℕ) ≠ 2 by decide, if_false, if_pos rfl]
    have e : ((t : ℝ) + w) / r - (w : ℝ) / r - 2 * (1 / r) = ((t : ℝ) - 2) / r := by ring
    rw [e]; exact div_pos (by linarith) hr
  · simp only [cliquePair, show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, if_false,
      if_pos rfl]
    have e1 : ((t : ℝ) + w) / r - (w : ℝ) / r - 2 * (1 / r) = ((t : ℝ) - 2) / r := by ring
    have e2 : ((t : ℝ) + w) / r - (w : ℝ) / r - 3 * (1 / r) = ((t : ℝ) - 3) / r := by ring
    rw [e1, e2]
    exact mul_pos (div_pos (by linarith) hr) (div_pos (by linarith) hr)

/-- **Clique sample** (Sadhu Lemma 5.1): the sampled inequality and `cr ≤ r⁴T(1/r)` force
`Π_j ≤ 0` for a maximising index `j`. -/
lemma clique_real (j : ℕ) (hj : j = 2 ∨ j = 3 ∨ j = 4) (hr : 0 < r) (ht : 4 ≤ t) (hw : 7 ≤ w)
    (cr : ℝ) (hsamp : 5 * E0 t w u v r μ - I ≤
      P t w u v j * cr - (P t w u v j - P t w u v 0) * Cw w)
    (hcr : cr ≤ r ^ 4 * target (1 / r))
    (hpos : 0 < cliquePoly j u v I μ (((t : ℝ) + w) / r) ((w : ℝ) / r) (1 / r)) : False := by
  rw [clique_identity t w u v I r μ j hj hr ht hw] at hpos
  have hH := hDD_pos t w r j hj hr ht hw
  have hX := (pos_iff_pos_of_mul_pos hpos).mp hH
  have hPj := P_nonneg t w u v j
  have := mul_le_mul_of_nonneg_left hcr hPj
  linarith

end identity

end AlbertsonA

#print axioms AlbertsonA.cnt_div
#print axioms AlbertsonA.index_max
#print axioms AlbertsonA.clique_real
