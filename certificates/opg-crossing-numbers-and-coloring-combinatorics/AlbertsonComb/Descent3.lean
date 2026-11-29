/-
# Descent, part 3: Sadhu, Theorem 3.4 (clique-sensitive edge bounds)

`G` `r`-critical of order `n`, `ω(G) ≤ w < r`, `w ≥ 1`, `D = 3r - n ≥ 0`. Then `D ≤ r + w` and
* `2m ≥ 3r² - D² + 2Dw - 2w² - 6r`;
* `2m ≥ 3r² + D² - 6Dw + 6w² - 6r` if `D ≥ 2w`;
* `2m ≥ 3r(r-1) - wD - 4w + 3D - 3` if `D ≤ w`.
-/
import AlbertsonComb.Descent2

open Finset

set_option linter.unusedSectionVars false

namespace AlbertsonComb

lemma int_two_consec (y : ℤ) : 0 ≤ (y - 1) * (y - 2) := by
  rcases le_or_gt y 1 with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · exact mul_nonneg (by linarith) (by linarith)

/-- The algebra of Theorem 3.4 (with `k = c + z`, `w = c + q`, `qz = 0`, `E = k + ℓ - D`). -/
lemma clique_arith (r l E mt m D c z q : ℤ) (hqz : q * z = 0) (hz : 0 ≤ z) (hq : 0 ≤ q)
    (hl1 : 1 ≤ l) (hlc : l ≤ c) (hkr : c + z ≤ r) (hE : E = c + z + l - D) (hE0 : 0 ≤ E)
    (hD0 : 0 ≤ D) (_hw1 : 1 ≤ c + q) (hwr : c + q < r)
    (hM : (2 * (c + z) - l) * (2 * (c + z) - l - 1) - 2 * (c + z - l) * (c - l + 1) - (c - l + 1)
      ≤ 2 * mt)
    (hlin : 3 * (r * (r - 1) - (c + z) * (c + z - 1)) + (c + z - 3) * E + 2 * mt ≤ 2 * m)
    (hquad : 3 * (r * (r - 1) - (c + z) * (c + z - 1)) + E * (2 * (c + z) - E - 5) + 2 * mt
      ≤ 2 * m) :
    (D ≤ c + q → 3 * r * (r - 1) - (c + q) * D - 4 * (c + q) + 3 * D - 3 ≤ 2 * m) ∧
    3 * r ^ 2 - D ^ 2 + 2 * D * (c + q) - 2 * (c + q) ^ 2 - 6 * r ≤ 2 * m ∧
    (2 * (c + q) ≤ D → 3 * r ^ 2 + D ^ 2 - 6 * D * (c + q) + 6 * (c + q) ^ 2 - 6 * r ≤ 2 * m) := by
  subst hE
  -- linear identity
  have hX : 3 * (r * (r - 1) - (c + z) * (c + z - 1)) + (c + z - 3) * (c + z + l - D) +
      ((2 * (c + z) - l) * (2 * (c + z) - l - 1) - 2 * (c + z - l) * (c - l + 1) - (c - l + 1)) -
      (3 * r * (r - 1) - (c + q) * D - 4 * (c + q) + 3 * D - 3) =
      2 * (z - 1) ^ 2 + (c - l) * (l + z - 1) + (c + q - D) * z + q * (D + 4) - q * z := by ring
  have hY : 3 * (r * (r - 1) - (c + z) * (c + z - 1)) +
      (c + z + l - D) * (2 * (c + z) - (c + z + l - D) - 5) +
      ((2 * (c + z) - l) * (2 * (c + z) - l - 1) - 2 * (c + z - l) * (c - l + 1) - (c - l + 1)) -
      (3 * r ^ 2 - D ^ 2 + 2 * D * (c + q) - 2 * (c + q) ^ 2 - 6 * r) =
      3 * r + 5 * D - 8 * (c + q) - 1 + 2 * z ^ 2 - 6 * z + 7 * q +
        (c + q - l) * (2 * (c + z + l - D) + 2 * q + 1) - 2 * q * z := by ring
  have hlinR : D ≤ c + q → 3 * r * (r - 1) - (c + q) * D - 4 * (c + q) + 3 * D - 3 ≤ 2 * m := by
    intro hDw
    have h1 : 0 ≤ (c - l) * (l + z - 1) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (c + q - D) * z := mul_nonneg (by linarith) hz
    have h3 : 0 ≤ q * (D + 4) := mul_nonneg hq (by linarith)
    nlinarith [sq_nonneg (z - 1)]
  refine ⟨hlinR, ?_, ?_⟩
  · rcases le_or_gt D (c + q) with hDw | hDw
    · have := hlinR hDw
      have h1 : 0 ≤ D * (c + q - D) := mul_nonneg hD0 (by linarith)
      nlinarith [sq_nonneg (c + q - D - 1)]
    · -- quadratic regime, δ = max (D - 2w) 0
      have h1 : 0 ≤ (c + q - l) * (2 * (c + z + l - D) + 2 * q + 1) :=
        mul_nonneg (by linarith) (by linarith)
      rcases le_or_gt (2 * (c + q)) D with h2w | h2w
      · have hy := int_two_consec (z - (D - 2 * (c + q)))
        have h2 : 0 ≤ (D - 2 * (c + q)) * (z - (D - 2 * (c + q))) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith
      · have hy := int_two_consec z
        nlinarith
  · intro h2w
    have h1 : 0 ≤ (c + q - l) * (2 * (c + z + l - D) + 2 * q + 1) :=
      mul_nonneg (by linarith) (by linarith)
    have hy := int_two_consec (z - (D - 2 * (c + q)))
    have h2 : 0 ≤ (D - 2 * (c + q)) * (z - (D - 2 * (c + q))) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith

universe u

/-- **Sadhu, Theorem 3.4 (clique-sensitive edge bounds).** `G` `r`-critical on `n` vertices,
`ω(G) ≤ w < r`, `w ≥ 1`, `D = 3r - n ≥ 0`. -/
theorem clique_edge {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r w : ℕ} (h : IsCritical G r)
    (hω : ∀ t : Finset V, G.IsClique (t : Set V) → #t ≤ w) (hw1 : 1 ≤ w) (hwr : w < r)
    (hn : Fintype.card V ≤ 3 * r) (D : ℤ) (hDdef : D = 3 * r - Fintype.card V) :
    D ≤ r + w ∧
    3 * (r : ℤ) ^ 2 - D ^ 2 + 2 * D * w - 2 * (w : ℤ) ^ 2 - 6 * r ≤ 2 * #G.edgeFinset ∧
    (2 * (w : ℤ) ≤ D →
      3 * (r : ℤ) ^ 2 + D ^ 2 - 6 * D * w + 6 * (w : ℤ) ^ 2 - 6 * r ≤ 2 * #G.edgeFinset) ∧
    (D ≤ w → 3 * (r : ℤ) * (r - 1) - w * D - 4 * w + 3 * D - 3 ≤ 2 * #G.edgeFinset) := by
  obtain ⟨k, E, l, mt, hk1, hkr, hl1, hlm, hnE, hch, hlin, hquad⟩ :=
    descent (Fintype.card V) G r w rfl h hω
  rw [natCard_edgeSet] at hlin hquad
  set c := min k w with hc
  have hck : c ≤ k := min_le_left _ _
  have hcw : c ≤ w := min_le_right _ _
  have hc2 : c = k ∨ c = w := by rcases le_total k w with h' | h' <;> simp [hc, h']
  -- the terminal edge bound, doubled
  have hM : (2 * k - l) * (2 * k - l - 1) ≤ 2 * mt + 2 * ((k - l) * (c - l + 1)) + (c - l + 1) := by
    have h2 : (2 * k - l).choose 2 * 2 = (2 * k - l) * (2 * k - l - 1) := by
      rw [Nat.choose_two_right]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd
    have := Nat.div_mul_le_self (c - l + 1) 2
    nlinarith
  have hlc : l ≤ c := le_trans hlm le_rfl
  have hMz : ((2 * (k : ℤ) - l) * (2 * k - l - 1) - 2 * (k - l) * (c - l + 1) - (c - l + 1))
      ≤ 2 * mt := by
    have h1 : ((2 * k - l : ℕ) : ℤ) = 2 * k - l := by omega
    have h2 : ((2 * k - l - 1 : ℕ) : ℤ) = 2 * k - l - 1 := by omega
    have h3 : ((k - l : ℕ) : ℤ) = k - l := by omega
    have h4 : ((c - l : ℕ) : ℤ) = c - l := by omega
    zify at hM; rw [h4] at hM; rw [h1, h2, h3] at hM; linarith
  have hqz : ((w : ℤ) - c) * ((k : ℤ) - c) = 0 := by
    rcases hc2 with h' | h' <;> rw [h'] <;> ring
  have hEz : (E : ℤ) = c + (k - c) + l - D := by subst hDdef; omega
  have key := clique_arith r l E mt #G.edgeFinset D c (k - c) (w - c) hqz (by omega) (by omega)
    (by exact_mod_cast hl1) (by exact_mod_cast hlc) (by omega) hEz (by positivity)
    (by subst hDdef; omega) (by omega) (by omega)
    (by have : (c : ℤ) + (k - c) = k := by ring
        rw [this]; exact hMz)
    (by have : (c : ℤ) + (k - c) = k := by ring
        rw [this]; exact hlin)
    (by have : (c : ℤ) + (k - c) = k := by ring
        rw [this]; exact hquad)
  have hw' : (c : ℤ) + (w - c) = w := by ring
  rw [hw'] at key
  exact ⟨by subst hDdef; omega, key.2.1, key.2.2, key.1⟩

end AlbertsonComb
