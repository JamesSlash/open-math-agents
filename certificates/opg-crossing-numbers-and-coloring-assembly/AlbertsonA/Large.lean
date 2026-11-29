/-
# Large range (Sadhu, Prop. 5.3): `LargeGlue` proved

For an `s`-critical `H` on `n ≥ 3s` vertices, `s ≥ 19`, with `cr(H) ≤ Z(s) − 1`:
sample `S = ⌈12n/s⌉` vertices (Sadhu L2.3, `sampling_lemma`), bound each sample by BK 4(b)
(unrounded), use `m ≥ (s−1)n/2` (critical ⇒ min degree `≥ s−1`), and `Z(s) − 1 ≤ s⁴ T(1/s)`.
At the graph point `y = s/n`, `x = 1/s`, `θ = S − 12n/s ∈ [0,1]`, the certified polynomial
`H(y,x,θ) > 0` is (up to a positive factor) the strict sampling inequality, a contradiction.
-/
import AlbertsonA.Defs
import AlbertsonA.LargeAlg

open OMA.S_opg_crossing_numbers_and_coloring OMA.AlbertsonRegression AlbertsonComb
open OMA.AlbertsonFoundations.Sampling AlbertsonCert

namespace AlbertsonA

/-- `Z(r) ≤ Z̄(r) = (r−1)²(r−3)²/64` (equality for odd `r`). -/
lemma Zr_le (r : ℕ) (hr : 3 ≤ r) :
    (Zr r : ℝ) ≤ ((r : ℝ) - 1) ^ 2 * ((r : ℝ) - 3) ^ 2 / 64 := by
  have hdiv : (Zr r : ℝ) ≤
      (((r / 2) * ((r - 1) / 2) * ((r - 2) / 2) * ((r - 3) / 2) : ℕ) : ℝ) / 4 := by
    unfold Zr; exact Nat.cast_div_le
  refine hdiv.trans ?_
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' r
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    subst hk
    have e1 : 2 * (j + 2) / 2 = j + 2 := by omega
    have e2 : (2 * (j + 2) - 1) / 2 = j + 1 := by omega
    have e3 : (2 * (j + 2) - 2) / 2 = j + 1 := by omega
    have e4 : (2 * (j + 2) - 3) / 2 = j := by omega
    rw [e1, e2, e3, e4]; push_cast
    have hj : (0 : ℝ) ≤ j := by positivity
    nlinarith [sq_nonneg ((j : ℝ) + 1)]
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    subst hk
    have e1 : (2 * (j + 1) + 1) / 2 = j + 1 := by omega
    have e2 : (2 * (j + 1) + 1 - 1) / 2 = j + 1 := by omega
    have e3 : (2 * (j + 1) + 1 - 2) / 2 = j := by omega
    have e4 : (2 * (j + 1) + 1 - 3) / 2 = j := by omega
    rw [e1, e2, e3, e4]; push_cast
    nlinarith

/-- **Large range** (Sadhu Prop. 5.3), from BK 4(b), Harary–Hill and the certificate `H`. -/
theorem largeGlue : LargeGlue := by
  intro hBK hHH hcert W _ H s hcrit hsn
  obtain ⟨h19, h3⟩ := hsn
  classical
  by_contra hlt
  rw [not_le] at hlt
  have hn57 : 57 ≤ Fintype.card W := by omega
  haveI : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have hlt' : CrossingNumber H < Zr s := by
    have := hlt.trans_le (hHH s)
    rw [AlbertsonK.crossingNumber_eq] at this
    exact_mod_cast this
  have hsR : (19 : ℝ) ≤ s := by exact_mod_cast h19
  have hnR : (57 : ℝ) ≤ Fintype.card W := by exact_mod_cast hn57
  have h3R : 3 * (s : ℝ) ≤ Fintype.card W := by exact_mod_cast h3
  have hcrR : (CrossingNumber H : ℝ) ≤ (s : ℝ) ^ 4 * target (1 / s) := by
    rw [target_scale _ (by positivity)]
    have := Zr_le s (by omega)
    have : (CrossingNumber H : ℝ) + 1 ≤ Zr s := by exact_mod_cast hlt'
    linarith
  set n : ℝ := (Fintype.card W : ℝ) with hn
  set S := ⌈12 * n / s⌉₊ with hSdef
  have hS1 : 12 * n / s ≤ S := Nat.le_ceil _
  have hS2 : (S : ℝ) < 12 * n / s + 1 := Nat.ceil_lt_add_one (by positivity)
  have h36 : (36 : ℝ) ≤ 12 * n / s := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hle : 12 * n / s ≤ 12 * n / 19 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hsR
  have hSge : 36 ≤ S := by exact_mod_cast h36.trans hS1
  have hSn : S ≤ Fintype.card W := by
    have : (S : ℝ) < Fintype.card W + 1 := by linarith
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
  have samp := sampling_lemma H (s := S) (by omega) hSn 5 (203 / 9) (fun T hT => by
    have hc : Fintype.card (T : Set W) = S := by
      rw [← hT]; first | simp | exact (Fintype.card_coe T).trans rfl | convert Fintype.card_coe T
    have h := hBK (T : Set W) (by omega) (H.induce (T : Set W))
    rw [hc] at h
    convert h using 3)
  have hm := hcrit.card_edges
  have hmR : ((s : ℝ) - 1) * n ≤ 2 * (H.edgeFinset.card : ℝ) := by
    have : (((s - 1) * Fintype.card W : ℕ) : ℝ) ≤ ((2 * H.edgeFinset.card : ℕ) : ℝ) := by
      exact_mod_cast hm
    push_cast [Nat.cast_sub (show 1 ≤ s by omega)] at this
    convert this using 3
  have hc := hcert (s / n) (1 / s) (S - 12 * n / s) (by positivity)
    (by rw [div_le_iff₀ (by positivity)]; linarith) (by positivity)
    (by rw [div_le_iff₀ (by positivity)]; linarith) (by linarith) (by linarith)
  rw [large_identity n s S (by positivity) (by positivity) (by linarith) (by linarith)
    (by linarith)] at hc
  have hF : 0 < (s / n) * ((n - 1) / n) * ((n - 2) / n) * ((n - 3) / n) := by
    have : 0 < n - 3 := by linarith
    have : 0 < n - 2 := by linarith
    have : 0 < n - 1 := by linarith
    positivity
  have hE := (pos_iff_pos_of_mul_pos hc).mp hF
  have := large_real n H.edgeFinset.card s S ((s : ℝ) ^ 4 * target (1 / s)) (CrossingNumber H)
    (by linarith) (by exact_mod_cast (show 4 ≤ S by omega)) hmR hE samp
  linarith

end AlbertsonA

#print axioms AlbertsonA.largeGlue
