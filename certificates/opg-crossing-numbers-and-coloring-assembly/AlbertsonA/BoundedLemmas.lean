/-
# Bounded range (Sadhu, §5.2): graph-free lemmas for the glue

At the graph point `(ρ, β, x) = ((t+w)/r, w/r, 1/r)` of an `r`-critical graph on `n = t + w`
vertices with clique number `w`:

* `legal_C`: the certificate's guards for a clique witness give `4 ≤ u ≤ t`, `4 ≤ v ≤ w`,
  `w ≥ 7` and the coefficient signs `f₁ = (u−1)w − v(t−1) ≥ 0`, `f₂ = 2v(t−1) − (u−1)w ≥ 0`;
* `index_graph`: the index rule at the graph point, in the form of `index_max`;
* `mu_le`: `r² μ_tag ≤ m` from the integer edge bounds (minimum degree, Gallai,
  Sadhu Theorem 3.4 with the `primAvail` guards);
* `clique_avg`: the two-part sampling count, divided by the number of samples, gives the
  expected-value inequality `5 E₀ − I ≤ P_j cr − (P_j − P_0) C_w` of Sadhu (5.4)–(5.6).
-/
import AlbertsonA.BoundedAlg
import AlbertsonA.CliqueAlg
import Mathlib.Algebra.BigOperators.Field

open AlbertsonCert Finset

namespace AlbertsonA

/-- `legal` for a clique witness at a graph point. -/
lemma legal_C (B : Box) (wt : Witness) (hk : wt.kind = .C) (t w r : ℕ) (hr : 0 < r)
    (hl : legal B wt) (hm : B.Mem (((t : ℝ) + w) / r) ((w : ℝ) / r) (1 / r)) :
    4 ≤ wt.p ∧ wt.p ≤ t ∧ 4 ≤ wt.q ∧ wt.q ≤ w ∧ 7 ≤ w ∧
      (wt.q : ℝ) * ((t : ℝ) - 1) ≤ ((wt.p : ℝ) - 1) * w ∧
      ((wt.p : ℝ) - 1) * w ≤ 2 * (wt.q : ℝ) * ((t : ℝ) - 1) := by
  unfold legal at hl
  rw [hk] at hl
  try dsimp only at hl
  obtain ⟨hu, hv, h7, hug, -, -, hf1, hf2⟩ := hl
  obtain ⟨⟨hρ0, hρ1⟩, ⟨hβ0, hβ1⟩, ⟨hx0, hx1⟩⟩ := hm
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hr' : (r : ℝ) ≠ 0 := hrR.ne'
  have hx : (0 : ℝ) < 1 / r := by positivity
  have hxq : (0 : ℚ) < B.x.hi := by
    have : (0 : ℝ) < ((B.x.hi : ℚ) : ℝ) := lt_of_lt_of_le hx hx1
    exact_mod_cast this
  have h7a : 7 * B.x.hi ≤ B.b.lo :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hxq.le).trans h7
  have h7b : (wt.q : ℚ) * B.x.hi ≤ B.b.lo :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hxq.le).trans h7
  have h7a' : 7 * ((B.x.hi : ℚ) : ℝ) ≤ ((B.b.lo : ℚ) : ℝ) := by exact_mod_cast h7a
  have h7b' : (wt.q : ℝ) * ((B.x.hi : ℚ) : ℝ) ≤ ((B.b.lo : ℚ) : ℝ) := by exact_mod_cast h7b
  have hug' : (wt.p : ℝ) * ((B.x.hi : ℚ) : ℝ) ≤ ((B.r.lo : ℚ) : ℝ) - ((B.b.hi : ℚ) : ℝ) := by
    exact_mod_cast hug
  have hf1' : (0 : ℝ) ≤ ((wt.p : ℝ) + wt.q - 1) * ((B.b.lo : ℚ) : ℝ) -
      wt.q * ((B.r.hi : ℚ) : ℝ) + wt.q * ((B.x.lo : ℚ) : ℝ) := by exact_mod_cast hf1
  have hf2' : (0 : ℝ) ≤ 2 * (wt.q : ℝ) * ((B.r.lo : ℚ) : ℝ) -
      ((wt.p : ℝ) + 2 * wt.q - 1) * ((B.b.hi : ℚ) : ℝ) - 2 * wt.q * ((B.x.hi : ℚ) : ℝ) := by
    exact_mod_cast hf2
  have hp4 : (4 : ℝ) ≤ wt.p := by exact_mod_cast hu
  have hq4 : (4 : ℝ) ≤ wt.q := by exact_mod_cast hv
  -- scale by `r`
  have sc : ∀ a b : ℝ, a * (1 / r) ≤ b / r → a ≤ b := fun a b h => by
    rw [mul_one_div, div_le_div_iff_of_pos_right hrR] at h; exact h
  have hut : (wt.p : ℝ) ≤ t := by
    refine sc _ _ ?_
    have := mul_le_mul_of_nonneg_left hx1 (by linarith : (0 : ℝ) ≤ wt.p)
    have e : ((t : ℝ) + w) / r - (w : ℝ) / r = (t : ℝ) / r := by ring
    linarith
  have hvw : (wt.q : ℝ) ≤ w := by
    refine sc _ _ ?_
    have := mul_le_mul_of_nonneg_left hx1 (by linarith : (0 : ℝ) ≤ wt.q)
    linarith
  have hw7 : (7 : ℝ) ≤ w := by
    refine sc _ _ ?_
    have := mul_le_mul_of_nonneg_left hx1 (by norm_num : (0 : ℝ) ≤ 7)
    linarith
  refine ⟨hu, by exact_mod_cast hut, hv, by exact_mod_cast hvw, by exact_mod_cast hw7, ?_, ?_⟩
  · have a1 := mul_le_mul_of_nonneg_left hβ0 (by linarith : (0 : ℝ) ≤ (wt.p : ℝ) + wt.q - 1)
    have a2 := mul_le_mul_of_nonneg_left hρ1 (by linarith : (0 : ℝ) ≤ wt.q)
    have a3 := mul_le_mul_of_nonneg_left hx0 (by linarith : (0 : ℝ) ≤ wt.q)
    have key : (0 : ℝ) ≤ ((wt.p : ℝ) + wt.q - 1) * ((w : ℝ) / r) - wt.q * (((t : ℝ) + w) / r) +
        wt.q * (1 / r) := by linarith
    have e : ((wt.p : ℝ) + wt.q - 1) * ((w : ℝ) / r) - wt.q * (((t : ℝ) + w) / r) +
        wt.q * (1 / r) = (((wt.p : ℝ) - 1) * w - wt.q * ((t : ℝ) - 1)) / r := by
      field_simp; ring
    rw [e] at key
    have := mul_nonneg key hrR.le
    rw [div_mul_cancel₀ _ hr'] at this
    linarith
  · have a1 := mul_le_mul_of_nonneg_left hρ0 (by linarith : (0 : ℝ) ≤ 2 * (wt.q : ℝ))
    have a2 := mul_le_mul_of_nonneg_left hβ1 (by linarith : (0 : ℝ) ≤ (wt.p : ℝ) + 2 * wt.q - 1)
    have a3 := mul_le_mul_of_nonneg_left hx1 (by linarith : (0 : ℝ) ≤ 2 * (wt.q : ℝ))
    have key : (0 : ℝ) ≤ 2 * (wt.q : ℝ) * (((t : ℝ) + w) / r) -
        ((wt.p : ℝ) + 2 * wt.q - 1) * ((w : ℝ) / r) - 2 * wt.q * (1 / r) := by linarith
    have e : 2 * (wt.q : ℝ) * (((t : ℝ) + w) / r) - ((wt.p : ℝ) + 2 * wt.q - 1) * ((w : ℝ) / r) -
        2 * wt.q * (1 / r) = (2 * (wt.q : ℝ) * ((t : ℝ) - 1) - ((wt.p : ℝ) - 1) * w) / r := by
      field_simp; ring
    rw [e] at key
    have := mul_nonneg key hrR.le
    rw [div_mul_cancel₀ _ hr'] at this
    linarith

/-- The index rule at the graph point `((t+w)/r, w/r, 1/r)`. -/
lemma index_graph (u v j t w : ℕ) (r : ℝ) (hr : 0 < r)
    (h : IndexRule u v j (((t : ℝ) + w) / r) ((w : ℝ) / r) (1 / r)) :
    (j = 2 ∧ ((u : ℝ) - 2) * ((w : ℝ) - 1) - ((v : ℝ) - 1) * ((t : ℝ) - 2) ≤ 0) ∨
      (j = 3 ∧ 0 ≤ ((u : ℝ) - 2) * ((w : ℝ) - 1) - ((v : ℝ) - 1) * ((t : ℝ) - 2) ∧
        ((u : ℝ) - 3) * w - (v : ℝ) * ((t : ℝ) - 3) ≤ 0) ∨
      (j = 4 ∧ 0 ≤ ((u : ℝ) - 3) * w - (v : ℝ) * ((t : ℝ) - 3)) := by
  have hr' : r ≠ 0 := hr.ne'
  simp only [IndexRule] at h
  have k2 : ((u : ℝ) - 2) * ((w : ℝ) - 1) - ((v : ℝ) - 1) * ((t : ℝ) - 2) =
      (((u : ℝ) + v - 3) * ((w : ℝ) / r) - ((v : ℝ) - 1) * (((t : ℝ) + w) / r) +
        (2 * (v : ℝ) - u) * (1 / r)) * r := by
    field_simp; ring
  have k3 : ((u : ℝ) - 3) * w - (v : ℝ) * ((t : ℝ) - 3) =
      (((u : ℝ) + v - 3) * ((w : ℝ) / r) - (v : ℝ) * (((t : ℝ) + w) / r) +
        3 * (v : ℝ) * (1 / r)) * r := by
    field_simp; ring
  rcases h with ⟨hj, h2⟩ | ⟨hj, h2, h3⟩ | ⟨hj, h3⟩
  · left
    refine ⟨hj, ?_⟩
    have := mul_le_mul_of_nonneg_right h2 hr.le
    rw [k2]; linarith
  · right; left
    refine ⟨hj, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_right h2 hr.le
      rw [k2]; linarith
    · have := mul_le_mul_of_nonneg_right h3 hr.le
      rw [k3]; linarith
  · right; right
    refine ⟨hj, ?_⟩
    have := mul_le_mul_of_nonneg_right h3 hr.le
    rw [k3]; linarith

/-- `r² μ_tag ≤ m` from the integer edge bounds, at a graph point of a box where the tag's
primitive is available. -/
lemma mu_le (B : Box) (tag : Tag) (n r w m : ℕ) (hr : 0 < r) (hpa : primAvail B tag)
    (hmem : B.Mem ((n : ℝ) / r) ((w : ℝ) / r) (1 / r))
    (hD : ((r : ℤ) - 1) * n ≤ 2 * m)
    (hG : ((r : ℤ) - 1) * n + ((n : ℤ) - r) * (2 * r - n) - 2 ≤ 2 * m)
    (hQ2 : 3 * (r : ℤ) ^ 2 - (3 * r - n) ^ 2 + 2 * (3 * r - n) * w - 2 * (w : ℤ) ^ 2 - 6 * r ≤
      2 * m)
    (hQ3 : 2 * (w : ℤ) ≤ 3 * r - n →
      3 * (r : ℤ) ^ 2 + (3 * r - n) ^ 2 - 6 * (3 * r - n) * w + 6 * (w : ℤ) ^ 2 - 6 * r ≤ 2 * m)
    (hR : 3 * (r : ℤ) - n ≤ w →
      3 * (r : ℤ) * (r - 1) - w * (3 * r - n) - 4 * w + 3 * (3 * r - n) - 3 ≤ 2 * m) :
    (r : ℝ) ^ 2 * mu tag ((n : ℝ) / r) ((w : ℝ) / r) (1 / r) ≤ m := by
  have hr' : (r : ℝ) ≠ 0 := by positivity
  cases tag with
  | D =>
    rw [show mu .D ((n : ℝ) / r) ((w : ℝ) / r) (1 / r) = mu .D ((n : ℝ) / r) 0 (1 / r) from rfl,
      muD_scale _ _ hr']
    have h := (Int.cast_le (R := ℝ)).mpr hD
    push_cast at h
    linarith
  | G =>
    rw [muG_scale' _ _ _ hr']
    have h := (Int.cast_le (R := ℝ)).mpr hG
    push_cast at h
    linarith
  | Q2 =>
    rw [muQ2_scale _ _ _ hr']
    have h := (Int.cast_le (R := ℝ)).mpr hQ2
    push_cast at h
    linarith
  | Q3 =>
    rw [muQ3_scale _ _ _ hr']
    have h := (Int.cast_le (R := ℝ)).mpr (hQ3 (q3_guard B n r w hr hpa hmem))
    push_cast at h
    linarith
  | R =>
    rw [muR_scale _ _ _ hr']
    have h := (Int.cast_le (R := ℝ)).mpr (hR (r_guard B n r w hr hpa hmem))
    push_cast at h
    linarith

/-- **Expected-value form of the two-part sampling** (Sadhu (5.4)–(5.6)): dividing the
sample count by `C(t,u) C(w,v)`, using `a₀ = C(w,2)` (clique edges), `a₀+a₁+a₂ = m ≥ r²μ`,
`a₁ + 2a₂ = Σ_{x ∉ Q} deg x ≥ t(r−1)`, the signs `f₁, f₂ ≥ 0`, `c₀ ≥ C_w`, and that `P_j`
is the largest of the `P_i`. -/
lemma clique_avg (t w u v : ℕ) (r μ I cr : ℝ) (a c : ℕ → ℕ) (j : ℕ)
    (hu : 4 ≤ u) (hut : u ≤ t) (hv : 4 ≤ v) (hvw : v ≤ w)
    (hf1 : (v : ℝ) * ((t : ℝ) - 1) ≤ ((u : ℝ) - 1) * w)
    (hf2 : ((u : ℝ) - 1) * w ≤ 2 * (v : ℝ) * ((t : ℝ) - 1))
    (ha0 : (a 0 : ℝ) = (w : ℝ) * ((w : ℝ) - 1) / 2)
    (hm : r ^ 2 * μ ≤ (a 0 : ℝ) + a 1 + a 2)
    (hS : (t : ℝ) * (r - 1) ≤ (a 1 : ℝ) + 2 * a 2)
    (hcr : ∑ i ∈ range 5, (c i : ℝ) = cr) (hc0 : Cw w ≤ c 0)
    (hjmax : ∀ i ≤ 4, P t w u v i ≤ P t w u v j)
    (hsamp : 5 * ∑ k ∈ range 3, (a k : ℝ) *
          (((t - k).choose (u - k) * (w - (2 - k)).choose (v - (2 - k)) : ℕ) : ℝ) -
        I * ((t.choose u * w.choose v : ℕ) : ℝ) ≤
      ∑ i ∈ range 5, (c i : ℝ) *
        (((t - i).choose (u - i) * (w - (4 - i)).choose (v - (4 - i)) : ℕ) : ℝ)) :
    5 * E0 t w u v r μ - I ≤ P t w u v j * cr - (P t w u v j - P t w u v 0) * Cw w := by
  have hN : (0 : ℝ) < ((t.choose u * w.choose v : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.choose_pos hut) (Nat.choose_pos hvw)
  have hdiv := div_le_div_of_nonneg_right hsamp hN.le
  rw [sub_div, mul_div_assoc, mul_div_assoc, div_self hN.ne', mul_one, sum_div, sum_div] at hdiv
  rw [sum_congr rfl (fun k hk => by
      rw [mul_div_assoc, ecnt_div t w u v k (by simp only [mem_range] at hk; omega) hu hut hv hvw] :
      ∀ k ∈ range 3, (a k : ℝ) *
          (((t - k).choose (u - k) * (w - (2 - k)).choose (v - (2 - k)) : ℕ) : ℝ) /
          ((t.choose u * w.choose v : ℕ) : ℝ) =
        (a k : ℝ) * (fallR u k * fallR v (2 - k) / (fallR t k * fallR w (2 - k))))] at hdiv
  rw [sum_congr rfl (fun i hi => by
      rw [mul_div_assoc, cnt_div t w u v i (by simp only [mem_range] at hi; omega) hu hut hv hvw] :
      ∀ i ∈ range 5, (c i : ℝ) *
          (((t - i).choose (u - i) * (w - (4 - i)).choose (v - (4 - i)) : ℕ) : ℝ) /
          ((t.choose u * w.choose v : ℕ) : ℝ) = (c i : ℝ) * P t w u v i)] at hdiv
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
    show (2 : ℕ) - 1 = 1 from rfl] at hdiv hcr
  -- the edge probabilities
  have ht4 : (4 : ℝ) ≤ t := by exact_mod_cast hu.trans hut
  have hw4 : (4 : ℝ) ≤ w := by exact_mod_cast hv.trans hvw
  have hu4 : (4 : ℝ) ≤ u := by exact_mod_cast hu
  have hv4 : (4 : ℝ) ≤ v := by exact_mod_cast hv
  have e0 : fallR u 0 * fallR v 2 / (fallR t 0 * fallR w 2) =
      (v : ℝ) * ((v : ℝ) - 1) / ((w : ℝ) * ((w : ℝ) - 1)) := by
    simp only [fallR_zero, fallR_two, one_mul]
  have e1 : fallR u 1 * fallR v 1 / (fallR t 1 * fallR w 1) =
      (u : ℝ) * v / ((w : ℝ) * t) := by
    simp only [fallR_one]; ring
  have e2 : fallR u 2 * fallR v 0 / (fallR t 2 * fallR w 0) =
      (u : ℝ) * ((u : ℝ) - 1) / ((t : ℝ) * ((t : ℝ) - 1)) := by
    simp only [fallR_zero, fallR_two, mul_one]
  rw [e0, e1, e2] at hdiv
  have hcl : (a 0 : ℝ) * ((v : ℝ) * ((v : ℝ) - 1) / ((w : ℝ) * ((w : ℝ) - 1))) =
      (v : ℝ) * ((v : ℝ) - 1) / 2 := by
    have hw0 : (w : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < w).ne'
    have hw1 : (w : ℝ) - 1 ≠ 0 := (by linarith : (0 : ℝ) < (w : ℝ) - 1).ne'
    rw [ha0]; field_simp <;> ring
  -- signs of `A − B` and `2B − A`
  have hAB : 0 ≤ (u : ℝ) * ((u : ℝ) - 1) / ((t : ℝ) * ((t : ℝ) - 1)) - (u : ℝ) * v / ((w : ℝ) * t) := by
    rw [sub_nonneg, div_le_div_iff₀ (mul_pos (by linarith) (by linarith))
      (mul_pos (by linarith) (by linarith))]
    have := mul_le_mul_of_nonneg_left hf1 (by positivity : (0 : ℝ) ≤ u * t)
    linarith
  have h2BA : 0 ≤ 2 * ((u : ℝ) * v / ((w : ℝ) * t)) -
      (u : ℝ) * ((u : ℝ) - 1) / ((t : ℝ) * ((t : ℝ) - 1)) := by
    rw [mul_div_assoc', sub_nonneg, div_le_div_iff₀ (mul_pos (by linarith) (by linarith))
      (mul_pos (by linarith) (by linarith))]
    have := mul_le_mul_of_nonneg_left hf2 (by positivity : (0 : ℝ) ≤ u * t)
    linarith
  have hedge : E0 t w u v r μ ≤ (a 0 : ℝ) * ((v : ℝ) * ((v : ℝ) - 1) / ((w : ℝ) * ((w : ℝ) - 1))) +
      (a 1 : ℝ) * ((u : ℝ) * v / ((w : ℝ) * t)) +
      (a 2 : ℝ) * ((u : ℝ) * ((u : ℝ) - 1) / ((t : ℝ) * ((t : ℝ) - 1))) := by
    rw [hcl]
    unfold E0
    have m1 := mul_le_mul_of_nonneg_left hS hAB
    have m2 := mul_le_mul_of_nonneg_left
      (show r ^ 2 * μ - (w : ℝ) * ((w : ℝ) - 1) / 2 ≤ (a 1 : ℝ) + a 2 by linarith) h2BA
    linarith
  -- the crossing side: `Σ cᵢ Pᵢ ≤ P_j cr − (P_j − P₀) c₀ ≤ P_j cr − (P_j − P₀) C_w`
  have p1 := mul_le_mul_of_nonneg_left (hjmax 1 (by norm_num)) (Nat.cast_nonneg (c 1))
  have p2 := mul_le_mul_of_nonneg_left (hjmax 2 (by norm_num)) (Nat.cast_nonneg (c 2))
  have p3 := mul_le_mul_of_nonneg_left (hjmax 3 (by norm_num)) (Nat.cast_nonneg (c 3))
  have p4 := mul_le_mul_of_nonneg_left (hjmax 4 (by norm_num)) (Nat.cast_nonneg (c 4))
  have p0 := mul_le_mul_of_nonneg_left hc0 (sub_nonneg.mpr (hjmax 0 (by norm_num)))
  rw [← hcr]
  linarith

end AlbertsonA

#print axioms AlbertsonA.legal_C
#print axioms AlbertsonA.index_graph
#print axioms AlbertsonA.mu_le
#print axioms AlbertsonA.clique_avg
