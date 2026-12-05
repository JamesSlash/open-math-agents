/-
# Bounded range (Sadhu, §5.2): the algebra of the ordinary test and of the guards

At a graph point `(ρ, β, x) = (n/r, w/r, 1/r)` of an `r`-critical graph on `n` vertices with
clique number `w`:

* `ordinary_identity`, `ordinary_real`: `r⁴ F_s(μ)` is `(s)₄ ×` the ordinary sampling
  inequality (5.1) (Sadhu Lemma 2.3 with BK 4(b) rounded); `F_s > 0` contradicts
  `cr ≤ r⁴T(1/r)` once `m ≥ r²μ`.
* `mu*_scale`: `r² μ_tag` is the corresponding integer edge bound (minimum degree, Gallai,
  Sadhu Theorem 3.4).
* `q3_guard`, `r_guard`, `legal_F`: the certificate's guards (`primAvail`, `legal`) give the side
  conditions `D ≥ 2w`, `D ≤ w` and `s ≤ n` at graph points of the box.
-/
import AlbertsonCert.Boxes

namespace AlbertsonA

open AlbertsonCert

/-! ### The ordinary test -/

/-- `r⁴ F_s(μ; n/r, 1/r)`, with `M = r² μ`. -/
lemma ordinary_identity (n r M μ : ℝ) (s I : ℕ) (hr : r ≠ 0) (hM : M = r ^ 2 * μ) :
    r ^ 4 * ordinaryPoly s I μ (n / r) (1 / r) =
      5 * ((s : ℝ) * ((s : ℝ) - 1)) * M * ((n - 2) * (n - 3)) -
        (I : ℝ) * (n * (n - 1) * (n - 2) * (n - 3)) -
        ((s : ℝ) * ((s : ℝ) - 1) * ((s : ℝ) - 2) * ((s : ℝ) - 3)) * (r ^ 4 * target (1 / r)) := by
  subst hM
  simp only [ordinaryPoly, target]
  field_simp

/-- **Ordinary sample** (Sadhu (5.1)/(eq:ordinary-polynomial)): the sampling bound with
intercept `I` on `s`-vertex samples, `m ≥ r² μ` and `cr ≤ r⁴ T(1/r)` force `F_s ≤ 0`. -/
lemma ordinary_real (n r m cr μ : ℝ) (s I : ℕ) (hs : 4 ≤ s) (hn : 4 ≤ n) (hr : 0 < r)
    (hm : r ^ 2 * μ ≤ m)
    (hsamp : 5 * m * ((n - 2) * (n - 3)) / (((s : ℝ) - 2) * ((s : ℝ) - 3)) -
      (I : ℝ) / ((s : ℝ) - 2) * (n * (n - 1) * (n - 2) * (n - 3)) /
        ((s : ℝ) * ((s : ℝ) - 1) * ((s : ℝ) - 3)) ≤ cr)
    (hcr : cr ≤ r ^ 4 * target (1 / r)) (hF : 0 < ordinaryPoly s I μ (n / r) (1 / r)) :
    False := by
  have hsR : (4 : ℝ) ≤ s := by exact_mod_cast hs
  have hid := ordinary_identity n r _ μ s I hr.ne' rfl
  have h2 : 0 < (s : ℝ) - 2 := by linarith
  have h3 : 0 < (s : ℝ) - 3 := by linarith
  have h1 : 0 < (s : ℝ) - 1 := by linarith
  have h0 : 0 < (s : ℝ) := by linarith
  have hn23 : 0 < (n - 2) * (n - 3) := by
    have : 0 < n - 3 := by linarith
    have : 0 < n - 2 := by linarith
    positivity
  have hS4 : 0 < (s : ℝ) * ((s : ℝ) - 1) * ((s : ℝ) - 2) * ((s : ℝ) - 3) := by positivity
  -- clear the denominators of the sampling bound
  have hsamp' : 5 * ((s : ℝ) * ((s : ℝ) - 1)) * m * ((n - 2) * (n - 3)) -
      (I : ℝ) * (n * (n - 1) * (n - 2) * (n - 3)) ≤
        ((s : ℝ) * ((s : ℝ) - 1) * ((s : ℝ) - 2) * ((s : ℝ) - 3)) * cr := by
    have e : 5 * ((s : ℝ) * ((s : ℝ) - 1)) * m * ((n - 2) * (n - 3)) -
        (I : ℝ) * (n * (n - 1) * (n - 2) * (n - 3)) =
        ((s : ℝ) * ((s : ℝ) - 1) * ((s : ℝ) - 2) * ((s : ℝ) - 3)) *
          (5 * m * ((n - 2) * (n - 3)) / (((s : ℝ) - 2) * ((s : ℝ) - 3)) -
            (I : ℝ) / ((s : ℝ) - 2) * (n * (n - 1) * (n - 2) * (n - 3)) /
              ((s : ℝ) * ((s : ℝ) - 1) * ((s : ℝ) - 3))) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hsamp hS4.le
  have hmm : 5 * ((s : ℝ) * ((s : ℝ) - 1)) * (r ^ 2 * μ) * ((n - 2) * (n - 3)) ≤
      5 * ((s : ℝ) * ((s : ℝ) - 1)) * m * ((n - 2) * (n - 3)) := by
    have hc : 0 ≤ 5 * ((s : ℝ) * ((s : ℝ) - 1)) := by positivity
    have := mul_le_mul_of_nonneg_left hm hc
    exact mul_le_mul_of_nonneg_right this hn23.le
  have hcr' := mul_le_mul_of_nonneg_left hcr hS4.le
  have : r ^ 4 * ordinaryPoly s I μ (n / r) (1 / r) ≤ 0 := by
    rw [hid]; linarith
  have := mul_pos (by positivity : (0 : ℝ) < r ^ 4) hF
  linarith

/-- Integrality: BK 4(b) on `s` vertices, `cr ≥ 5m − 203(s−2)/9`, gives
`cr ≥ 5m − ⌊203(s−2)/9⌋`. -/
lemma bk_floor (s m cr : ℕ) (hs : 2 ≤ s)
    (h : (5 : ℝ) * m - 203 / 9 * ((s : ℝ) - 2) ≤ cr) :
    (5 : ℝ) * m - (bkFloor 203 9 s : ℝ) ≤ cr := by
  have h9 : 9 * (5 * m) ≤ 9 * cr + 203 * (s - 2) := by
    have : ((9 * (5 * m) : ℕ) : ℝ) ≤ ((9 * cr + 203 * (s - 2) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hs]; linarith
    exact_mod_cast this
  have hle : 5 * m ≤ cr + bkFloor 203 9 s := by
    unfold bkFloor
    omega
  have : ((5 * m : ℕ) : ℝ) ≤ ((cr + bkFloor 203 9 s : ℕ) : ℝ) := by exact_mod_cast hle
  push_cast at this
  linarith

/-! ### Edge primitives at graph points -/

lemma muD_scale (n r : ℝ) (hr : r ≠ 0) :
    r ^ 2 * mu .D (n / r) 0 (1 / r) = n * (r - 1) / 2 := by
  simp only [mu]; field_simp

lemma muG_scale' (n r β : ℝ) (hr : r ≠ 0) :
    r ^ 2 * mu .G (n / r) β (1 / r) = (-n ^ 2 + 4 * n * r - 2 * r ^ 2 - n - 2) / 2 := by
  simp only [mu]; field_simp

lemma muQ2_scale (n r w : ℝ) (hr : r ≠ 0) :
    r ^ 2 * mu .Q2 (n / r) (w / r) (1 / r) =
      (3 * r ^ 2 - (3 * r - n) ^ 2 + 2 * (3 * r - n) * w - 2 * w ^ 2 - 6 * r) / 2 := by
  simp only [mu]; field_simp; ring

lemma muQ3_scale (n r w : ℝ) (hr : r ≠ 0) :
    r ^ 2 * mu .Q3 (n / r) (w / r) (1 / r) =
      (3 * r ^ 2 + (3 * r - n) ^ 2 - 6 * (3 * r - n) * w + 6 * w ^ 2 - 6 * r) / 2 := by
  simp only [mu]; field_simp; ring

lemma muR_scale (n r w : ℝ) (hr : r ≠ 0) :
    r ^ 2 * mu .R (n / r) (w / r) (1 / r) =
      (3 * r * (r - 1) - w * (3 * r - n) - 4 * w + 3 * (3 * r - n) - 3) / 2 := by
  simp only [mu]; field_simp; ring

/-! ### Guards at graph points -/

/-- `primAvail · .Q3` gives `D = 3r − n ≥ 2w` at every graph point of the box. -/
lemma q3_guard (B : Box) (n r w : ℕ) (hr : 0 < r) (hpa : primAvail B .Q3)
    (hm : B.Mem ((n : ℝ) / r) ((w : ℝ) / r) (1 / r)) : 2 * (w : ℤ) ≤ 3 * r - n := by
  obtain ⟨⟨-, hρ⟩, ⟨-, hβ⟩, ⟨hx, -⟩⟩ := hm
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  simp only [primAvail] at hpa
  -- `3 − ρ − 2β > −x`, i.e. `3r − n − 2w > −1`
  have key : -(1 / (r : ℝ)) < 3 - (n : ℝ) / r - 2 * ((w : ℝ) / r) := by
    rcases hpa with h | h
    · have h' : (0 : ℝ) ≤ 3 - ((B.r.hi : ℚ) : ℝ) - 2 * ((B.b.hi : ℚ) : ℝ) := by exact_mod_cast h
      have : (0 : ℝ) < 1 / r := by positivity
      linarith
    · have h' : -((B.x.lo : ℚ) : ℝ) < 3 - ((B.r.hi : ℚ) : ℝ) - 2 * ((B.b.hi : ℚ) : ℝ) := by
        exact_mod_cast h
      linarith
  have : -(1 : ℝ) < 3 * r - n - 2 * w := by
    have e1 : -(1 / (r : ℝ)) = (-1) / r := by ring
    have e : 3 - (n : ℝ) / r - 2 * ((w : ℝ) / r) = (3 * r - n - 2 * w) / r := by field_simp
    rw [e1, e, div_lt_div_iff_of_pos_right hrR] at key
    exact key
  have : (-1 : ℤ) < 3 * r - n - 2 * w := by exact_mod_cast this
  omega

/-- `primAvail · .R` gives `D = 3r − n ≤ w` at every graph point of the box. -/
lemma r_guard (B : Box) (n r w : ℕ) (hr : 0 < r) (hpa : primAvail B .R)
    (hm : B.Mem ((n : ℝ) / r) ((w : ℝ) / r) (1 / r)) : 3 * (r : ℤ) - n ≤ w := by
  obtain ⟨⟨hρ, -⟩, ⟨hβ, -⟩, ⟨hx, -⟩⟩ := hm
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  simp only [primAvail] at hpa
  have key : 3 - (n : ℝ) / r - (w : ℝ) / r < 1 / (r : ℝ) := by
    rcases hpa with h | h
    · have h' : 3 - ((B.r.lo : ℚ) : ℝ) - ((B.b.lo : ℚ) : ℝ) ≤ 0 := by exact_mod_cast h
      have : (0 : ℝ) < 1 / r := by positivity
      linarith
    · have h' : 3 - ((B.r.lo : ℚ) : ℝ) - ((B.b.lo : ℚ) : ℝ) < ((B.x.lo : ℚ) : ℝ) := by
        exact_mod_cast h
      linarith
  have : 3 * (r : ℝ) - n - w < 1 := by
    have e : 3 - (n : ℝ) / r - (w : ℝ) / r = (3 * r - n - w) / r := by field_simp
    rw [e, div_lt_div_iff_of_pos_right hrR] at key
    exact key
  have : (3 * r - n - w : ℤ) < 1 := by exact_mod_cast this
  omega

/-- `legal` for an ordinary witness gives `4 ≤ s ≤ n` at every graph point of the box. -/
lemma legal_F (B : Box) (w : Witness) (hk : w.kind = .F) (n r : ℕ) (hr : 0 < r)
    (hl : legal B w) (ρ β : ℝ) (hρ : ρ = (n : ℝ) / r)
    (hm : B.Mem ρ β (1 / r)) : 4 ≤ w.p ∧ w.p ≤ n := by
  unfold legal at hl
  rw [hk] at hl
  obtain ⟨h4, -, hsx⟩ := hl
  refine ⟨h4, ?_⟩
  obtain ⟨⟨hρlo, -⟩, -, ⟨-, hxhi⟩⟩ := hm
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hsx' : (w.p : ℝ) * ((B.x.hi : ℚ) : ℝ) ≤ ((B.r.lo : ℚ) : ℝ) := by exact_mod_cast hsx
  have hp0 : (0 : ℝ) ≤ w.p := by positivity
  have : (w.p : ℝ) * (1 / r) ≤ (n : ℝ) / r := by
    have := mul_le_mul_of_nonneg_left hxhi hp0
    rw [← hρ]; linarith
  have : (w.p : ℝ) ≤ n := by
    rw [mul_one_div, div_le_div_iff_of_pos_right hrR] at this; exact this
  exact_mod_cast this

end AlbertsonA

#print axioms AlbertsonA.ordinary_real
#print axioms AlbertsonA.bk_floor
#print axioms AlbertsonA.q3_guard
#print axioms AlbertsonA.r_guard
#print axioms AlbertsonA.legal_F
