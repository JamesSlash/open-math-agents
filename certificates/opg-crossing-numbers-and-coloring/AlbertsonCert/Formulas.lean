/-
The test polynomials of Sadhu's certificate, as real functions, together with exact
integer-coefficient builders whose values are proved equal to (positive multiples of) them.

The formulas are transcribed from A. Sadhu, "A Proof of Albertson's Conjecture"
(arXiv:2609.01682v3, Sections 4-5 and Appendix A) and from `sampling.py` in the verification
archive (Zenodo record 23304827). Coordinates: `ρ = n/r`, `β = w/r`, `x = 1/r`
(bounded range); `(y, x, θ)` for the large range.
-/
import AlbertsonCert.Bernstein

namespace AlbertsonCert
open IPoly

/-! ### The paper's functions (real-valued) -/

/-- `T(x) = (1-x)²(1-3x)²/64 - x⁴`, so that `Z̄(r) - 1 = r⁴ T(1/r)`. -/
noncomputable def target (x : ℝ) : ℝ := (1 - x) ^ 2 * (1 - 3 * x) ^ 2 / 64 - x ^ 4

/-- The five normalised edge-bound primitives `μ = m/r²` (paper: `μ_D, μ_G, μ₂, μ₃, μ_R`). -/
inductive Tag | D | G | Q2 | Q3 | R
deriving DecidableEq, Repr

/-- The edge primitive `μ_tag(ρ, β, x)`. -/
noncomputable def mu : Tag → ℝ → ℝ → ℝ → ℝ
  | .D, ρ, _, x => ρ * (1 - x) / 2
  | .G, ρ, _, x => (-ρ ^ 2 + 4 * ρ - 2 - ρ * x - 2 * x ^ 2) / 2
  | .Q2, ρ, β, x => (3 - (3 - ρ) ^ 2 + 2 * β * (3 - ρ) - 2 * β ^ 2) / 2 - 3 * x
  | .Q3, ρ, β, x => (3 + (3 - ρ) ^ 2 - 6 * β * (3 - ρ) + 6 * β ^ 2) / 2 - 3 * x
  | .R, ρ, β, x => (3 - β * (3 - ρ)) / 2 - (3 / 2 + 2 * β - 3 / 2 * (3 - ρ)) * x - 3 / 2 * x ^ 2

/-- Ordinary sampling test polynomial (paper (5.1), multiplied by `(n)₄/r⁴`):
`5 (s)₂ μ (ρ-2x)(ρ-3x) - I ρ(ρ-x)(ρ-2x)(ρ-3x) - (s)₄ T(x)` with `I = ⌊K (s-2)⌋`. -/
noncomputable def ordinaryPoly (s I : ℕ) (m ρ x : ℝ) : ℝ :=
  5 * ((s : ℝ) * (s - 1)) * m * (ρ - 2 * x) * (ρ - 3 * x)
    - (I : ℝ) * (ρ * (ρ - x) * (ρ - 2 * x) * (ρ - 3 * x))
    - ((s : ℝ) * (s - 1) * (s - 2) * (s - 3)) * target x

/-- `(D̄_j, den̄_j)` in the maximum-clique test (paper Lemma 5.1 / Appendix A). -/
noncomputable def cliquePair (j : ℕ) (ρ β x : ℝ) : ℝ × ℝ :=
  if j = 2 then (β - x, 1)
  else if j = 3 then (ρ - β - 2 * x, 1)
  else if j = 4 then ((ρ - β - 2 * x) * (ρ - β - 3 * x), β)
  else (0, 0)

/-- Falling factorial `(a)_k` as a real number. -/
noncomputable def fallR (a : ℕ) (k : ℕ) : ℝ := ∏ i ∈ Finset.range k, ((a : ℝ) - i)

/-- Maximum-clique sampling test polynomial with index `j` (paper Lemma 5.1, cleared of the
positive denominator `h Δ D_j`), for `u` sampled vertices outside and `v` inside the clique. -/
noncomputable def cliquePoly (j u v I : ℕ) (m ρ β x : ℝ) : ℝ :=
  let g := ρ - β
  let den := β * g * (g - x)
  let f1 := ((u : ℝ) + v - 1) * β - v * ρ + v * x
  let f2 := 2 * (v : ℝ) * ρ - ((u : ℝ) + 2 * v - 1) * β - 2 * v * x
  let en := (v : ℝ) * (v - 1) / 2 * den + u * f1 * g * (1 - x) + u * f2 * (m - β * (β - x) / 2)
  let ln := 5 * en - (I : ℝ) * den
  let b4 := β * (β - x) * (β - 2 * x) * (β - 3 * x)
  let h := 80 * (β - 6 * x)
  let q := β - 7 * x
  let dj := (cliquePair j ρ β x).1
  let dn := (cliquePair j ρ β x).2
  h * dj * ln - fallR v 4 * q * den * dj - fallR u j * fallR v (4 - j) * dn * (h * target x - b4 * q)

/-- Large-range polynomial `H(y, x, θ)` (paper Section 5.3) with BK constant `K = kn/kd`. -/
noncomputable def largePoly (kn kd : ℕ) (y x θ : ℝ) : ℝ :=
  let z := 12 + θ * y
  5 / 2 * (1 - x) * z * (z - y) * (1 - 2 * x * y) * (1 - 3 * x * y)
    - ((kn : ℝ) / kd) * (z - 2 * y) * ((1 - x * y) * (1 - 2 * x * y) * (1 - 3 * x * y))
    - y * z * (z - y) * (z - 2 * y) * (z - 3 * y) * target x

/-- `⌊kn (s-2) / kd⌋` (for `s ≥ 2`), the rounded BK intercept. -/
def bkFloor (kn kd s : ℕ) : ℕ := kn * (s - 2) / kd

/-! ### Integer builders -/

/-- `c` as a constant polynomial. -/
abbrev C (c : ℤ) : IPoly := const c

/-- `64 T(v)` for a variable polynomial `v`. -/
def target64 (v : IPoly) : IPoly :=
  sub (mul (pow (sub (C 1) v) 2) (pow (sub (C 1) (smul 3 v)) 2)) (smul 64 (pow v 4))

/-- `2 μ_tag`. -/
def mu2 : Tag → IPoly
  | .D => mul V0 (sub (C 1) V2)
  | .G => sub (sub (sub (add (neg (pow V0 2)) (smul 4 V0)) (C 2)) (mul V0 V2)) (smul 2 (pow V2 2))
  | .Q2 => let d := sub (C 3) V0
      sub (add (sub (C 3) (pow d 2)) (smul 2 (mul V1 d))) (add (smul 2 (pow V1 2)) (smul 6 V2))
  | .Q3 => let d := sub (C 3) V0
      sub (add (sub (add (C 3) (pow d 2)) (smul 6 (mul V1 d))) (smul 6 (pow V1 2))) (smul 6 V2)
  | .R => let d := sub (C 3) V0
      sub (sub (sub (C 3) (mul V1 d)) (mul (sub (add (C 3) (smul 4 V1)) (smul 3 d)) V2))
        (smul 3 (pow V2 2))

/-- Falling factorial as an integer. -/
def fallZ (a : ℕ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => fallZ a k * ((a : ℤ) - k)

/-- `128 ×` ordinary test, given `m2 = 2μ`. -/
def ordinaryIP (s I : ℕ) (m2 : IPoly) : IPoly :=
  let r2 := sub V0 (smul 2 V2)
  let r3 := sub V0 (smul 3 V2)
  let den := mul (mul (mul V0 (sub V0 V2)) r2) r3
  clean (sub (sub (smul (320 * fallZ s 2) (mul (mul m2 r2) r3)) (smul (128 * I) den))
    (smul (2 * fallZ s 4) (target64 V2)))

/-- `(D̄_j, den̄_j)` as polynomials. -/
def cliquePairIP (j : ℕ) : IPoly × IPoly :=
  let g := sub V0 V1
  if j = 2 then (sub V1 V2, C 1)
  else if j = 3 then (sub g (smul 2 V2), C 1)
  else if j = 4 then (mul (sub g (smul 2 V2)) (sub g (smul 3 V2)), V1)
  else ([], [])

/-- `128 ×` clique test, given `m2 = 2μ`. -/
def cliqueIP (j u v I : ℕ) (m2 : IPoly) : IPoly :=
  let g := sub V0 V1
  let den := mul (mul V1 g) (sub g V2)
  let f1 := add (sub (smul ((u : ℤ) + v - 1) V1) (smul v V0)) (smul v V2)
  let f2 := sub (sub (smul (2 * (v : ℤ)) V0) (smul ((u : ℤ) + 2 * v - 1) V1)) (smul (2 * (v : ℤ)) V2)
  -- en2 = 2 en
  let en2 := add (add (smul ((v : ℤ) * (v - 1)) den) (smul (2 * (u : ℤ)) (mul (mul f1 g) (sub (C 1) V2))))
      (smul u (mul f2 (sub m2 (mul V1 (sub V1 V2)))))
  -- ln2 = 2 ln
  let ln2 := sub (smul 5 en2) (smul (2 * (I : ℤ)) den)
  let b4 := mul (mul (mul V1 (sub V1 V2)) (sub V1 (smul 2 V2))) (sub V1 (smul 3 V2))
  let h := smul 80 (sub V1 (smul 6 V2))
  let q := sub V1 (smul 7 V2)
  let dj := (cliquePairIP j).1
  let dn := (cliquePairIP j).2
  clean (sub (sub (smul 64 (mul (mul h dj) ln2)) (smul (128 * fallZ v 4) (mul (mul q den) dj)))
    (smul (fallZ u j * fallZ v (4 - j)) (mul dn (sub (smul 2 (mul h (target64 V2))) (smul 128 (mul b4 q))))))

/-- `128 kd ×` large-range polynomial, variables `(y, x, θ) = (V0, V1, V2)`. -/
def largeIP (kn kd : ℕ) : IPoly :=
  let y := V0
  let x := V1
  let z := add (C 12) (mul V2 V0)
  let p1 := sub (C 1) (mul x y)
  let p2 := sub (C 1) (smul 2 (mul x y))
  let p3 := sub (C 1) (smul 3 (mul x y))
  clean (sub (sub (smul (320 * (kd : ℤ)) (mul (mul (mul (mul (sub (C 1) x) z) (sub z y)) p2) p3))
      (smul (128 * (kn : ℤ)) (mul (sub z (smul 2 y)) (mul (mul p1 p2) p3))))
    (smul (2 * (kd : ℤ)) (mul (mul (mul (mul (mul y z) (sub z y)) (sub z (smul 2 y)))
      (sub z (smul 3 y))) (target64 x))))

/-! ### Value lemmas -/

attribute [local simp] eval_const eval_V0 eval_V1 eval_V2 eval_neg eval_sub eval_smul eval_pow
  eval_add eval_mul eval_clean

lemma eval_target64 (v : IPoly) (a b c : ℝ) :
    (target64 v).eval a b c = 64 * target (v.eval a b c) := by
  simp [target64, target]; ring

lemma eval_mu2 (t : Tag) (ρ β x : ℝ) : (mu2 t).eval ρ β x = 2 * mu t ρ β x := by
  cases t <;> simp [mu2, mu] <;> ring

lemma cast_fallZ (a k : ℕ) : ((fallZ a k : ℤ) : ℝ) = fallR a k := by
  induction k with
  | zero => simp [fallZ, fallR]
  | succ k ih => simp [fallZ, fallR, Finset.prod_range_succ, ih]

lemma eval_ordinaryIP (s I : ℕ) (m2 : IPoly) (ρ β x : ℝ) :
    (ordinaryIP s I m2).eval ρ β x = 128 * ordinaryPoly s I (m2.eval ρ β x / 2) ρ x := by
  simp only [ordinaryIP, eval_clean, eval_sub, eval_smul, eval_mul, eval_V0, eval_V2,
    eval_target64, ordinaryPoly]
  push_cast
  simp only [cast_fallZ, fallR, Finset.prod_range_succ, Finset.prod_range_zero]
  ring

lemma eval_cliqueIP (j u v I : ℕ) (m2 : IPoly) (ρ β x : ℝ) :
    (cliqueIP j u v I m2).eval ρ β x = 128 * cliquePoly j u v I (m2.eval ρ β x / 2) ρ β x := by
  have hp : ((cliquePairIP j).1.eval ρ β x, (cliquePairIP j).2.eval ρ β x) = cliquePair j ρ β x := by
    unfold cliquePairIP cliquePair
    split_ifs <;> simp
  have h1 : (cliquePairIP j).1.eval ρ β x = (cliquePair j ρ β x).1 := by rw [← hp]
  have h2 : (cliquePairIP j).2.eval ρ β x = (cliquePair j ρ β x).2 := by rw [← hp]
  simp only [cliqueIP, cliquePoly, eval_clean, eval_sub, eval_smul, eval_mul, eval_add, eval_V0,
    eval_V1, eval_V2, eval_const, eval_target64, h1, h2]
  push_cast
  simp only [cast_fallZ]
  ring

lemma eval_largeIP (kn kd : ℕ) (hkd : 0 < kd) (y x θ : ℝ) :
    (largeIP kn kd).eval y x θ = 128 * kd * largePoly kn kd y x θ := by
  simp only [largeIP, largePoly, eval_clean, eval_sub, eval_smul, eval_mul, eval_add, eval_V0,
    eval_V1, eval_V2, eval_const, eval_target64]
  push_cast
  have : (kd : ℝ) ≠ 0 := by positivity
  field_simp
  ring

end AlbertsonCert
