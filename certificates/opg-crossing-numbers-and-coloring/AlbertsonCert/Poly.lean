/-
Exact integer polynomials in three variables, computable inside the Lean kernel.

Part of the Lean verification of the numerical certificates in
A. Sadhu, "A Proof of Albertson's Conjecture" (arXiv:2609.01682v3) and the accompanying
verification archive (Zenodo record 23304827, concept DOI 10.5281/zenodo.22719759).
The certificate itself is Sadhu's; this file only provides the arithmetic used to check it.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

namespace AlbertsonCert

/-- An exponent vector in three variables. -/
abbrev Mono := ℕ × ℕ × ℕ

/-- A sparse integer polynomial in three variables: a list of (exponent, coefficient) terms.
Repeated monomials are allowed; the value is the sum of all terms. -/
abbrev IPoly := List (Mono × ℤ)

/-- Value of a single term at a real point. -/
noncomputable def termVal (t : Mono × ℤ) (x y z : ℝ) : ℝ :=
  (t.2 : ℝ) * x ^ t.1.1 * y ^ t.1.2.1 * z ^ t.1.2.2

/-- Real value of a polynomial. -/
noncomputable def IPoly.eval : IPoly → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | t :: P, x, y, z => termVal t x y z + IPoly.eval P x y z

namespace IPoly

@[simp] lemma eval_nil (x y z : ℝ) : IPoly.eval [] x y z = 0 := rfl
@[simp] lemma eval_cons (t : Mono × ℤ) (P : IPoly) (x y z : ℝ) :
    IPoly.eval (t :: P) x y z = termVal t x y z + IPoly.eval P x y z := rfl

/-- Add a term, merging it with an existing term with the same monomial. -/
def addTerm (t : Mono × ℤ) : IPoly → IPoly
  | [] => [t]
  | s :: P => if s.1 == t.1 then (s.1, s.2 + t.2) :: P else s :: addTerm t P

lemma eval_addTerm (t : Mono × ℤ) (P : IPoly) (x y z : ℝ) :
    (addTerm t P).eval x y z = termVal t x y z + P.eval x y z := by
  induction P with
  | nil => simp [addTerm]
  | cons s P ih =>
    unfold addTerm
    split_ifs with h
    · have h' : s.1 = t.1 := by simpa using h
      simp only [eval_cons, termVal, h']
      push_cast; ring
    · simp only [eval_cons, ih]; ring

/-- Polynomial addition. -/
def add (P Q : IPoly) : IPoly := Q.foldr addTerm P

lemma eval_add (P Q : IPoly) (x y z : ℝ) :
    (add P Q).eval x y z = P.eval x y z + Q.eval x y z := by
  unfold add
  induction Q with
  | nil => simp
  | cons s Q ih => simp only [List.foldr_cons, eval_addTerm, ih, eval_cons]; ring

/-- Multiply a polynomial by a single term. -/
def mulTerm (t : Mono × ℤ) (Q : IPoly) : IPoly :=
  Q.map fun s => ((t.1.1 + s.1.1, t.1.2.1 + s.1.2.1, t.1.2.2 + s.1.2.2), t.2 * s.2)

lemma eval_mulTerm (t : Mono × ℤ) (Q : IPoly) (x y z : ℝ) :
    (mulTerm t Q).eval x y z = termVal t x y z * Q.eval x y z := by
  unfold mulTerm
  induction Q with
  | nil => simp
  | cons s Q ih =>
    simp only [List.map_cons, eval_cons, ih, termVal]
    push_cast; ring

/-- Polynomial multiplication. -/
def mul (P Q : IPoly) : IPoly := P.foldr (fun t acc => add acc (mulTerm t Q)) []

lemma eval_mul (P Q : IPoly) (x y z : ℝ) :
    (mul P Q).eval x y z = P.eval x y z * Q.eval x y z := by
  unfold mul
  induction P with
  | nil => simp
  | cons s P ih => simp only [List.foldr_cons, eval_add, ih, eval_mulTerm, eval_cons]; ring

def const (c : ℤ) : IPoly := [((0, 0, 0), c)]
def V0 : IPoly := [((1, 0, 0), 1)]
def V1 : IPoly := [((0, 1, 0), 1)]
def V2 : IPoly := [((0, 0, 1), 1)]

def neg (P : IPoly) : IPoly := P.map fun s => (s.1, -s.2)
def sub (P Q : IPoly) : IPoly := add P (neg Q)
def smul (c : ℤ) (P : IPoly) : IPoly := P.map fun s => (s.1, c * s.2)
def pow (P : IPoly) : ℕ → IPoly
  | 0 => const 1
  | n + 1 => mul (pow P n) P

/-- Drop zero terms (does not change the value). -/
def clean (P : IPoly) : IPoly := P.filter fun s => s.2 != 0

@[simp] lemma eval_const (c : ℤ) (x y z : ℝ) : (const c).eval x y z = c := by
  simp [const, termVal]
@[simp] lemma eval_V0 (x y z : ℝ) : V0.eval x y z = x := by simp [V0, termVal]
@[simp] lemma eval_V1 (x y z : ℝ) : V1.eval x y z = y := by simp [V1, termVal]
@[simp] lemma eval_V2 (x y z : ℝ) : V2.eval x y z = z := by simp [V2, termVal]

@[simp] lemma eval_neg (P : IPoly) (x y z : ℝ) : (neg P).eval x y z = - P.eval x y z := by
  unfold neg
  induction P with
  | nil => simp
  | cons s P ih => simp only [List.map_cons, eval_cons, ih, termVal]; push_cast; ring

@[simp] lemma eval_sub (P Q : IPoly) (x y z : ℝ) :
    (sub P Q).eval x y z = P.eval x y z - Q.eval x y z := by
  simp [sub, eval_add]; ring

@[simp] lemma eval_smul (c : ℤ) (P : IPoly) (x y z : ℝ) :
    (smul c P).eval x y z = c * P.eval x y z := by
  unfold smul
  induction P with
  | nil => simp
  | cons s P ih => simp only [List.map_cons, eval_cons, ih, termVal]; push_cast; ring

@[simp] lemma eval_pow (P : IPoly) (n : ℕ) (x y z : ℝ) :
    (pow P n).eval x y z = P.eval x y z ^ n := by
  induction n with
  | zero => simp [pow]
  | succ n ih => simp [pow, eval_mul, ih, pow_succ]

lemma eval_clean (P : IPoly) (x y z : ℝ) : (clean P).eval x y z = P.eval x y z := by
  unfold clean
  induction P with
  | nil => simp
  | cons s P ih =>
    by_cases h : s.2 = 0
    · simp [h, ih, termVal]
    · simp [h, ih]

attribute [simp] eval_add eval_mul

instance : Add IPoly := ⟨add⟩
instance : Mul IPoly := ⟨mul⟩
instance : Sub IPoly := ⟨sub⟩
instance : Neg IPoly := ⟨neg⟩

end IPoly
end AlbertsonCert
