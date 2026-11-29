/-
# Parity-level data of a good drawing of K_{5,n} and its abstract consequences

`KP α`: rotation indices `π u`, positions `γ i u` of white vertices in the rotation at black `i`,
and crossing counts `X u v q` (`q < 10` a black pair `(i,j)`: crossings of `ui` with `vj` plus
`uj` with `vi`), subject to the K_{2,3} parity law for white pairs (`lawW`) and black pairs
(`lawB`). From `lawW` and the finite tables we get the fields `ge`, `par` of `KD`.
-/
import AlbertsonK.KComb2

open Finset AlbertsonK.KTab

namespace AlbertsonK

def maskL : List Bool → ℕ
  | [] => 0
  | b :: l => Nat.bit b (maskL l)

lemma testBit_maskL : ∀ (l : List Bool) (k : ℕ), (maskL l).testBit k = l.getD k false
  | [], k => by simp [maskL]
  | b :: l, 0 => by simp [maskL]
  | b :: l, k + 1 => by simp [maskL, Nat.testBit_bit_succ, testBit_maskL l k]

lemma maskL_lt : ∀ l : List Bool, maskL l < 2 ^ l.length
  | [] => by simp [maskL]
  | b :: l => by
    have := maskL_lt l
    simp only [maskL, List.length_cons, pow_succ]
    cases b <;> simp [Nat.bit] <;> omega

/-- Parity mask of a crossing-count vector. -/
def pm (x : ℕ → ℕ) : ℕ := maskL ((List.range 10).map fun q => decide (x q % 2 = 1))

lemma pm_lt (x : ℕ → ℕ) : pm x < 1024 := by
  have := maskL_lt ((List.range 10).map fun q => decide (x q % 2 = 1)); unfold pm; simpa using this

lemma bit_pm (x : ℕ → ℕ) {q : ℕ} (hq : q < 10) : bit (pm x) q = decide (x q % 2 = 1) := by
  simp [bit, pm, testBit_maskL, List.getD_eq_getElem?_getD, hq]

lemma lsum (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

lemma wt_pm (x : ℕ → ℕ) : wt (pm x) = ∑ k ∈ range 10, x k % 2 := by
  rw [wt, lsum]
  refine sum_congr rfl fun k hk => ?_
  rw [bit_pm x (mem_range.1 hk)]
  rcases Nat.mod_two_eq_zero_or_one (x k) with h | h <;> simp [h]

lemma wt_le (x : ℕ → ℕ) : wt (pm x) ≤ ∑ k ∈ range 10, x k := by
  rw [wt_pm]; exact sum_le_sum fun k _ => Nat.mod_le _ _

lemma wt_par (x : ℕ → ℕ) : (∑ k ∈ range 10, x k) % 2 = wt (pm x) % 2 := by
  rw [wt_pm, Finset.sum_nat_mod]

lemma xor3 (a b c : ℕ) : (decide (a % 2 = 1) ^^ decide (b % 2 = 1) ^^ decide (c % 2 = 1)) =
    decide ((a + b + c) % 2 = 1) := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;>
  simp [ha, hb, hc, Nat.add_mod] <;> omega

def tq (t : ℕ) : ℕ × ℕ × ℕ := tpairs.getD t (0, 0, 0)

lemma tq_lt {t : ℕ} (ht : t < 10) : (tq t).1 < 10 ∧ (tq t).2.1 < 10 ∧ (tq t).2.2 < 10 := by
  interval_cases t <;> decide

/-- Bridge from the natural form of the parity law to the table form. -/
lemma lawE_pm (r s : Fin 24) (x : ℕ → ℕ)
    (h : ∀ t < 10, (x (tq t).1 + x (tq t).2.1 + x (tq t).2.2) % 2 =
      if bit (ov r) t = bit (ov s) t then 1 else 0) :
    lawE (E r s) (pm x) = true := by
  unfold lawE
  rw [List.all_eq_true]
  intro t ht
  rw [List.mem_range] at ht
  obtain ⟨h1, h2, h3⟩ := tq_lt ht
  show ((bit (pm x) (tq t).1 ^^ bit (pm x) (tq t).2.1 ^^ bit (pm x) (tq t).2.2) ==
    !(bit (E r s) t)) = true
  rw [bit_pm x h1, bit_pm x h2, bit_pm x h3, xor3]
  have := h t ht
  simp only [tq] at this ⊢
  simp only [this]
  simp only [bit, E, Nat.testBit_xor]
  exact (by decide : ∀ a b : Bool, (decide ((if a = b then 1 else 0) = 1) == !(a ^^ b)) = true) _ _

def cycN (a b c : ℕ) : Bool :=
  (decide (a < b) && decide (b < c)) || (decide (b < c) && decide (c < a)) ||
    (decide (c < a) && decide (a < b))

/-- Black pairs `(i, j)`, `i < j`, in the order used by `tpairs`. -/
def bpairsL : List (ℕ × ℕ) := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
def bi (q : ℕ) : ℕ := (bpairsL.getD q (0, 0)).1
def bj (q : ℕ) : ℕ := (bpairsL.getD q (0, 0)).2

end AlbertsonK
