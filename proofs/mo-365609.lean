import OMAStatements.S_mo_365609

-- Problem: MathOverflow 365609, Distance properties of the permutations of a set of points in a
-- Euclidean space. Target: the NEGATION of OMA.S_mo_365609.main (the conjecture as stated is false).
--
-- Counterexample: n = 3 points on the line (d = 1), at 0, 2/5 and 1.
-- For n = 3 the score of a permutation p is 1 - d(a, b), where a is the point in the first
-- position and b the point in the second position. So the maximisers are the two permutations
-- that put the closest pair {0, 2/5} in the first two positions, in either order. Take the
-- identity (the point 0 first, 2/5 second, 1 last) as the maximiser p and (i, j) = (0, 1).
-- Sum of the scores over the three permutations with i before j: 3/5 + 0 + 0 = 3/5.
-- Sum over the three permutations with j before i: 3/5 + 2/5 + 2/5 = 7/5.
-- The conjecture would give 7/15 <= 3/15, which is false.
--
-- The underlying reason is general: exchanging the first two positions never changes the score,
-- so a maximiser is never unique, and the conjectured inequality cannot hold for both orders of
-- its first two points unless the two averages coincide.
--
-- Distances are scaled by 5 and kept in the integers: cz = (0, 2, 5), gz a b = 5 - |cz a - cz b|.

open Finset

namespace OMA.P40

open OMA.S_mo_365609

def cz : Fin 3 → ℤ := ![0, 2, 5]

def gz (a b : Fin 3) : ℤ := 5 - |cz a - cz b|

noncomputable def pts (i : Fin 3) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single (0 : Fin 1) ((cz i : ℝ) / 5)

lemma dist_pts (a b : Fin 3) : dist (pts a) (pts b) = ((|cz a - cz b| : ℤ) : ℝ) / 5 := by
  unfold pts
  rw [PiLp.dist_single_same, Real.dist_eq, div_sub_div_same, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 5)]
  push_cast
  rfl

/-- For three points the score only sees the first two positions. -/
lemma score3 (w : Fin 3 → Fin 3 → ℝ) (p : Equiv.Perm (Fin 3)) :
    tripleScore w p = w (p.symm 0) (p.symm 1) := by
  have h : tripleScore w p = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      (if a < b ∧ b < c then w (p.symm a) (p.symm b) else 0) := by
    unfold tripleScore
    refine Fintype.sum_equiv p _ _ (fun i => ?_)
    refine Fintype.sum_equiv p _ _ (fun j => ?_)
    refine Fintype.sum_equiv p _ _ (fun k => ?_)
    simp
  rw [h]
  simp [Fin.sum_univ_three]

lemma score_eq (p : Equiv.Perm (Fin 3)) :
    score pts p = ((gz (p.symm 0) (p.symm 1) : ℤ) : ℝ) / 5 := by
  have h : score pts p = 1 - dist (pts (p.symm 0)) (pts (p.symm 1)) := by
    unfold score
    exact score3 _ p
  rw [h, dist_pts]
  unfold gz
  push_cast
  ring

lemma sum_score (S : Finset (Equiv.Perm (Fin 3))) :
    ∑ p ∈ S, score pts p = ((∑ p ∈ S, gz (p.symm 0) (p.symm 1) : ℤ) : ℝ) / 5 := by
  rw [Int.cast_sum, Finset.sum_div]
  exact Finset.sum_congr rfl (fun p _ => score_eq p)

lemma cz_inj : ∀ a b : Fin 3, cz a = cz b → a = b := by decide

lemma cz_le : ∀ a b : Fin 3, |cz a - cz b| ≤ 5 := by decide

lemma gz_le : ∀ a b : Fin 3, a ≠ b → gz a b ≤ 3 := by decide

lemma pts_inj : Function.Injective pts := by
  intro a b h
  have h1 : dist (pts a) (pts b) = 0 := by rw [h, dist_self]
  rw [dist_pts] at h1
  have h2 : ((|cz a - cz b| : ℤ) : ℝ) = 0 := by linarith
  have h3 : |cz a - cz b| = 0 := by exact_mod_cast h2
  exact cz_inj a b (sub_eq_zero.mp (abs_eq_zero.mp h3))

lemma pts_le (a b : Fin 3) : dist (pts a) (pts b) ≤ 1 := by
  rw [dist_pts]
  have h1 : ((|cz a - cz b| : ℤ) : ℝ) ≤ 5 := by exact_mod_cast cz_le a b
  linarith

lemma pts_far : dist (pts 0) (pts 2) = 1 := by
  rw [dist_pts]
  have h : |cz 0 - cz 2| = 5 := by decide
  rw [h]
  norm_num

lemma score_max (q : Equiv.Perm (Fin 3)) : score pts q ≤ score pts 1 := by
  rw [score_eq, score_eq]
  have hne : q.symm 0 ≠ q.symm 1 := fun e => absurd (q.symm.injective e) (by decide)
  have h1 : gz (q.symm 0) (q.symm 1) ≤ 3 := gz_le _ _ hne
  have h2 : gz ((1 : Equiv.Perm (Fin 3)).symm 0) ((1 : Equiv.Perm (Fin 3)).symm 1) = 3 := by
    decide
  rw [h2]
  have h3 : ((gz (q.symm 0) (q.symm 1) : ℤ) : ℝ) ≤ 3 := by exact_mod_cast h1
  push_cast
  linarith

lemma sum10 : ∑ p ∈ preceding (1 : Fin 3) 0, gz (p.symm 0) (p.symm 1) = 7 := by decide

lemma sum01 : ∑ p ∈ preceding (0 : Fin 3) 1, gz (p.symm 0) (p.symm 1) = 3 := by decide

lemma card10 : (preceding (1 : Fin 3) 0).card = 3 := by decide

lemma card01 : (preceding (0 : Fin 3) 1).card = 3 := by decide

end OMA.P40

open OMA.S_mo_365609 OMA.P40 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365609.main) := by
  intro h
  have h1 := h 1 3 pts pts_inj pts_le ⟨0, 2, pts_far⟩ 1 score_max 0 1 (by decide)
  unfold meanBefore at h1
  rw [sum_score, sum_score, sum10, sum01, card10, card01] at h1
  norm_num at h1
