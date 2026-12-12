import Mathlib

/-!
# A273107: Number of ordered ways to write n as x^2 + y^2 + z^2 + w^2 with (8*x+12*y)^2 + (15*z)^2 a square, where x,y,z,w are nonnegative integers with x+y > 0 and z > 0.

Source: https://oeis.org/A273107
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A273107 (Zhi-Wei Sun, May 15 2016): a(n) > 0 for all n
> 5, and a(n) = 1 only for n = 7, 9, 23, 25, 31, 55, 2^k*m (k = 1,2,... and m = 1, 5), 2^(2k+1)*m
(k = 0,1,2,... and m = 3, 13, 21).

Conventions:
* The sequence has offset 1 (data 0, 1, 2, 1, 0, 1, 1, 1, 1, 1, 3, 4, ...). `a n` is the number of
  quadruples (x, y, z, w) of natural numbers with x + y > 0, z > 0, (8*x+12*y)^2 + (15*z)^2 a
  square and n = x^2 + y^2 + z^2 + w^2, exactly as in the OEIS name.
* `a square` means the square of an integer (0 included), which is Mathlib's `IsSquare`.
* The positivity part is stated for n > 5 and the only-if part for every n >= 1 (the offset), as
  in the entry.
* The set of such tuples is finite for every n, so `Set.ncard` is its number of elements.
* The `a(n) = 1 only for` part is rendered literally as an only-if: a(n) = 1 implies that n is one
  of the listed values.
-/

namespace OMA.S_oeis_a273107

/-- The condition in the name of A273107 on a tuple, for a given n. -/
def P (n : ℕ) (x y z w : ℕ) : Prop :=
  0 < x + y ∧ 0 < z ∧ IsSquare ((8 * x + 12 * y) ^ 2 + (15 * z) ^ 2) ∧
  x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n

/-- A273107: the number of representations of n described in the OEIS name. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}

end OMA.S_oeis_a273107

-- Reduction oeis-a273107.R1 of Sun's A273107 conjecture
-- Credit: @JamesSlash
-- Dilation moves each pair of witnesses to all square multiples.
-- Isolate the squarefree inputs and the first odd prime square over a seed.

namespace OMA.R_oeis_a273107_R1

open OMA.S_oeis_a273107

def H1 : Prop := ∀ n : ℕ, 55 < n → Squarefree n → 2 ≤ a n

def H2 : Prop := ∀ p m : ℕ, p.Prime → 7 ≤ p →
    m ∈ ({1, 2, 5, 6, 7, 10, 23, 26, 31, 42, 55} : Finset ℕ) → 2 ≤ a (p^2*m)

private theorem finiteReps (n : ℕ) :
    Set.Finite {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2} := by
  apply (Set.finite_Iic (n,n,n,n)).subset
  rintro ⟨x,y,z,w⟩ ht
  change P n x y z w at ht
  obtain ⟨_,_,_,he⟩ := ht
  have H (t : ℕ) := Nat.le_self_pow (by decide : 2 ≠ 0) t
  change x ≤ n ∧ y ≤ n ∧ z ≤ n ∧ w ≤ n
  have := H x
  have hy := H y
  have hz := H z
  have hw := H w
  omega

theorem scale (d n : ℕ) (hd : 0 < d) : a n ≤ a (d^2*n) := by
  unfold a
  apply Set.ncard_le_ncard_of_injOn
    (fun t => (d*t.1,d*t.2.1,d*t.2.2.1,d*t.2.2.2)) _ _ (finiteReps _)
  · rintro ⟨x,y,z,w⟩ ht
    change P n x y z w at ht
    obtain ⟨hxy,hz,hs,he⟩ := ht
    change P (d^2*n) (d*x) (d*y) (d*z) (d*w)
    refine ⟨by rw [← mul_add]; exact Nat.mul_pos hd hxy, Nat.mul_pos hd hz, ?_, ?_⟩
    · rw [show (8*(d*x)+12*(d*y))^2+(15*(d*z))^2 =
          d^2*((8*x+12*y)^2+(15*z)^2) by ring]
      exact (IsSquare.sq d).mul hs
    · rw [← he]
      ring
  · rintro ⟨x,y,z,w⟩ _ ⟨u,v,s,t⟩ _ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨hx,hy,hz,hw⟩ := he
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hd hx)
      (Prod.ext (Nat.eq_of_mul_eq_mul_left hd hy)
        (Prod.ext (Nat.eq_of_mul_eq_mul_left hd hz) (Nat.eq_of_mul_eq_mul_left hd hw)))

private theorem cert {n : ℕ} (t : ℕ × ℕ × ℕ × ℕ) (s : ℕ)
    (h : 0 < t.1+t.2.1 ∧ 0 < t.2.2.1 ∧
      (8*t.1+12*t.2.1)^2+(15*t.2.2.1)^2 = s*s ∧
      t.1^2+t.2.1^2+t.2.2.1^2+t.2.2.2^2 = n) :
    P n t.1 t.2.1 t.2.2.1 t.2.2.2 :=
  ⟨h.1,h.2.1,⟨s,h.2.2.1⟩,h.2.2.2⟩

private theorem singleBound {n : ℕ} (t : ℕ × ℕ × ℕ × ℕ) (s : ℕ)
    (h : 0 < t.1+t.2.1 ∧ 0 < t.2.2.1 ∧
      (8*t.1+12*t.2.1)^2+(15*t.2.2.1)^2 = s*s ∧
      t.1^2+t.2.1^2+t.2.2.1^2+t.2.2.2^2 = n) : 0 < a n :=
  (Set.ncard_pos (finiteReps n)).mpr ⟨t,cert t s h⟩

private theorem pairBound {n : ℕ} (t u : ℕ × ℕ × ℕ × ℕ) (s r : ℕ)
    (h : t ≠ u ∧ (0 < t.1+t.2.1 ∧ 0 < t.2.2.1 ∧
      (8*t.1+12*t.2.1)^2+(15*t.2.2.1)^2 = s*s ∧
      t.1^2+t.2.1^2+t.2.2.1^2+t.2.2.2^2 = n) ∧
      (0 < u.1+u.2.1 ∧ 0 < u.2.2.1 ∧
      (8*u.1+12*u.2.1)^2+(15*u.2.2.1)^2 = r*r ∧
      u.1^2+u.2.1^2+u.2.2.1^2+u.2.2.2^2 = n)) : 2 ≤ a n :=
  (Set.one_lt_ncard_iff (finiteReps n)).mpr ⟨t,u,cert t s h.2.1,cert u r h.2.2,h.1⟩

private theorem noReps (n : ℕ) (hn : n = 1 ∨ n = 5) : a n = 0 := by
  apply (Set.ncard_eq_zero (finiteReps n)).mpr
  apply Set.eq_empty_of_forall_notMem
  rintro ⟨x,y,z,w⟩ ht
  change P n x y z w at ht
  obtain ⟨hxy,hz,⟨s,hs⟩,he⟩ := ht
  have h5 : n ≤ 5 := by omega
  have bound (u : ℕ) (hu : u^2 ≤ n) : u < 3 := by nlinarith
  have hx := bound x (by omega)
  have hy := bound y (by omega)
  have hzz := bound z (by omega)
  have hw := bound w (by omega)
  have test : ∀ i j k l : Fin 3, 0 < i.val + j.val → 0 < k.val →
      (i.val^2+j.val^2+k.val^2+l.val^2 = 1 ∨ i.val^2+j.val^2+k.val^2+l.val^2 = 5) →
      let v := (8*i.val+12*j.val)^2+(15*k.val)^2
      v = 481 ∨ v = 801 ∨ v = 964 ∨ v = 1044 := by decide
  have h := test ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hzz⟩ ⟨w,hw⟩ hxy hz (by simpa only [he] using hn)
  dsimp only at h
  rw [hs] at h
  have gap (b : ℕ) (hl : b*b < s*s) (hr : s*s < (b+1)*(b+1)) : False := by
    by_cases hb : s ≤ b
    · exact (not_lt_of_ge (Nat.mul_le_mul hb hb)) hl
    · exact (not_lt_of_ge (Nat.mul_le_mul (show b+1 ≤ s by omega) (by omega))) hr
  rcases h with h | h | h | h
  · exact gap 21 (by omega) (by omega)
  · exact gap 28 (by omega) (by omega)
  · exact gap 31 (by omega) (by omega)
  · exact gap 32 (by omega) (by omega)

private theorem small (m : ℕ) (hm : m ∈ ({3, 11, 13, 14, 15, 17, 18, 19, 21, 22, 27, 29, 30, 33, 34, 35, 37, 38, 39, 41, 43, 45, 46, 47, 49, 50, 51, 53, 54} : Finset ℕ)) :
    2 ≤ a (m) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pairBound (1, 0, 1, 1) (1, 1, 1, 0) 17 25 (by decide)
  · exact pairBound (0, 3, 1, 1) (1, 0, 1, 3) 39 17 (by decide)
  · exact pairBound (2, 2, 2, 1) (0, 2, 3, 0) 50 51 (by decide)
  · exact pairBound (0, 3, 1, 2) (0, 2, 3, 1) 39 51 (by decide)
  · exact pairBound (3, 1, 1, 2) (2, 1, 3, 1) 39 53 (by decide)
  · exact pairBound (2, 0, 2, 3) (0, 2, 3, 2) 34 51 (by decide)
  · exact pairBound (1, 0, 1, 4) (2, 1, 3, 2) 17 53 (by decide)
  · exact pairBound (0, 3, 1, 3) (1, 1, 1, 4) 39 25 (by decide)
  · exact pairBound (2, 2, 2, 3) (1, 2, 4, 0) 50 68 (by decide)
  · exact pairBound (0, 2, 3, 3) (3, 0, 3, 2) 51 51 (by decide)
  · exact pairBound (1, 0, 1, 5) (3, 1, 1, 4) 17 39 (by decide)
  · exact pairBound (3, 4, 2, 0) (5, 0, 2, 0) 78 50 (by decide)
  · exact pairBound (3, 4, 2, 1) (5, 0, 2, 1) 78 50 (by decide)
  · exact pairBound (2, 0, 2, 5) (3, 4, 2, 2) 34 78 (by decide)
  · exact pairBound (0, 5, 3, 0) (3, 0, 3, 4) 75 51 (by decide)
  · exact pairBound (0, 3, 1, 5) (0, 5, 3, 1) 39 75 (by decide)
  · exact pairBound (2, 2, 2, 5) (1, 2, 4, 4) 50 68 (by decide)
  · exact pairBound (1, 0, 1, 6) (3, 4, 2, 3) 17 78 (by decide)
  · exact pairBound (1, 1, 1, 6) (2, 1, 3, 5) 25 53 (by decide)
  · exact pairBound (0, 6, 2, 1) (4, 0, 4, 3) 78 68 (by decide)
  · exact pairBound (0, 5, 3, 3) (3, 0, 3, 5) 75 51 (by decide)
  · exact pairBound (3, 4, 2, 4) (5, 0, 2, 4) 78 50 (by decide)
  · exact pairBound (0, 3, 1, 6) (6, 1, 3, 0) 39 75 (by decide)
  · exact pairBound (3, 1, 1, 6) (6, 1, 3, 1) 39 75 (by decide)
  · exact pairBound (0, 6, 2, 3) (0, 2, 3, 6) 78 51 (by decide)
  · exact pairBound (0, 5, 3, 4) (2, 1, 3, 6) 75 53 (by decide)
  · exact pairBound (1, 0, 1, 7) (5, 0, 5, 1) 17 85 (by decide)
  · exact pairBound (6, 2, 2, 3) (1, 6, 4, 0) 78 100 (by decide)
  · exact pairBound (3, 4, 2, 5) (5, 0, 2, 5) 78 50 (by decide)

private theorem step3 (m : ℕ) (hm : m ∈ ({2, 5, 6, 7, 9, 10, 23, 25, 26, 31, 42, 55} : Finset ℕ)) :
    2 ≤ a (3^2*m) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pairBound (1, 0, 1, 4) (2, 1, 3, 2) 17 53 (by decide)
  · exact pairBound (3, 4, 2, 4) (5, 0, 2, 4) 78 50 (by decide)
  · exact pairBound (3, 4, 2, 5) (5, 0, 2, 5) 78 50 (by decide)
  · exact pairBound (5, 6, 1, 1) (2, 1, 3, 7) 113 53 (by decide)
  · exact pairBound (8, 4, 1, 0) (4, 0, 4, 7) 113 68 (by decide)
  · exact pairBound (8, 4, 1, 3) (0, 9, 3, 0) 113 117 (by decide)
  · exact pairBound (3, 1, 1, 14) (11, 2, 1, 9) 39 113 (by decide)
  · exact pairBound (8, 4, 1, 12) (3, 4, 2, 14) 113 78 (by decide)
  · exact pairBound (0, 9, 3, 12) (10, 10, 3, 5) 117 205 (by decide)
  · exact pairBound (15, 5, 5, 2) (5, 14, 7, 3) 195 233 (by decide)
  · exact pairBound (1, 18, 2, 7) (10, 10, 3, 13) 226 205 (by decide)
  · exact pairBound (3, 1, 1, 22) (10, 19, 5, 3) 39 317 (by decide)

private theorem step5 (m : ℕ) (hm : m ∈ ({2, 5, 6, 7, 9, 10, 23, 25, 26, 31, 42, 55} : Finset ℕ)) :
    2 ≤ a (5^2*m) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pairBound (0, 5, 3, 4) (2, 1, 3, 6) 75 53 (by decide)
  · exact pairBound (6, 2, 2, 9) (3, 10, 4, 0) 78 156 (by decide)
  · exact pairBound (2, 8, 1, 9) (3, 4, 2, 11) 113 78 (by decide)
  · exact pairBound (11, 2, 1, 7) (5, 5, 5, 10) 113 125 (by decide)
  · exact pairBound (8, 4, 1, 12) (3, 4, 2, 14) 113 78 (by decide)
  · exact pairBound (8, 4, 1, 13) (7, 14, 2, 1) 113 226 (by decide)
  · exact pairBound (6, 1, 3, 23) (9, 22, 3, 1) 75 339 (by decide)
  · exact pairBound (22, 4, 2, 11) (6, 24, 3, 2) 226 339 (by decide)
  · exact pairBound (10, 10, 3, 21) (21, 14, 3, 2) 205 339 (by decide)
  · exact pairBound (3, 26, 3, 9) (6, 1, 3, 27) 339 75 (by decide)
  · exact pairBound (1, 16, 3, 28) (10, 10, 3, 29) 205 205 (by decide)
  · exact pairBound (21, 14, 3, 27) (6, 23, 9, 27) 339 351 (by decide)

private theorem stepFour (m : ℕ) (hm : m ∈ ({7, 9, 23, 25, 31, 55} : Finset ℕ)) :
    2 ≤ a (4*m) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pairBound (1, 1, 1, 5) (2, 2, 2, 4) 25 50 (by decide)
  · exact pairBound (3, 1, 1, 5) (3, 3, 3, 3) 39 75 (by decide)
  · exact pairBound (3, 1, 1, 9) (3, 7, 3, 5) 39 117 (by decide)
  · exact pairBound (9, 3, 3, 1) (5, 5, 5, 5) 117 125 (by decide)
  · exact pairBound (1, 1, 1, 11) (9, 3, 3, 5) 25 117 (by decide)
  · exact pairBound (9, 3, 3, 11) (12, 2, 6, 6) 117 150 (by decide)


-- The seed squares 9 and 25 require no extra large-prime hypothesis.
private theorem primeStep (h2 : H2) (p m : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hm : m ∈ ({1, 2, 5, 6, 7, 9, 10, 23, 25, 26, 31, 42, 55} : Finset ℕ)) :
    p^2*m ∈ ({1, 2, 5, 6, 7, 9, 10, 23, 25, 26, 31, 42, 55} : Finset ℕ) ∨ 2 ≤ a (p^2*m) := by
  by_cases hg : 7 ≤ p
  · right
    have h1 : 2 ≤ a (p^2) := by simpa using h2 p 1 hp hg (by decide)
    by_cases h9 : m = 9
    · subst m
      rw [show p^2*9 = 3^2*p^2 by ring]
      exact h1.trans (scale 3 _ (by decide))
    by_cases h25 : m = 25
    · subst m
      rw [show p^2*25 = 5^2*p^2 by ring]
      exact h1.trans (scale 5 _ (by decide))
    apply h2 p m hp hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    omega
  have hp35 : p = 3 ∨ p = 5 := by
    have lo := hp.two_le
    have hi : p ≤ 6 := by omega
    interval_cases p <;> first | omega | exact absurd hp (by decide)
  rw [Finset.mem_insert] at hm
  rcases hp35 with rfl | rfl
  · rcases hm with rfl | hm
    · left; decide
    · exact .inr (step3 m hm)
  · rcases hm with rfl | hm
    · left; decide
    · exact .inr (step5 m hm)

private theorem core (h1 : H1) (h2 : H2) (n : ℕ) (hn : 0 < n) (h4 : ¬4 ∣ n) :
    n ∈ ({1, 2, 5, 6, 7, 9, 10, 23, 25, 26, 31, 42, 55} : Finset ℕ) ∨ 2 ≤ a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases low : n ≤ 55
    · by_cases hm : n ∈ ({1, 2, 5, 6, 7, 9, 10, 23, 25, 26, 31, 42, 55} : Finset ℕ)
      · exact .inl hm
      right
      apply small
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      omega
    by_cases hsq : Squarefree n
    · exact .inr (h1 n (by omega) hsq)
    rw [Nat.squarefree_iff_prime_squarefree] at hsq
    push Not at hsq
    obtain ⟨p,hp,m,he⟩ := hsq
    rw [← sq] at he
    have hp2 : p ≠ 2 := by
      intro h
      subst p
      exact h4 ⟨m,he⟩
    subst n
    have hm : 0 < m := Nat.pos_of_mul_pos_left hn
    have hlt : m < p^2*m := by
      have hp' : 2 ≤ p^2 := hp.two_le.trans (Nat.le_self_pow (by decide) p)
      have := Nat.mul_le_mul_right m hp'
      omega
    have h4m : ¬4 ∣ m := fun h => h4 (dvd_mul_of_dvd_right h _)
    rcases ih m hlt hm h4m with h | h
    · exact primeStep h2 p m hp hp2 h
    · exact .inr (h.trans (scale p m hp.pos))

private theorem seeds (n : ℕ) (hm : n ∈ ({1, 2, 5, 6, 7, 9, 10, 23, 25, 26, 31, 42, 55, 4, 20} : Finset ℕ)) :
    (n ≠ 1 → n ≠ 5 → 0 < a n) ∧ (a n = 1 →
      n ∈ ({7, 9, 23, 25, 31, 55} : Finset ℕ) ∨
      (∃ k m : ℕ, 1 ≤ k ∧ m ∈ ({1, 5} : Finset ℕ) ∧ n = 2 ^ k * m) ∨
      (∃ k m : ℕ, m ∈ ({3, 13, 21} : Finset ℕ) ∧ n = 2 ^ (2 * k + 1) * m)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have := noReps 1 (by decide)
    exact ⟨fun _ _ => by omega, fun _ => by omega⟩
  · exact ⟨fun _ _ => singleBound (1, 0, 1, 0) 17 (by decide), fun _ => .inr (.inl ⟨1, 1, by decide, by decide, rfl⟩)⟩
  · have := noReps 5 (by decide)
    exact ⟨fun _ _ => by omega, fun _ => by omega⟩
  · exact ⟨fun _ _ => singleBound (1, 0, 1, 2) 17 (by decide), fun _ => .inr (.inr ⟨0, 3, by decide, rfl⟩)⟩
  · exact ⟨fun _ _ => singleBound (1, 1, 1, 2) 25 (by decide), fun _ => .inl (by decide)⟩
  · exact ⟨fun _ _ => singleBound (2, 0, 2, 1) 34 (by decide), fun _ => .inl (by decide)⟩
  · exact ⟨fun _ _ => singleBound (0, 3, 1, 0) 39 (by decide), fun _ => .inr (.inl ⟨1, 5, by decide, by decide, rfl⟩)⟩
  · exact ⟨fun _ _ => singleBound (2, 1, 3, 3) 53 (by decide), fun _ => .inl (by decide)⟩
  · exact ⟨fun _ _ => singleBound (1, 2, 4, 2) 68 (by decide), fun _ => .inl (by decide)⟩
  · exact ⟨fun _ _ => singleBound (0, 3, 1, 4) 39 (by decide), fun _ => .inr (.inr ⟨0, 13, by decide, rfl⟩)⟩
  · exact ⟨fun _ _ => singleBound (3, 3, 3, 2) 75 (by decide), fun _ => .inl (by decide)⟩
  · exact ⟨fun _ _ => singleBound (2, 2, 5, 3) 85 (by decide), fun _ => .inr (.inr ⟨0, 21, by decide, rfl⟩)⟩
  · exact ⟨fun _ _ => singleBound (6, 1, 3, 3) 75 (by decide), fun _ => .inl (by decide)⟩
  · exact ⟨fun _ _ => singleBound (1, 1, 1, 1) 25 (by decide), fun _ => .inr (.inl ⟨2, 1, by decide, by decide, rfl⟩)⟩
  · exact ⟨fun _ _ => singleBound (3, 1, 1, 3) 39 (by decide), fun _ => .inr (.inl ⟨2, 5, by decide, by decide, rfl⟩)⟩

private theorem descent (h1 : H1) (h2 : H2) (n : ℕ) (hn : 0 < n) :
    (n ≠ 1 → n ≠ 5 → 0 < a n) ∧ (a n = 1 →
      n ∈ ({7, 9, 23, 25, 31, 55} : Finset ℕ) ∨
      (∃ k m : ℕ, 1 ≤ k ∧ m ∈ ({1, 5} : Finset ℕ) ∧ n = 2 ^ k * m) ∨
      (∃ k m : ℕ, m ∈ ({3, 13, 21} : Finset ℕ) ∧ n = 2 ^ (2 * k + 1) * m)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h4 : 4 ∣ n
    · obtain ⟨m,rfl⟩ := h4
      by_cases hm : m = 1 ∨ m = 5
      · rcases hm with rfl | rfl
        · exact seeds 4 (by decide)
        · exact seeds 20 (by decide)
      obtain ⟨pos,rare⟩ := ih m (by omega) (by omega)
      have hp := pos (by omega) (by omega)
      have hs : a m ≤ a (4*m) := scale 2 m (by decide)
      refine ⟨fun _ _ => hp.trans_le hs, ?_⟩
      intro h
      rcases rare (by omega) with he | ⟨k,u,hk,hu,he⟩ | ⟨k,u,hu,he⟩
      · have := stepFour m he
        omega
      · right; left
        refine ⟨k+2,u,by omega,hu,?_⟩
        rw [he,pow_add]
        ring
      · right; right
        refine ⟨k+1,u,hu,?_⟩
        rw [he,show 2*(k+1)+1 = 2*k+1+2 by omega,pow_add]
        ring
    rcases core h1 h2 n hn h4 with hm | hm
    · apply seeds
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      omega
    · exact ⟨fun _ _ => by omega, fun _ => by omega⟩

theorem main : H1 → H2 → (∀ n : ℕ, 0 < n → ((5 < n → 0 < a n) ∧ (a n = 1 →
      n ∈ ({7, 9, 23, 25, 31, 55} : Finset ℕ) ∨
      (∃ k m : ℕ, 1 ≤ k ∧ m ∈ ({1, 5} : Finset ℕ) ∧ n = 2 ^ k * m) ∨
      (∃ k m : ℕ, m ∈ ({3, 13, 21} : Finset ℕ) ∧ n = 2 ^ (2 * k + 1) * m)))) := by
  intro h1 h2 n hn
  obtain ⟨pos,rare⟩ := descent h1 h2 n hn
  exact ⟨fun _ => pos (by omega) (by omega), rare⟩

end OMA.R_oeis_a273107_R1

#print axioms OMA.R_oeis_a273107_R1.scale
#print axioms OMA.R_oeis_a273107_R1.main

/-!
## Binary norm constructions for A273107

For nonsquare n, simultaneous roots of -2 and -3 give two different
triangles. In particular this covers primes congruent to 1 or 19 mod 24.
We use a small-box collision and descend explicitly from multiples of n.
-/
namespace SunBinary
open OMA.S_oeis_a273107

private lemma collide {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (ns : ¬ IsSquare n)
    (root : IsSquare (-(d : ZMod n))) :
    ∃ x y : ℕ, x^2 < n ∧ y^2 < n ∧ 0 < x^2+d*y^2 ∧ n ∣ x^2+d*y^2 := by
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨r,hr⟩ := root
  let f : Fin (n.sqrt+1) × Fin (n.sqrt+1) → ZMod n :=
    fun z => (z.1.val : ZMod n) - r*(z.2.val : ZMod n)
  have card : Fintype.card (ZMod n) < Fintype.card (Fin (n.sqrt+1) × Fin (n.sqrt+1)) := by
    simpa [ZMod.card] using Nat.lt_succ_sqrt n
  obtain ⟨⟨a,b⟩,⟨c,e⟩,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f card
  let X : ℤ := (a.val : ℤ) - c.val
  let Y : ℤ := (b.val : ℤ) - e.val
  have short (u v : Fin (n.sqrt+1)) : ((u.val : ℤ)-v.val).natAbs^2 < n := by
    have bnd : ((u.val : ℤ)-v.val).natAbs ≤ n.sqrt := by omega
    exact lt_of_le_of_lt (Nat.pow_le_pow_left bnd 2) (lt_of_le_of_ne (Nat.sqrt_le' _) (by
      intro h
      exact ns ⟨n.sqrt,by rw [← sq, h]⟩))
  refine ⟨X.natAbs,Y.natAbs,short a c,short b e,?_,?_⟩
  · by_cases hx : X.natAbs = 0
    · have hy : Y.natAbs ≠ 0 := by
        intro h
        apply ne
        simp only [X,Y,Int.natAbs_eq_zero,sub_eq_zero,Int.natCast_inj] at hx h
        exact Prod.ext (Fin.ext hx) (Fin.ext h)
      have := Nat.pos_of_ne_zero hy
      positivity
    · have := Nat.pos_of_ne_zero hx
      positivity
  · have e1 : (X : ZMod n) = r * (Y : ZMod n) := by
      dsimp [f] at eq
      simp only [X,Y,Int.cast_sub,Int.cast_natCast]
      linear_combination eq
    have e2 : ((X^2 + (d : ℤ)*Y^2 : ℤ) : ZMod n) = 0 := by
      push_cast
      rw [e1,mul_pow,sq r,← hr]
      ring
    rw [← Int.natCast_dvd_natCast]
    push_cast
    rw [sq_abs,sq_abs]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e2

private lemma descend {n d : ℕ} (hn : 0 < n) (h : d = 2 ∨ d = 3 ∧ n % 2 = 1)
    (ns : ¬ IsSquare n) (root : IsSquare (-(d : ZMod n))) :
    ∃ u v : ℕ, 0 < v ∧ u^2+d*v^2=n := by
  have hd : 0 < d := by omega
  obtain ⟨x,y,hx,hy,pos,k,eq⟩ := collide hn hd ns root
  suffices claim : ∃ u v : ℕ, u^2+d*v^2=n by
    obtain ⟨u,v,hv⟩ := claim
    refine ⟨u,v,?_,hv⟩
    by_contra! hz
    have : v = 0 := by omega
    exact ns ⟨u,by simpa [this,sq] using hv.symm⟩
  have hk : k ≤ d := by
    by_contra! hl
    have hlt := Nat.mul_le_mul_left n (show d+1 ≤ k by omega)
    nlinarith
  have hk' : 0 < k := by
    by_contra! hc
    rw [show k = 0 by omega, mul_zero] at eq
    omega
  by_cases one : k = 1
  · exact ⟨x,y,by simpa [one] using eq⟩
  rcases h with rfl|⟨rfl,odd⟩
  · have two : k = 2 := by omega
    rw [two] at eq
    have even : 2 ∣ x := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ x^2 by omega)
    obtain ⟨z,rfl⟩ := even
    exact ⟨y,z,by nlinarith⟩
  · have three : k = 3 := by
      by_contra hne
      rw [show k = 2 by omega] at eq
      have e4 := congrArg (fun i : ℕ => i % 4) eq
      have hx4 : x^2 % 4 = 0 ∨ x^2 % 4 = 1 := by
        have m := Nat.mod_lt x (by decide : 0 < 4)
        rw [Nat.pow_mod]; interval_cases hxx : x % 4 <;> decide
      have hy4 : y^2 % 4 = 0 ∨ y^2 % 4 = 1 := by
        have m := Nat.mod_lt y (by decide : 0 < 4)
        rw [Nat.pow_mod]; interval_cases hyy : y % 4 <;> decide
      omega
    rw [three] at eq
    have tr : 3 ∣ x := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ x^2 by omega)
    obtain ⟨z,rfl⟩ := tr
    exact ⟨y,z,by nlinarith⟩

private lemma finite (n : ℕ) :
    Set.Finite {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2} := by
  apply (Set.finite_Iic ((n,n,n,n) : ℕ × ℕ × ℕ × ℕ)).subset
  rintro ⟨x,y,z,w⟩ ⟨_,_,_,he⟩
  change x ≤ n ∧ y ≤ n ∧ z ≤ n ∧ w ≤ n
  dsimp at he
  have b (v : ℕ) := Nat.le_self_pow (by decide : 2 ≠ 0) v
  exact ⟨(b x).trans (by omega), (b y).trans (by omega),
    (b z).trans (by omega), (b w).trans (by omega)⟩

theorem two_roots {n : ℕ} (odd : n % 2 = 1) (ns : ¬ IsSquare n)
    (h₂ : IsSquare (-2 : ZMod n)) (h₃ : IsSquare (-3 : ZMod n)) : 2 ≤ a n := by
  obtain ⟨u,v,hv,e⟩ := descend (d:=2) (n:=n) (by omega) (.inl rfl) ns (by simpa using h₂)
  obtain ⟨s,t,ht,f⟩ := descend (d:=3) (n:=n) (by omega) (.inr ⟨rfl,odd⟩) ns (by simpa using h₃)
  refine (Set.one_lt_ncard (finite n)).mpr ⟨(v,0,v,u),?_,(t,t,t,s),?_,?_⟩
  · exact show P n v 0 v u from ⟨by omega,hv,⟨17*v,by ring⟩,by nlinarith⟩
  · exact show P n t t t s from ⟨by omega,ht,⟨25*t,by ring⟩,by nlinarith⟩
  · simp [Ne.symm ht.ne']

theorem neg_three {p : ℕ} (hp : p.Prime) (h : p % 3 = 1) : IsSquare (-3 : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hc : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units_eq_totient,Nat.totient_prime hp]
    omega
  obtain ⟨g,eg⟩ := exists_prime_orderOf_dvd_card 3 hc
  let z : ZMod p := g.val
  have pow : z^3=1 := by
    have he := pow_orderOf_eq_one g
    rw [eg] at he
    exact congrArg Units.val he
  have ne : z ≠ 1 := by
    intro he
    have h1 : g = 1 := Units.ext he
    simp [h1] at eg
  have eq : z^2+z+1=0 := by
    apply (mul_eq_zero.mp (show (z-1)*(z^2+z+1)=0 by linear_combination pow)).resolve_left
    exact sub_ne_zero.mpr ne
  exact ⟨2*z+1, by linear_combination -4*eq⟩

theorem prime_classes {p : ℕ} (hp : p.Prime) (h : p % 24 = 1 ∨ p % 24 = 19) :
    2 ≤ a p := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply two_roots (by omega)
  · rintro ⟨u,hu⟩
    have hv : u ∣ p := ⟨u,hu⟩
    rcases hp.eq_one_or_self_of_dvd _ hv with e|e
    · have := hp.one_lt
      simp [e] at hu
      omega
    · rw [e] at hu
      have := hp.one_lt
      nlinarith
  · exact (ZMod.exists_sq_eq_neg_two_iff (by omega)).mpr (by omega)
  · exact neg_three hp (by omega)


private theorem non_square {n : ℕ} (h : Squarefree n) (hn : 1 < n) : ¬IsSquare n := by
  rintro ⟨k,hk⟩
  have one := Nat.isUnit_iff.mp (h k (by rw [hk]))
  simp [one] at hk
  omega

private lemma factor_root {n m d : ℕ} (hm : m ∣ n) (hm2 : 2 ≤ m)
    (hs : Squarefree n) (odd : n % 2 = 1) (hd : d = 2 ∨ d = 3) (nd : ¬ d ∣ n)
    (root : IsSquare (-(d : ZMod n))) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u^2+d*v^2=m := by
  have odd' : m % 2 = 1 := by
    have e : ¬ 2 ∣ m := fun h => (show ¬ 2 ∣ n by omega) (dvd_trans h hm)
    omega
  have root' : IsSquare (-(d : ZMod m)) := by
    let f : ZMod n →+* ZMod m := ZMod.castHom hm _
    simpa using root.map f
  obtain ⟨u,v,hv,eq⟩ := descend (n:=m) (d:=d) (by omega) (by omega)
    (non_square (hs.squarefree_of_dvd hm) hm2) root'
  refine ⟨u,v,?_,hv,eq⟩
  by_contra! hu
  apply nd
  apply dvd_trans _ hm
  rw [← eq,show u = 0 by omega]
  simp

private lemma two_vectors {n d : ℕ}
    {u v s t : ℕ} (hu : 0 < u) (hv : 0 < v) (hs : 0 < s) (ht : 0 < t)
    (ns : ¬IsSquare n) (hn : n = (u^2+d*v^2)*(s^2+d*t^2)) :
    ∃ w z b c : ℕ, 0 < b ∧ 0 < c ∧ b ≠ c ∧ w^2+d*b^2=n ∧ z^2+d*c^2=n := by
  let w := ((u*s:ℕ) - (d*v*t:ℕ) : ℤ).natAbs
  let c := ((u*t:ℕ) - (v*s:ℕ) : ℤ).natAbs
  have e : w^2+d*(u*t+v*s)^2=n := by
    rw [hn]
    apply Int.ofNat_inj.mp
    dsimp [w]
    push_cast
    rw [sq_abs]
    ring
  have f : (u*s+d*v*t)^2+d*c^2=n := by
    rw [hn]
    apply Int.ofNat_inj.mp
    dsimp [c]
    push_cast
    rw [sq_abs]
    ring
  refine ⟨w,u*s+d*v*t,u*t+v*s,c,by positivity,?_,?_,e,f⟩
  · by_contra! h
    exact ns ⟨u*s+d*v*t,by simpa [show c = 0 by omega,sq] using f.symm⟩
  · have := Nat.mul_pos hu ht
    have := Nat.mul_pos hv hs
    dsimp [c]
    omega

theorem composite {n d : ℕ} (hn : 2 ≤ n) (hsq : Squarefree n) (hc : ¬n.Prime)
    (odd : n % 2 = 1) (hd : d = 2 ∨ d = 3) (nd : ¬ d ∣ n)
    (root : IsSquare (-(d : ZMod n))) : 2 ≤ a n := by
  obtain ⟨m,hm,hm2,hlt⟩ := Nat.exists_dvd_of_not_prime2 hn hc
  obtain ⟨k,hk⟩ := hm
  have k2 : 2 ≤ k := by
    by_contra! h
    have := Nat.mul_le_mul_left m (show k ≤ 1 by omega)
    omega
  obtain ⟨u,v,hu,hv,em⟩ := factor_root (show m ∣ n from ⟨k,hk⟩) hm2 hsq odd hd nd root
  obtain ⟨s,t,hs,ht,ek⟩ := factor_root (show k ∣ n from ⟨m,by rw [hk,mul_comm]⟩) k2 hsq odd hd nd root
  obtain ⟨w,z,b,c,hb,hc',ne,ew,ez⟩ := two_vectors hu hv hs ht (non_square hsq hn)
    (by rw [em,ek,hk])
  rcases hd with rfl|rfl
  · refine (Set.one_lt_ncard (finite n)).mpr ⟨(b,0,b,w),?_,(c,0,c,z),?_,?_⟩
    · exact show P n b 0 b w from ⟨by omega,hb,⟨17*b,by ring⟩,by nlinarith⟩
    · exact show P n c 0 c z from ⟨by omega,hc',⟨17*c,by ring⟩,by nlinarith⟩
    · exact fun e => ne (congrArg Prod.fst e)
  · refine (Set.one_lt_ncard (finite n)).mpr ⟨(b,b,b,w),?_,(c,c,c,z),?_,?_⟩
    · exact show P n b b b w from ⟨by omega,hb,⟨25*b,by ring⟩,by nlinarith⟩
    · exact show P n c c c z from ⟨by omega,hc',⟨25*c,by ring⟩,by nlinarith⟩
    · exact fun e => ne (congrArg Prod.fst e)

end SunBinary
#print axioms SunBinary.two_roots
#print axioms SunBinary.prime_classes

#print axioms SunBinary.composite

/-!
# Kernel certificate for A273107
JamesSlash. Adapted from @Oceanswave's A273108 proof (Apache-2.0):
https://github.com/lefttosolve2/open-math-agents/blob/bcfa4c90311eff9e07a73bfaf2d82b3a63173841/proofs/oeis-a273108.R1.H1.lean
Changes: A273107 predicate, 12-bit triple digits, sorted labels, a power-of-two
sieve for multiples of four, new witnesses and the squarefree conclusion.
-/
namespace SunCover
open OMA.S_oeis_a273107
abbrev Tuple := ℕ × ℕ × ℕ × ℕ
def reps (n : ℕ) : Set Tuple := {t | P n t.1 t.2.1 t.2.2.1 t.2.2.2}

lemma finite_reps (n : ℕ) : (reps n).Finite := by
  apply (Set.finite_Iic ((n,n,n,n) : Tuple)).subset
  rintro ⟨x,y,z,w⟩ ⟨_,_,_,he⟩
  change x ≤ n ∧ y ≤ n ∧ z ≤ n ∧ w ≤ n
  dsimp at he
  have bound (a : ℕ) : a ≤ a^2 := Nat.le_self_pow (by decide) _
  exact ⟨(bound x).trans (by omega),(bound y).trans (by omega),
    (bound z).trans (by omega),(bound w).trans (by omega)⟩

def positions : List ℕ → ℕ
  | [] => 0
  | k :: ks => (1 <<< k) ||| positions ks

lemma position_mem {xs : List ℕ} {n : ℕ} (h : (positions xs).testBit n = true) : n ∈ xs := by
  induction xs with
  | nil => simp [positions] at h
  | cons k ks ih =>
    simp only [positions,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    rcases h with ⟨_,_⟩ | ht
    · exact List.mem_cons.mpr (Or.inl (by omega))
    · exact List.mem_cons_of_mem _ (ih ht)


def decode (i : ℕ) := (i%4096,i/4096%4096,i/4096/4096)
def assemble (i w : ℕ) : Tuple := ((decode i).1,(decode i).2.1,(decode i).2.2,w)
def index (t : Tuple) := t.1+4096*(t.2.1+4096*t.2.2.1)
lemma recover (i w : ℕ) : index (assemble i w) = i := by simp [index,assemble,decode,Nat.mod_add_div]
def hypSquared (q : ℕ × ℕ × ℕ) := (8*q.1+12*q.2.1)^2 + (15*q.2.2)^2
def valid (i : ℕ) : Bool := let q := decode i
  decide (0 < q.1+q.2.1 ∧ 0 < q.2.2 ∧ hypSquared q = (hypSquared q).sqrt ^ 2)
def offset (q : ℕ × ℕ × ℕ) := q.1^2+q.2.1^2+q.2.2^2
def squares := positions ((List.range 1024).map fun w => w^2)
def label (i : ℕ) := squares <<< offset (decode i)

lemma translate {i n : ℕ} (good : valid i = true) (h : (label i).testBit n = true) :
    ∃ w, assemble i w ∈ reps n := by
  obtain ⟨hxy,hzy,hs⟩ := of_decide_eq_true good
  simp only [label,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨w,_,hw⟩ := List.mem_map.mp (position_mem h.2)
  refine ⟨w,hxy,hzy,⟨(hypSquared (decode i)).sqrt,by change hypSquared (decode i) = _; simpa [pow_two] using hs⟩,?_⟩
  change offset (decode i)+w^2=n
  omega

def hits {α : Type*} (bits : α → ℕ) : List α → ℕ × ℕ
  | [] => (0,0)
  | x::xs =>
    let rest := hits bits xs
    (bits x ||| rest.1, (bits x &&& rest.1) ||| rest.2)

lemma single {α : Type*} (bits : α → ℕ) (xs : List α) (n : ℕ)
    (h : (hits bits xs).1.testBit n = true) : ∃ x ∈ xs, (bits x).testBit n = true := by
  induction xs with
  | nil => simp [hits] at h
  | cons x xs ih =>
    simp only [hits,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hx|ht
    · exact ⟨x,List.mem_cons_self,hx⟩
    · obtain ⟨y,hy,hb⟩ := ih ht
      exact ⟨y,List.mem_cons_of_mem _ hy,hb⟩

lemma double_hit {α : Type*} (bits : α → ℕ) (xs : List α) (n : ℕ) (hd : xs.Nodup)
    (h : (hits bits xs).2.testBit n = true) :
    ∃ x ∈ xs, ∃ y ∈ xs, x ≠ y ∧ (bits x).testBit n = true ∧ (bits y).testBit n = true := by
  induction xs with
  | nil => simp [hits] at h
  | cons x xs ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp hd
    simp only [hits,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true] at h
    rcases h with ⟨hx,ht⟩|h₂
    · obtain ⟨y,hy,hb⟩ := single bits xs n ht
      exact ⟨x,List.mem_cons_self,y,List.mem_cons_of_mem _ hy,fun eq => fresh (eq ▸ hy),hx,hb⟩
    · obtain ⟨y,hy,z,hz,ne,by',bz⟩ := ih distinct h₂
      exact ⟨y,List.mem_cons_of_mem _ hy,z,List.mem_cons_of_mem _ hz,ne,by',bz⟩



def mask : ℕ → ℕ
  | 0 => 1
  | k+1 => mask k ||| (mask k <<< (4 * 2^k))

lemma four {k n : ℕ} (h : (mask k).testBit n = true) : 4 ∣ n := by
  induction k generalizing n with
  | zero =>
    simp [mask,Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    simp [h]
  | succ k ih =>
    simp only [mask,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with a | ⟨a,b⟩
    · exact ih a
    · have hd := dvd_add (ih b) (dvd_mul_right 4 (2^k))
      rwa [Nat.sub_add_cancel a] at hd

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
def labels : List ℕ := [
  16777217, 16777230, 16781313, 16781315, 16785419, 16789504, 16793608, 16801797, 16809986, 33554434,
  33554437, 33554441, 33554460, 33562626, 33562630, 33562649, 33570819, 33570838, 33579008, 33579027,
  33587216, 33595405, 33603594, 33611783, 33619972, 33628161, 50331651, 50331673, 50331690, 50335746,
  50335750, 50335756, 50335869, 50339840, 50339862, 50339879, 50343939, 50343945, 50344058, 50348051,
  50348068, 50352128, 50352134, 50352247, 50356240, 50356257, 50360323, 50360436, 50364429, 50364446,
  50368512, 50368625, 50372618, 50372635, 50376814, 50380807, 50380824, 50385003, 50388996, 50389013,
  50393192, 50397185, 50397202, 50401381, 50405391, 50409570, 50413580, 50417759, 50421769, 50425948,
  50429958, 50434137, 50438147, 50442326, 50446336, 50450515, 50458704, 50466893, 50475082, 50483271,
  50491460, 50499649, 50507838, 50516027, 50524216, 50532405, 50540594, 50548783, 50556972, 50565161,
  50573350, 50581539, 50589728, 50597917, 50606106, 50614295, 50622484, 50630673, 50638862, 50647051,
  50655240, 50663429, 50671618, 67108868, 67108874, 67108882, 67108920, 67117057, 67117063, 67117071,
  67117109, 67125252, 67125260, 67125298, 67133441, 67133449, 67133487, 67141638, 67141676, 67149827,
  67149865, 67158016, 67158054, 67166243, 67174432, 67182621, 67190810, 67198999, 67207188, 67215377,
  67223566, 67231755, 67239944, 67248133, 67256322, 83886085, 83886150, 83886197, 83890187, 83890197,
  83890213, 83894274, 83894339, 83894386, 83898376, 83898386, 83898402, 83902528, 83902575, 83906565,
  83906575, 83906591, 83910717, 83910764, 83914754, 83914764, 83914780, 83918906, 83918953, 83922953,
  83922969, 83927095, 83927142, 83931142, 83931158, 83935284, 83935331, 83939331, 83939347, 83943473,
  83943520, 83947520, 83947536, 83951662, 83951709, 83955725, 83959851, 83959898, 83963914, 83968040,
  83968087, 83972103, 83976229, 83976276, 83980292, 83984418, 83984465, 83988481, 83992607, 83992654,
  84000796, 84000843, 84008985, 84009032, 84017174, 84017221, 84025363, 84025410, 84033552, 84033599,
  84041741, 84041788, 84049930, 84049977, 84058119, 84058166, 84066308, 84066355, 84074497, 84074544,
  84082733, 84090922, 84099111, 84107300, 84115489, 84123678, 84131867, 84140056, 84148245, 84156434,
  84164623, 84172812, 84181001, 84189190, 84197379, 84205568, 84447378, 84570213, 100663302, 100663303,
  100663311, 100663323, 100663346, 100663380, 100671491, 100671492, 100671500, 100671512, 100671535, 100671569,
  100679680, 100679681, 100679689, 100679701, 100679724, 100679758, 100687878, 100687890, 100687913, 100687947,
  100696067, 100696079, 100696102, 100696136, 100704256, 100704268, 100704291, 100704325, 100712457, 100712480,
  100712514, 100720646, 100720669, 100720703, 100728835, 100728858, 100728892, 100737024, 100737047, 100737081,
  100745236, 100745270, 100753425, 100753459, 100761614, 100761648, 100769803, 100769837, 100777992, 100778026,
  100786181, 100786215, 100794370, 100794404, 100802593, 100810782, 100818971, 100827160, 100835349, 100843538,
  100851727, 100859916, 100868105, 100876294, 100884483, 100892672, 101072999, 101081188, 101105755, 101138511,
  101253157, 101351425, 117440519, 117440523, 117440538, 117440557, 117440588, 117440610, 117444611, 117444619,
  117444624, 117444638, 117444744, 117448712, 117448727, 117448746, 117448777, 117448799, 117452800, 117452808,
  117452813, 117452827, 117452933, 117456897, 117456901, 117456916, 117456935, 117456966, 117456988, 117460997,
  117461002, 117461016, 117461122, 117465090, 117465105, 117465124, 117465155, 117465177, 117469186, 117469191,
  117469205, 117469311, 117473294, 117473313, 117473344, 117473366, 117477380, 117477394, 117477500, 117481483,
  117481502, 117481533, 117481555, 117485569, 117485583, 117485689, 117489672, 117489691, 117489722, 117489744,
  117493772, 117493878, 117497861, 117497880, 117497911, 117497933, 117501961, 117502067, 117506050, 117506069,
  117506100, 117506122, 117510150, 117510256, 117514258, 117514289, 117514311, 117518339, 117518445, 117522447,
  117522478, 117522500, 117526528, 117526634, 117530636, 117530667, 117530689, 117534823, 117538825, 117538856,
  117538878, 117543012, 117547014, 117547045, 117547067, 117551201, 117555203, 117555234, 117555256, 117559390,
  117563392, 117563423, 117563445, 117567579, 117571612, 117571634, 117575768, 117579801, 117579823, 117583957,
  117587990, 117588012, 117592146, 117596179, 117596201, 117600335, 117600427, 117604368, 117604390, 117608524,
  117612557, 117612579, 117616713, 117620746, 117620768, 117624902, 117628935, 117628957, 117633091, 117637124,
  117637146, 117641280, 117645313, 117645335, 117649469, 117649561, 117653524, 117657658, 117657750, 117661713,
  117665847, 117665939, 117669902, 117674036, 117678091, 117682225, 117682317, 117686280, 117690414, 117690506,
  117694469, 117698603, 117698695, 117702658, 117706792, 117706884, 117714981, 117723170, 117731359, 117731451,
  117739548, 117747737, 117747829, 117755926, 117756018, 117764115, 117764207, 117772304, 117772396, 117780493,
  117780585, 117788682, 117788774, 117796871, 117796963, 117805060, 117805152, 117813249, 117813341, 117821530,
  117829719, 117837908, 117846097, 117854286, 117862475, 117870664, 117878853, 117887042, 117895231, 117903420,
  117911609, 117919798, 117927987, 117936176, 117944365, 117952554, 117960743, 117968932, 117977121, 117985310,
  117993499, 118001688, 118009877, 118018066, 118026255, 118042633, 118050822, 134217736, 134217748, 134217764,
  134217840, 134225925, 134225937, 134225953, 134226029, 134234114, 134234126, 134234142, 134234218, 134242315,
  134242331, 134242407, 134250504, 134250520, 134250596, 134258693, 134258709, 134258785, 134266882, 134266898,
  134266974, 134275087, 134275163, 134283276, 134283352, 134291465, 134291541, 134299654, 134299730, 134307843,
  134307919, 134316032, 134316108, 134324297, 134332486, 134340675, 134348864, 134357053, 134365242, 134373431,
  134381620, 134389809, 134397998, 134406187, 134414376, 134422565, 134430754, 134438943, 134447132, 134455321,
  134463510, 134471699, 134479888, 134488077, 134496266, 134504455, 134512644, 134520833, 150994953, 150994988,
  150995019, 150995070, 150999049, 150999061, 150999079, 151003142, 151003177, 151003208, 151003259, 151007238,
  151007250, 151007268, 151011331, 151011366, 151011397, 151011448, 151015427, 151015439, 151015457, 151019520,
  151019555, 151019586, 151019637, 151023616, 151023628, 151023646, 151027744, 151027775, 151027826, 151031817,
  151031835, 151035933, 151035964, 151036015, 151040006, 151040024, 151044122, 151044153, 151044204, 151048195,
  151048213, 151052311, 151052342, 151052393, 151056384, 151056402, 151060500, 151060531, 151060582, 151064591,
  151068689, 151068720, 151068771, 151072780, 151076878, 151076909, 151076960, 151080969, 151085067, 151085098,
  151085149, 151089158, 151093256, 151093287, 151093338, 151097347, 151101445, 151101476, 151101527, 151105536,
  151109634, 151109665, 151109716, 151117854, 151117905, 151126043, 151126094, 151134232, 151134283, 151142421,
  151142472, 151150610, 151150661, 151158799, 151158850, 151163046, 151166988, 151167039, 151175177, 151175228,
  151183366, 151183417, 151191555, 151191606, 151199744, 151199795, 151207984, 151212180, 151216173, 151220369,
  151224362, 151232551, 151236747, 151240740, 151244936, 151248929, 151257118, 151261314, 151265307, 151273496,
  151277692, 151281685, 151285881, 151289874, 151294070, 151298063, 151302259, 151306252, 151310448, 151314441,
  151318637, 151322630, 151326826, 151330819, 151335015, 151339008, 151343204, 151359582, 151367771, 151375960,
  151384149, 151392338, 151400527, 151408716, 151416905, 151425094, 151441472, 151449661, 151457850, 151490606,
  151506984, 151523362, 151531551, 151539740, 151556118, 167772170, 167772185, 167772205, 167772237, 167772300,
  167780359, 167780374, 167780394, 167780426, 167788548, 167788563, 167788583, 167788615, 167796737, 167796752,
  167796772, 167796804, 167804941, 167804961, 167804993, 167805056, 167813130, 167813150, 167813182, 167813245,
  167821319, 167821339, 167821371, 167821434, 167829508, 167829528, 167829560, 167829623, 167837697, 167837717,
  167837749, 167837812, 167845906, 167845938, 167846001, 167854127, 167854190, 167862284, 167862316, 167862379,
  167870473, 167870505, 167870568, 167878662, 167878694, 167878757, 167886851, 167886883, 167886946, 167895040,
  167895072, 167895135, 167903261, 167903324, 167911450, 167911513, 167919639, 167919702, 167927828, 167927891,
  167936080, 167944206, 167944269, 167952395, 167952458, 167960584, 167960647, 167968773, 167968836, 167976962,
  167977025, 167985214, 167993403, 168001592, 168009781, 168017970, 168026159, 168034348, 168042537, 168050726,
  168058915, 168067104, 168075293, 168075387, 168083482, 168091671, 168091765, 168099860, 168108049, 168108143,
  168116238, 168124427, 168124521, 168132616, 168132710, 168140805, 168148994, 168149088, 168157277, 168173655,
  168181844, 168190033, 168198222, 168214600, 168271923, 184549387, 184549394, 184549411, 184553498, 184553520,
  184553537, 184553583, 184557576, 184557583, 184557600, 184557719, 184561666, 184561687, 184561709, 184561726,
  184561772, 184565765, 184565772, 184565789, 184569876, 184569898, 184569915, 184569961, 184573954, 184573961,
  184573978, 184574097, 184578065, 184578087, 184578104, 184578150, 184582167, 184582286, 184586254, 184586276,
  184586293, 184586339, 184590339, 184590356, 184590475, 184594443, 184594465, 184594482, 184594528, 184598528,
  184598545, 184602632, 184602654, 184602671, 184602717, 184606734, 184606853, 184610821, 184610843, 184610860,
  184610906, 184614923, 184615042, 184619010, 184619032, 184619049, 184619095, 184619171, 184623112, 184623231,
  184627221, 184627238, 184627284, 184631301, 184635410, 184635427, 184635473, 184639490, 184639609, 184643599,
  184643616, 184643662, 184647798, 184651788, 184651805, 184651851, 184651927, 184655987, 184659977, 184659994,
  184660040, 184660116, 184664176, 184668166, 184668183, 184668229, 184668305, 184672365, 184676355, 184676372,
  184676418, 184676494, 184680554, 184684544, 184684561, 184684607, 184684683, 184688743, 184692750, 184692796,
  184696932, 184700939, 184700985, 184701061, 184705121, 184709128, 184709174, 184713310, 184717317, 184717363,
  184717439, 184721499, 184725506, 184725552, 184725628, 184729688, 184733741, 184733817, 184737877, 184741930,
  184742006, 184746066, 184750119, 184750195, 184754255, 184758308, 184758384, 184762444, 184766497, 184766573,
  184770633, 184774686, 184774762, 184778822, 184782875, 184782951, 184787011, 184791064, 184791140, 184795200,
  184799253, 184799329, 184803389, 184807442, 184807518, 184811578, 184815631, 184815707, 184819767, 184823820,
  184823896, 184827956, 184832009, 184832085, 184836145, 184840198, 184840274, 184844334, 184848387, 184848463,
  184852523, 184856576, 184856652, 184860712, 184864841, 184868901, 184873030, 184877090, 184881219, 184885279,
  184889408, 184893468, 184897597, 184901657, 184905786, 184909846, 184913975, 184918035, 184922164, 184926224,
  184934413, 184938542, 184942602, 184946731, 184950791, 184954920, 184958980, 184963109, 184967169, 184979487,
  184987676, 184995865, 185004054, 185012243, 185020432, 185028621, 185036810, 185053188, 185061377, 185180269,
  201326604, 201326606, 201326622, 201326646, 201326692, 201334793, 201334795, 201334811, 201334835, 201334881,
  201342982, 201342984, 201343000, 201343024, 201343070, 201351173, 201351213, 201351259, 201359360, 201359362,
  201359378, 201359402, 201359448, 201367567, 201367591, 201367637, 201375756, 201375780, 201375826, 201383945,
  201383969, 201384015, 201392134, 201392158, 201392204, 201400323, 201400347, 201400393, 201408512, 201408536,
  201408582, 201416725, 201416771, 201424914, 201424960, 201425028, 201433103, 201433149, 201433217, 201441292,
  201441338, 201449481, 201449527, 201449595, 201457670, 201457716, 201457784, 201465859, 201465905, 201465973,
  201474048, 201474094, 201474162, 201482283, 201482351, 201490472, 201490540, 201498661, 201498729, 201506850,
  201506918, 201515039, 201515107, 201523228, 201523296, 201531417, 201531485, 201539606, 201539674, 201547795,
  201547863, 201555984, 201556052, 201564173, 201564241, 201572362, 201572430, 201580551, 201580619, 201588740,
  201588808, 201596929, 201596997, 201605186, 201613375, 201621564, 201629753, 201637942, 201646131, 201654320,
  201662509, 201670698, 201678887, 201687076, 201695265, 201703454, 201711643, 201719832, 201728021, 201736210,
  201744399, 201752588, 201760777, 201768966, 201777155, 201785344, 218103821, 218103835, 218103858, 218107906,
  218107935, 218107961, 218107996, 218112010, 218112024, 218112047, 218116124, 218116150, 218116185, 218116249,
  218120199, 218120213, 218120236, 218124313, 218124339, 218124374, 218124438, 218128402, 218128425, 218132502,
  218132528, 218132563, 218132627, 218136577, 218136591, 218136614, 218140691, 218140717, 218140752, 218140816,
  218144780, 218144803, 218144935, 218148906, 218148941, 218152969, 218152992, 218157069, 218157095, 218157130,
  218157194, 218161158, 218161181, 218161313, 218165258, 218165284, 218165319, 218165383, 218169347, 218169370,
  218173447, 218173473, 218173508, 218173572, 218177536, 218177559, 218177691, 218181662, 218181697, 218181761,
  218185748, 218189825, 218189851, 218189886, 218189950, 218193937, 218194069, 218198040, 218198075, 218198139,
  218202126, 218206229, 218206264, 218206328, 218210315, 218210447, 218214418, 218214453, 218214517, 218218504,
  218222607, 218222642, 218222706, 218226693, 218226825, 218230796, 218230831, 218230895, 218238985, 218239020,
  218239084, 218243203, 218247174, 218247209, 218247273, 218251392, 218255363, 218255398, 218255462, 218259581,
  218263552, 218263587, 218263651, 218267770, 218271776, 218271840, 218275959, 218279965, 218280029, 218284148,
  218288154, 218288218, 218292337, 218296343, 218296407, 218300526, 218304532, 218304596, 218308715, 218312721,
  218312785, 218316904, 218320910, 218320974, 218325093, 218329099, 218329163, 218333282, 218337288, 218337352,
  218341471, 218345477, 218345541, 218345647, 218349660, 218353666, 218353730, 218357849, 218361919, 218366038,
  218370108, 218370214, 218374227, 218378297, 218382416, 218386486, 218390605, 218394675, 218398794, 218402864,
  218402970, 218406983, 218411053, 218411159, 218415172, 218419242, 218423361, 218427431, 218427537, 218431550,
  218435620, 218435726, 218439739, 218443809, 218447928, 218451998, 218456117, 218460187, 218464306, 218468376,
  218468482, 218472495, 218476565, 218476671, 218480684, 218484754, 218488873, 218492943, 218493049, 218497062,
  218501132, 218501238, 218505251, 218509321, 218513440, 218517510, 218517616, 218521629, 218525699, 218533888,
  218533994, 218538007, 218542183, 218546196, 218550372, 218554385, 218558561, 218566750, 218570763, 218574939,
  218578952, 218583128, 218587141, 218591317, 218595330, 218599506, 218624073, 218632262, 218640451, 218656829,
  218665018, 218673207, 218689585, 218697774, 218705963, 218714152, 218722341, 218730530, 218763286, 234881033,
  234881038, 234881046, 234881049, 234881059, 234881076, 234881087, 234881114, 234889222, 234889227, 234889235,
  234889238, 234889248, 234889265, 234889276, 234889303, 234897424, 234897427, 234897437, 234897454, 234897465,
  234897492, 234905600, 234905605, 234905616, 234905626, 234905643, 234905654, 234905681, 234913794, 234913802,
  234913805, 234913815, 234913832, 234913843, 234913870, 234921991, 234921994, 234922004, 234922021, 234922032,
  234922059, 234922121, 234930180, 234930183, 234930193, 234930210, 234930221, 234930248, 234938369, 234938372,
  234938382, 234938399, 234938410, 234938437, 234938499, 234946561, 234946571, 234946588, 234946599, 234946626,
  234946688, 234954760, 234954777, 234954788, 234954815, 234954877, 234962966, 234962977, 234963004, 234963066,
  234971138, 234971155, 234971166, 234971193, 234971255, 234979344, 234979355, 234979382, 234979444, 234987533,
  234987544, 234987571, 234987633, 234995722, 234995733, 234995760, 234995822, 235003911, 235003922, 235003949,
  235004011, 235012100, 235012111, 235012138, 235012200, 235020289, 235020300, 235020327, 235020389, 235028489,
  235028516, 235028578, 235036678, 235036705, 235036767, 235044867, 235044894, 235044956, 235045000, 235053056,
  235053083, 235053145, 235061272, 235061334, 235069461, 235069523, 235069567, 235077650, 235077712, 235077756,
  235085839, 235085901, 235085945, 235094028, 235094090, 235102217, 235102279, 235102323, 235110406, 235110468,
  235118595, 235118657, 235118701, 235126784, 235126846, 235126890, 235135035, 235135079, 235143224, 235143268,
  235151413, 235151457, 235159602, 235159646, 235167791, 235167835, 235175980, 235176024, 235184169, 235184213,
  235192358, 235192402, 235200547, 235200591, 235208736, 235208780, 235216925, 235216969, 235225114, 235225158,
  235233303, 235233347, 235241492, 235241536, 235249681, 235249725, 235257870, 235257914, 235266059, 235266103,
  235274248, 235274292, 235282437, 235282481, 235290626, 235290670, 235298859, 235307048, 235315237, 235323426,
  235331615, 235339804, 235347993, 235356182, 235364371, 235372560, 235405316, 235413505, 251658255, 251658274,
  251658365, 251662352, 251662372, 251662402, 251662450, 251666444, 251666554, 251670541, 251670561, 251670591,
  251670639, 251674633, 251674652, 251674743, 251678730, 251678750, 251678780, 251678828, 251682822, 251682841,
  251682932, 251686919, 251686939, 251686969, 251687017, 251691011, 251691030, 251691121, 251695108, 251695128,
  251695158, 251695206, 251699200, 251699219, 251699310, 251703297, 251703317, 251703347, 251703395, 251707408,
  251707499, 251711506, 251711536, 251711584, 251715597, 251715688, 251715773, 251719695, 251719725, 251719773,
  251723786, 251723877, 251727884, 251727914, 251727962, 251731975, 251732066, 251732151, 251736073, 251736103,
  251736151, 251740164, 251740255, 251744262, 251744292, 251744340, 251748353, 251748444, 251752451, 251752481,
  251752529, 251756633, 251760640, 251760670, 251760718, 251764822, 251768859, 251768907, 251773011, 251777048,
  251777096, 251781200, 251785237, 251785285, 251789389, 251793426, 251793474, 251797578, 251797663, 251801615,
  251801663, 251805767, 251809804, 251809852, 251813956, 251814041, 251817993, 251818041, 251822145, 251826182,
  251826230, 251830334, 251830419, 251834371, 251834419, 251838523, 251842560, 251842608, 251846712, 251846797,
  251850797, 251854901, 251858986, 251863090, 251863175, 251867175, 251871279, 251871364, 251875364, 251879468,
  251879553, 251883553, 251887657, 251891742, 251895846, 251895931, 251899931, 251904035, 251908120, 251912224,
  251912309, 251916309, 251920413, 251920498, 251924498, 251928602, 251928687, 251932687, 251936791, 251936876,
  251940876, 251944980, 251945065, 251949065, 251953169, 251953254, 251957254, 251961358, 251961443, 251965443,
  251969547, 251969632, 251973632, 251977736, 251977821, 251985925, 251986010, 251994114, 251994199, 252002388,
  252010577, 252018766, 252026955, 252035144, 252043333, 252051522, 252059711, 252067900, 252076089, 252084278,
  252092467, 252100656, 252108845, 252117034, 252125223, 252133412, 252141601, 252149790, 252157979, 252166168,
  252174357, 252182546, 252190735, 252198924, 252207113, 252215302, 252223491, 268435472, 268435496, 268435528,
  268439563, 268439573, 268439582, 268439596, 268439638, 268439661, 268443661, 268443685, 268443717, 268447745,
  268447752, 268447762, 268447771, 268447785, 268447827, 268447850, 268451850, 268451874, 268451906, 268455951,
  268455960, 268455974, 268456016, 268456039, 268456077, 268460039, 268460063, 268460095, 268464140, 268464149,
  268464163, 268464205, 268464228, 268468228, 268468252, 268468284, 268472329, 268472338, 268472352, 268472394,
  268472417, 268476441, 268476473, 268480518, 268480527, 268480541, 268480583, 268480606, 268480644, 268484630,
  268484662, 268488707, 268488716, 268488730, 268488772, 268488795, 268488833, 268492819, 268492851, 268496896,
  268496905, 268496919, 268496961, 268496984, 268497022, 268501008, 268501040, 268505094, 268505108, 268505150,
  268505173, 268505211, 268509197, 268509229, 268513283, 268513297, 268513339, 268513362, 268513400, 268517386,
  268517418, 268521472, 268521486, 268521528, 268521551, 268521589, 268525575, 268525607, 268529675, 268529717,
  268529740, 268529778, 268533764, 268533796, 268537864, 268537906, 268537929, 268537967, 268541953, 268541985,
  268546053, 268546095, 268546118, 268546156, 268550174, 268554284, 268554307, 268554345, 268558363, 268562473,
  268562496, 268562534, 268566552, 268570662, 268570685, 268570723, 268574741, 268578851, 268578874, 268578912,
  268582930, 268587040, 268587063, 268587101, 268591119, 268595229, 268595252, 268595290, 268599308, 268603418,
  268603441, 268603479, 268607497, 268611607, 268611630, 268611668, 268615686, 268619796, 268619819, 268619857,
  268623875, 268627985, 268628008, 268628046, 268632064, 268636174, 268636197, 268636235, 268644363, 268644386,
  268644424, 268652552, 268652575, 268652613, 268660741, 268660764, 268660802, 268668930, 268668953, 268668991,
  268677142, 268677180, 268685331, 268685369, 268693520, 268693558, 268701709, 268701747, 268709898, 268709936,
  268718087, 268718125, 268726276, 268726314, 268734465, 268734503, 268738673, 268742692, 268746862, 268750881,
  268755051, 268759070, 268763240, 268767259, 268775448, 268779618, 268783637, 268791826, 268800015, 268804185,
  268808204, 268816393, 268820563, 268824582, 268828752, 268832771, 268840960, 268845130, 268853319, 268861508,
  268869697, 268877886, 268902453, 268918831, 268927020, 268943398, 268967965, 268976154, 269033477, 285212676,
  285212689, 285212833, 285216809, 285216816, 285216843, 285216854, 285220865, 285220878, 285224998, 285225005,
  285225032, 285225043, 285229067, 285229211, 285233187, 285233194, 285233221, 285233232, 285237256, 285241376,
  285241383, 285241410, 285241421, 285245445, 285245589, 285249565, 285249572, 285249599, 285249610, 285253634,
  285257754, 285257761, 285257788, 285257799, 285265943, 285265950, 285265977, 285265988, 285270156, 285274132,
  285274139, 285274166, 285274177, 285278345, 285282321, 285282328, 285282355, 285282366, 285290510, 285290517,
  285290544, 285290555, 285294723, 285298699, 285298706, 285298733, 285298744, 285302912, 285306888, 285306895,
  285306922, 285306933, 285311101, 285315077, 285315084, 285315111, 285315122, 285319290, 285323273, 285323300,
  285323311, 285327479, 285331462, 285331489, 285331500, 285335668, 285339651, 285339678, 285339689, 285343857,
  285347840, 285347867, 285347878, 285352046, 285356056, 285356067, 285360235, 285364245, 285364256, 285368424,
  285372434, 285372445, 285376613, 285380623, 285380634, 285384802, 285388812, 285388823, 285392991, 285397001,
  285397012, 285401180, 285401257, 285405190, 285405201, 285409369, 285413379, 285413390, 285417558, 285421568,
  285421579, 285425747, 285429768, 285433936, 285437957, 285442125, 285446146, 285450314, 285450391, 285458503,
  285466692, 285466769, 285474881, 285483070, 285483147, 285491259, 285499448, 285499525, 285507637, 285515826,
  285515903, 285524015, 285532204, 285532281, 285532313, 285540393, 285548582, 285548659, 285548691, 285556771,
  285556848, 285564960, 285565037, 285573149, 285581338, 285581415, 285581447, 285589527, 285597716, 285597793,
  285605905, 285614094, 285614171, 285614203, 285622283, 285622360, 285622392, 285630472, 285630549, 285630581,
  285638661, 285638738, 285646850, 285646927, 285646959, 285655116, 285663305, 285679715, 285696061, 285696093,
  285704250, 285712439, 285712471, 285728817, 285728849, 285745195, 285745227, 285761573, 285761605, 285769762,
  285777951, 285794329, 285802518, 285802550, 285810707, 285810739, 285843495, 285859841, 285859873, 301989906,
  301989909, 301989933, 301989969, 301989976, 301998095, 301998098, 301998122, 301998158, 301998165, 301998227,
  302006284, 302006287, 302006311, 302006347, 302006354, 302014473, 302014476, 302014500, 302014536, 302014543,
  302022662, 302022689, 302022725, 302022732, 302030851, 302030854, 302030878, 302030914, 302030921, 302030983,
  302039040, 302039103, 302039110, 302039172, 302047232, 302047256, 302047292, 302047299, 302047361, 302055445,
  302055481, 302055488, 302055550, 302063634, 302063670, 302063677, 302063739, 302071823, 302071859, 302071866,
  302071928, 302080012, 302080048, 302080055, 302088237, 302088244, 302088306, 302096390, 302096426, 302096433,
  302096495, 302104579, 302104615, 302104622, 302104684, 302112768, 302112804, 302112811, 302120993, 302121000,
  302121062, 302129182, 302129189, 302129251, 302137371, 302137378, 302137440, 302145560, 302145567, 302145629,
  302153749, 302153756, 302153818, 302161938, 302161945, 302162007, 302170127, 302170134, 302170196, 302178316,
  302178323, 302178385, 302186512, 302186574, 302194694, 302194701, 302194763, 302202883, 302202890, 302202952,
  302211072, 302211079, 302211141, 302219268, 302219330, 302227457, 302227519, 302235708, 302243897, 302252086,
  302260275, 302268464, 302276653, 302284842, 302293031, 302301220, 302309409, 302317598, 302325787, 302333976,
  302342165, 302350354, 302358543, 302366732, 302374921, 302383110, 302391299, 302399488, 302424157, 302448724,
  302489669, 302538803, 302563370, 318767123, 318767167, 318767214, 318771207, 318771246, 318771284, 318775356,
  318775403, 318779396, 318779435, 318779473, 318783545, 318787585, 318787624, 318787662, 318791690, 318791734,
  318791781, 318795813, 318795851, 318799879, 318799923, 318799970, 318804002, 318804040, 318808112, 318808159,
  318812191, 318812229, 318816301, 318816348, 318820380, 318820418, 318824490, 318824537, 318828569, 318828607,
  318832679, 318832726, 318836758, 318840868, 318840915, 318844947, 318844985, 318849057, 318849104, 318853136,
  318853174, 318853290, 318857246, 318857293, 318861325, 318861363, 318861479, 318865435, 318865482, 318869514,
  318869552, 318873624, 318873671, 318877703, 318877741, 318877857, 318881813, 318881860, 318885892, 318885930,
  318886046, 318890002, 318890049, 318894081, 318894119, 318898191, 318898238, 318902308, 318906380, 318906427,
  318910497, 318914569, 318914616, 318918686, 318918802, 318922758, 318922805, 318926875, 318930947, 318930994,
  318935064, 318939136, 318939183, 318943253, 318947372, 318951442, 318951558, 318955561, 318959631, 318959747,
  318963750, 318967820, 318967936, 318971939, 318976009, 318976125, 318980128, 318984198, 318984314, 318988317,
  318992387, 318992503, 318996506, 319000576, 319004695, 319008881, 319012884, 319017070, 319021073, 319025259,
  319029262, 319033448, 319037451, 319041637, 319045640, 319049826, 319053829, 319058015, 319062018, 319066204,
  319074393, 319082582, 319090771, 319098960, 319103119, 319107149, 319115338, 319119497, 319123527, 319131716,
  319139905, 319148094, 319152253, 319156283, 319164472, 319172661, 319180850, 319185009, 319189039, 319197228,
  319205417, 319213606, 319217765, 319221795, 319234143, 319246362, 319254551, 319262740, 319266899, 319279118,
  319283277, 319303685, 319311874, 319332411, 319348789, 319365167, 319447057, 319463435, 319475790, 335544340,
  335544370, 335544410, 335552529, 335552559, 335552599, 335560718, 335560748, 335560788, 335568907, 335568937,
  335568977, 335569041, 335577096, 335577126, 335577166, 335585285, 335585355, 335585419, 335593474, 335593504,
  335593544, 335601693, 335601733, 335609882, 335609922, 335609986, 335618111, 335626260, 335626300, 335626364,
  335634449, 335634489, 335634553, 335642638, 335642678, 335642742, 335650867, 335650931, 335659016, 335659056,
  335659120, 335667205, 335667245, 335667309, 335675394, 335675434, 335675498, 335683623, 335683687, 335691812,
  335691876, 335700001, 335700065, 335716379, 335716443, 335724568, 335724632, 335732757, 335732821, 335740946,
  335741010, 335749135, 335749199, 335757324, 335757388, 335765513, 335765577, 335773702, 335773766, 335781891,
  335781955, 335790080, 335790144, 335798333, 335806522, 335814711, 335822900, 335831089, 335839278, 335847467,
  335855656, 335863845, 335880223, 335888412, 335896601, 335904790, 335912979, 335921168, 335929357, 335937546,
  335945735, 335953924, 335962113, 336158775, 352321546, 352321569, 352321614, 352321671, 352325644, 352325655,
  352325683, 352325702, 352325725, 352325754, 352329735, 352329746, 352329758, 352329803, 352329860, 352333833,
  352333844, 352333857, 352333872, 352333914, 352333943, 352337924, 352337935, 352337947, 352337992, 352338049,
  352342022, 352342033, 352342046, 352342061, 352342103, 352342132, 352346113, 352346136, 352346181, 352346238,
  352350211, 352350235, 352350250, 352350269, 352350292, 352350321, 352354325, 352354370, 352354427, 352358400,
  352358411, 352358424, 352358439, 352358458, 352358481, 352358510, 352362502, 352362514, 352362559, 352362616,
  352366613, 352366628, 352366647, 352366670, 352366699, 352370691, 352370703, 352370748, 352370805, 352374789,
  352374802, 352374817, 352374836, 352374859, 352374888, 352378880, 352378892, 352378937, 352378994, 352382978,
  352382991, 352383006, 352383025, 352383048, 352383077, 352387081, 352387126, 352387183, 352391180, 352391195,
  352391214, 352391237, 352391266, 352395270, 352395315, 352395372, 352395412, 352399369, 352399384, 352399426,
  352399455, 352403504, 352403561, 352407558, 352407592, 352407615, 352407644, 352411648, 352411693, 352411750,
  352415747, 352415762, 352415781, 352415804, 352415833, 352419882, 352419939, 352419979, 352423936, 352423951,
  352423970, 352423993, 352424022, 352428071, 352428128, 352432140, 352432159, 352432182, 352432211, 352436260,
  352436317, 352436357, 352440329, 352440348, 352440371, 352440400, 352444449, 352444506, 352444546, 352448518,
  352448537, 352448560, 352448589, 352452695, 352452735, 352456726, 352456749, 352456778, 352460827, 352460884,
  352460924, 352464915, 352464938, 352464967, 352469016, 352469073, 352469113, 352473104, 352473127, 352473156,
  352477205, 352477262, 352477302, 352481293, 352481316, 352481345, 352485451, 352489482, 352489505, 352489534,
  352493583, 352493640, 352493680, 352493733, 352497671, 352497694, 352497723, 352501772, 352501829, 352501869,
  352505860, 352505883, 352505912, 352509961, 352510018, 352510058, 352514072, 352514101, 352518150, 352518207,
  352518247, 352522261, 352522290, 352526339, 352526396, 352526436, 352530450, 352530479, 352534528, 352534585,
  352534625, 352538639, 352538668, 352542774, 352542814, 352546828, 352546857, 352550963, 352551003, 352555017,
  352555046, 352559192, 352559245, 352563206, 352563235, 352567341, 352567381, 352571395, 352571424, 352575530,
  352575570, 352575623, 352579584, 352579613, 352583719, 352583759, 352591908, 352591948, 352592001, 352596114,
  352600137, 352600190, 352604180, 352608286, 352608326, 352608379, 352612369, 352616475, 352616515, 352620681,
  352624664, 352624704, 352624757, 352628747, 352628870, 352632853, 352632893, 352637059, 352641042, 352641082,
  352641135, 352645125, 352645248, 352649231, 352649271, 352649324, 352653314, 352653437, 352657420, 352657460,
  352657513, 352661626, 352665609, 352665649, 352673798, 352673838, 352673891, 352681987, 352682027, 352682080,
  352686193, 352690176, 352690216, 352690269, 352694382, 352698405, 352698458, 352702571, 352706594, 352706647,
  352706713, 352710760, 352714783, 352714836, 352718949, 352723025, 352723091, 352727138, 352731161, 352731214,
  352735327, 352739350, 352739403, 352743516, 352747539, 352747592, 352751705, 352755728, 352755781, 352759894,
  352763917, 352763970, 352768083, 352772106, 352772159, 352772225, 352776272, 352780295, 352780348, 352784461,
  352788484, 352788537, 352788603, 352792650, 352796673, 352796726, 352800839, 352804915, 352809028, 352813104,
  352817217, 352821293, 352821359, 352825406, 352829482, 352833595, 352837671, 352841784, 352845860, 352849973,
  352854049, 352854115, 352858162, 352862238, 352866351, 352870427, 352870493, 352878616, 352882729, 352886805,
  352886871, 352899107, 352903183, 352903249, 352907296, 352915485, 352919561, 352931863, 352935939, 352952383,
  352968761, 353001517, 369098765, 369098774, 369098788, 369098807, 369098822, 369098851, 369106963, 369106977,
  369106996, 369107011, 369107040, 369115143, 369115152, 369115166, 369115185, 369115200, 369115229, 369115263,
  369123332, 369123341, 369123355, 369123374, 369123389, 369123418, 369131521, 369131530, 369131544, 369131563,
  369131578, 369131607, 369131641, 369139719, 369139733, 369139752, 369139767, 369139796, 369139830, 369147908,
  369147922, 369147941, 369147956, 369147985, 369148019, 369156097, 369156111, 369156130, 369156145, 369156174,
  369156208, 369164319, 369164334, 369164363, 369164397, 369172489, 369172508, 369172523, 369172552, 369172586,
  369180678, 369180697, 369180712, 369180741, 369180775, 369188867, 369188886, 369188901, 369188930, 369188964,
  369197056, 369197090, 369197119, 369197153, 369205264, 369205279, 369205308, 369205342, 369213468, 369213497,
  369213531, 369221642, 369221657, 369221686, 369221720, 369229831, 369229846, 369229875, 369229909, 369238020,
  369238035, 369238064, 369238098, 369246209, 369246224, 369246253, 369246287, 369254413, 369254442, 369254476,
  369262602, 369262631, 369262665, 369270791, 369270820, 369270854, 369278980, 369279043, 369287169, 369287198,
  369287232, 369295387, 369295421, 369303576, 369303610, 369311765, 369311799, 369319954, 369319988, 369328143,
  369328177, 369336332, 369336366, 369344521, 369344555, 369352710, 369352744, 369360899, 369360933, 369369088,
  369369122, 369377311, 369385500, 369393689, 369393781, 369401878, 369410067, 369410159, 369418256, 369426445,
  369426537, 369434634, 369442823, 369442915, 369451012, 369459201, 369459293, 369467482, 369475671, 369483860,
  369508427, 369516616, 369541183, 369582128, 369590317, 369606695, 369623073, 369688668, 385875987, 385880120,
  385880157, 385880166, 385884180, 385888309, 385888346, 385888355, 385888414, 385892365, 385892369, 385896498,
  385896535, 385896544, 385900554, 385900558, 385904687, 385904724, 385904733, 385904792, 385908743, 385912876,
  385912913, 385912922, 385912981, 385916932, 385916936, 385921065, 385921102, 385921111, 385925121, 385925125,
  385929254, 385929291, 385929300, 385929359, 385933314, 385937443, 385937480, 385937489, 385937548, 385945632,
  385945669, 385945678, 385945737, 385953821, 385953858, 385953867, 385962010, 385962115, 385970199, 385970236,
  385970245, 385970304, 385978388, 385978425, 385978434, 385978493, 385986614, 385986623, 385986682, 385994766,
  385994803, 385994812, 385994871, 386002955, 386002992, 386003060, 386011144, 386011181, 386011190, 386011249,
  386019333, 386019370, 386019379, 386019438, 386027522, 386027559, 386027568, 386027627, 386035748, 386035757,
  386035816, 386043937, 386043946, 386044005, 386052126, 386052135, 386052194, 386060315, 386060324, 386060383,
  386068504, 386068513, 386068572, 386076693, 386076702, 386076761, 386084882, 386084891, 386084950, 386093071,
  386093080, 386093139, 386101260, 386101269, 386101328, 386109449, 386109458, 386109517, 386117638, 386117647,
  386117706, 386125827, 386125836, 386125895, 386134016, 386134025, 386134084, 386142214, 386142273, 386150403,
  386150462, 386158651, 386166840, 386175029, 386183218, 386191407, 386207785, 386224163, 386232352, 386256919,
  386265108, 386273297, 386289675, 386297864, 386306053, 386310307, 386314242, 386408549, 386441305, 386457709,
  386474061, 386506843, 386523195, 386539573, 386572329, 386621463, 386670623, 402653208, 402653212, 402653244,
  402653292, 402661397, 402661401, 402661433, 402661481, 402669586, 402669590, 402669622, 402669670, 402677775,
  402677811, 402685964, 402685968, 402686000, 402686048, 402694153, 402694157, 402694189, 402694237, 402702346,
  402702426, 402710531, 402710567, 402710615, 402718720, 402718724, 402718756, 402718804, 402726913, 402726993,
  402735134, 402735182, 402743323, 402743371, 402751512, 402751560, 402759701, 402759749, 402767890, 402767938,
  402776079, 402776127, 402784268, 402784316, 402792457, 402792505, 402792597, 402800646, 402800694, 402808835,
  402808883, 402817024, 402817072, 402825261, 402833450, 402833542, 402841639, 402841731, 402849828, 402858109,
  402866206, 402874487, 402882584, 402882676, 402890773, 402898962, 402899054, 402907151, 402907243, 402915340,
  402915432, 402923529, 402923621, 402931718, 402931810, 402939907, 402939999, 402948096, 402956377, 402964566,
  402972755, 402980944, 402989133, 402997322, 403005511, 403013700, 403021889, 403030078, 403038267, 403046456,
  403054645, 403062834, 403071023, 403087401, 403095590, 403103779, 403111968, 403120157, 403136535, 403144724,
  403152913, 403169291, 403185669, 419430425, 419434607, 419438614, 419442746, 419442796, 419446803, 419450935,
  419450985, 419454992, 419459124, 419459174, 419463181, 419467313, 419467363, 419471370, 419475502, 419475552,
  419479559, 419483691, 419483741, 419487748, 419491880, 419491930, 419492010, 419500069, 419500119, 419500199,
  419508308, 419516497, 419524636, 419524686, 419524766, 419532825, 419532875, 419532955, 419541014, 419541064,
  419549253, 419549333, 419557392, 419557442, 419565581, 419565631, 419573770, 419573820, 419573900, 419581959,
  419582009, 419582089, 419590148, 419590198, 419598337, 419598387, 419606576, 419614765, 419614845, 419622954,
  419623034, 419631143, 419639332, 419639412, 419647521, 419647601, 419655710, 419655790, 419663899, 419663979,
  419672088, 419672168, 419680277, 419680357, 419688466, 419688546, 419696735, 419704844, 419704924, 419713033,
  419713113, 419721222, 419729411, 419729491, 419737600, 419737680, 419745869, 419754058, 419762247, 419770436,
  419778625, 419786814, 419795003, 419803192, 419811381, 419819570, 419827759, 419835948, 419844137, 419852326,
  419860515, 419868704, 419876893, 419885082, 419893271, 419901460, 419909649, 419917838, 419926027, 419934216,
  419942405, 419950594, 436207642, 436207670, 436207681, 436207716, 436207733, 436215812, 436215831, 436215859,
  436215870, 436215905, 436215922, 436224020, 436224048, 436224059, 436224094, 436232209, 436232237, 436232248,
  436232283, 436232300, 436240398, 436240426, 436240437, 436240472, 436240489, 436248587, 436248615, 436248626,
  436248661, 436248678, 436256804, 436256815, 436256850, 436256867, 436264965, 436264993, 436265004, 436265039,
  436265056, 436273154, 436273182, 436273228, 436273245, 436281371, 436281382, 436281417, 436281434, 436289560,
  436289571, 436289606, 436289623, 436297749, 436297795, 436297812, 436305938, 436305949, 436305984, 436306001,
  436314138, 436314173, 436314190, 436322316, 436322362, 436322379, 436330505, 436330516, 436330551, 436330568,
  436338694, 436338740, 436338757, 436346883, 436346894, 436346929, 436346946, 436355072, 436355083, 436355118,
  436355135, 436363307, 436363324, 436363394, 436371461, 436371496, 436371513, 436379650, 436379685, 436379702,
  436379772, 436387874, 436387891, 436387961, 436396063, 436396080, 436396150, 436404252, 436404269, 436412441,
  436412458, 436412528, 436420630, 436420647, 436420717, 436428819, 436428836, 436428906, 436437008, 436437095,
  436445197, 436445214, 436445284, 436453386, 436453403, 436453473, 436461575, 436461592, 436461662, 436469781,
  436469851, 436477953, 436477970, 436478040, 436486229, 436494348, 436494418, 436502537, 436502607, 436510726,
  436510796, 436518915, 436518985, 436527104, 436527174, 436535363, 436543552, 436551741, 436559930, 436568119,
  436576308, 436584497, 436592686, 436600875, 436609064, 436617253, 436625442, 436633631, 436641820, 436650009,
  436658198, 436666387, 436674576, 436699143, 436715521, 452984859, 452988958, 452988994, 452989048, 452993048,
  452993153, 452997147, 452997183, 453001237, 453001342, 453005336, 453005426, 453009426, 453009531, 453013525,
  453013561, 453013615, 453017615, 453017720, 453021750, 453021804, 453025909, 453029903, 453029939, 453029993,
  453033993, 453034098, 453038092, 453038128, 453038182, 453042182, 453042287, 453046281, 453046317, 453046371,
  453050371, 453050476, 453054470, 453054506, 453054560, 453058665, 453062659, 453062695, 453062749, 453066854,
  453070848, 453070884, 453070938, 453075043, 453079073, 453079127, 453083232, 453087262, 453087316, 453091421,
  453095451, 453095505, 453099610, 453103640, 453103694, 453107799, 453115988, 453120072, 453124177, 453128207,
  453128261, 453132366, 453136396, 453136450, 453140555, 453144585, 453144639, 453148744, 453152774, 453152828,
  453156933, 453160963, 453161017, 453165122, 453169206, 453173311, 453177395, 453181500, 453185584, 453189689,
  453193773, 453197878, 453201962, 453206067, 453210151, 453214256, 453214349, 453218340, 453222445, 453226529,
  453230634, 453230727, 453234718, 453238823, 453242907, 453247012, 453251096, 453255201, 453259285, 453263390,
  453271579, 453275663, 453279768, 453279861, 453283852, 453287957, 453292041, 453296146, 453296239, 453300230,
  453304335, 453304428, 453308419, 453312524, 453312617, 453316608, 453320713, 453320806, 453328902, 453328995,
  453337091, 453345280, 453386318, 453394507, 453410885, 453419074, 453427263, 453435452, 453443641, 453460019,
  453468208, 453476397, 453509153, 453517342, 453533720, 453541909, 453558287, 453566476, 453574665, 453591043,
  469762066, 469762076, 469762092, 469762098, 469762118, 469762152, 469770255, 469770265, 469770281, 469770287,
  469770307, 469770341, 469770363, 469778444, 469778454, 469778470, 469778476, 469778496, 469778530, 469778552,
  469786643, 469786659, 469786665, 469786685, 469786719, 469786741, 469794848, 469794854, 469794874, 469794908,
  469794930, 469803043, 469803063, 469803097, 469803119, 469811200, 469811210, 469811232, 469811252, 469811286,
  469811308, 469819399, 469819415, 469819421, 469819475, 469819497, 469827588, 469827604, 469827610, 469827630,
  469827664, 469827686, 469835777, 469835793, 469835799, 469835819, 469835853, 469835875, 469843982, 469843988,
  469844008, 469844042, 469844064, 469852171, 469852177, 469852197, 469852231, 469852253, 469860360, 469860366,
  469860386, 469860420, 469860442, 469868549, 469868555, 469868575, 469868609, 469868631, 469876738, 469876744,
  469876764, 469876798, 469876820, 469884933, 469884953, 469884987, 469885009, 469885063, 469893122, 469893142,
  469893176, 469893198, 469901365, 469901387, 469909520, 469909554, 469909576, 469909630, 469917743, 469917765,
  469925932, 469925954, 469926008, 469934087, 469934121, 469934143, 469934197, 469942276, 469942310, 469942332,
  469942386, 469950465, 469950499, 469950521, 469950575, 469958688, 469958710, 469958764, 469966877, 469966899,
  469966953, 469975066, 469975088, 469975142, 469983277, 469983331, 469991444, 469991466, 469991520, 469999655,
  469999709, 470007822, 470007844, 470016011, 470016033, 470016087, 470024200, 470024222, 470024276, 470032389,
  470032411, 470032465, 470040578, 470040600, 470040654, 470048789, 470048843, 470056978, 470057032, 470065167,
  470065221, 470073356, 470073410, 470081545, 470081599, 470089734, 470089788, 470097923, 470097977, 470106112,
  470106166, 470114355, 470122544, 470130733, 470138922, 470147111, 470155300, 470163489, 470171678, 470179867,
  470188056, 470212623, 470220812, 470229001, 470237190, 470245379, 470253568, 486539293, 486539417, 486543397,
  486543431, 486543489, 486547482, 486547606, 486551586, 486551620, 486551678, 486555671, 486559809, 486559867,
  486563860, 486567964, 486567998, 486568056, 486572049, 486576245, 486580238, 486584342, 486584376, 486584434,
  486588427, 486588551, 486592531, 486592565, 486592623, 486600720, 486600754, 486600812, 486604805, 486604929,
  486608909, 486609001, 486612994, 486613118, 486617098, 486617132, 486617190, 486621307, 486625287, 486625321,
  486625379, 486629496, 486633510, 486633568, 486637685, 486641665, 486641699, 486641757, 486645874, 486649888,
  486649946, 486654063, 486658077, 486658135, 486662252, 486666266, 486666324, 486670441, 486674455, 486674513,
  486678630, 486682644, 486682702, 486686819, 486690833, 486690891, 486695008, 486699022, 486703197, 486707211,
  486707269, 486711386, 486715458, 486719575, 486723589, 486723647, 486727764, 486731778, 486735953, 486740025,
  486744142, 486748214, 486752331, 486756403, 486760520, 486764592, 486768709, 486772781, 486776898, 486780970,
  486785087, 486789159, 486793276, 486797348, 486801465, 486805537, 486809654, 486809761, 486813726, 486817843,
  486821915, 486826032, 486830104, 486834221, 486838293, 486842410, 486846482, 486850599, 486854671, 486858788,
  486862860, 486866977, 486871049, 486875166, 486875273, 486879238, 486883355, 486887427, 486891544, 486891651,
  486899733, 486907922, 486908029, 486916111, 486924300, 486924407, 486932489, 486932596, 486940678, 486940785,
  486948867, 486948974, 486957056, 486965352, 486973541, 487006297, 487022675, 487096376, 487170077, 503316510,
  503316548, 503316555, 503324699, 503324704, 503324737, 503324744, 503332888, 503332893, 503332933, 503332993,
  503341077, 503341082, 503341115, 503341122, 503349266, 503349271, 503349304, 503349311, 503349371, 503357455,
  503357460, 503357493, 503357500, 503357560, 503365644, 503365649, 503365682, 503365689, 503373833, 503373838,
  503373871, 503373878, 503373938, 503382022, 503382027, 503382060, 503382067, 503382127, 503390211, 503390216,
  503390249, 503390256, 503390316, 503398400, 503398405, 503398438, 503398505, 503406594, 503406627, 503406634,
  503406694, 503414816, 503414823, 503414883, 503423005, 503423012, 503423072, 503431194, 503431201, 503431261,
  503439383, 503439390, 503439450, 503447572, 503447579, 503447639, 503455761, 503455768, 503455828, 503463950,
  503463957, 503472139, 503472146, 503472206, 503480328, 503480335, 503480395, 503488517, 503488524, 503488584,
  503496706, 503496713, 503496773, 503504902, 503504962, 503513091, 503513151, 503521280, 503521340, 503521436,
  503529529, 503537718, 503545907, 503554096, 503570474, 503586852, 503595041, 503603230, 503611419, 503619608,
  503627797, 503635986, 503644175, 503652364, 503660553, 503668742, 503668838, 503676931, 503685120, 503693405,
  503701613, 503717972, 503726180, 503734369, 503750728, 503758917, 503767106, 503775295, 503791673, 503791692,
  503799862, 503799881, 503840807, 503840826, 503857204, 503873563, 503881771, 503898149, 520093727, 520093742,
  520097868, 520097930, 520101916, 520101931, 520106057, 520106119, 520110105, 520110120, 520114246, 520114308,
  520118294, 520118309, 520122435, 520122497, 520126498, 520130624, 520130686, 520134672, 520134687, 520138813,
  520138875, 520138911, 520142876, 520147002, 520147064, 520151050, 520151065, 520155191, 520155253, 520155289,
  520159239, 520163380, 520163442, 520163478, 520167428, 520167443, 520171569, 520171631, 520175617, 520175632,
  520179758, 520179820, 520179856, 520183821, 520188009, 520188045, 520196136, 520196198, 520196234, 520200199,
  520204325, 520204387, 520204423, 520208388, 520212514, 520212576, 520216577, 520220703, 520220765, 520220801,
  520228892, 520228954, 520228990, 520237081, 520237143, 520237179, 520245332, 520245368, 520253459, 520253521,
  520253557, 520261648, 520261710, 520261746, 520269837, 520269899, 520269935, 520278026, 520278088, 520278124,
  520286215, 520286277, 520286313, 520294404, 520294466, 520294502, 520302593, 520302655, 520302691, 520310844,
  520310880, 520319033, 520319069, 520327222, 520327258, 520335411, 520335447, 520343600, 520343636, 520351789,
  520359978, 520360014, 520368167, 520368203, 520376356, 520376392, 520384545, 520384581, 520392734, 520392770,
  520400959, 520409112, 520409148, 520417301, 520417337, 520425490, 520425526, 520433679, 520433715, 520441868,
  520441904, 520450057, 520450093, 520458246, 520458282, 520466435, 520466471, 520474624, 520474660, 520482849,
  520491038, 520507416, 520523794, 520531983, 520540172, 520540294, 520548361, 520556550, 520572928, 520573050,
  520605806, 520638562, 520671318, 520679507, 520687696, 520745019, 520769586, 520794153, 536870937, 536870944,
  536870957, 536870975, 536870992, 536871003, 536875024, 536875111, 536875119, 536879126, 536879133, 536879146,
  536879164, 536879181, 536879192, 536883209, 536883213, 536883255, 536883300, 536883308, 536887301, 536887315,
  536887322, 536887335, 536887370, 536887381, 536891398, 536891402, 536891444, 536891489, 536891497, 536895490,
  536895504, 536895511, 536895524, 536895542, 536895559, 536895570, 536899587, 536899591, 536899633, 536899678,
  536899686, 536903693, 536903700, 536903713, 536903731, 536903748, 536903759, 536903812, 536907776, 536907780,
  536907822, 536907867, 536911889, 536911902, 536911920, 536911937, 536911948, 536912001, 536915969, 536916011,
  536916056, 536916064, 536920071, 536920078, 536920091, 536920126, 536920137, 536920190, 536924200, 536924245,
  536924253, 536928267, 536928280, 536928298, 536928315, 536928326, 536928379, 536932434, 536932442, 536936449,
  536936456, 536936469, 536936487, 536936504, 536936515, 536940578, 536940623, 536940631, 536944645, 536944658,
  536944676, 536944693, 536944704, 536944757, 536948767, 536948812, 536948820, 536952847, 536952865, 536952882,
  536952893, 536952946, 536956956, 536957001, 536957009, 536961036, 536961054, 536961071, 536961082, 536961135,
  536965145, 536965190, 536965198, 536969225, 536969260, 536969271, 536969324, 536973334, 536973379, 536973387,
  536977414, 536977432, 536977460, 536977513, 536981523, 536981568, 536981576, 536985603, 536985638, 536985702,
  536989765, 536993792, 536993810, 536993827, 536993838, 536993891, 536997901, 536997946, 536997954, 537001999,
  537002016, 537002027, 537002080, 537002111, 537006090, 537006143, 537010188, 537010205, 537010216, 537014279,
  537014324, 537014332, 537018377, 537018394, 537018458, 537022468, 537022513, 537022521, 537026566, 537026594,
  537026647, 537026678, 537030657, 537030702, 537030710, 537030793, 537034755, 537034772, 537034783, 537034836,
  537038891, 537038899, 537042944, 537042972, 537043025, 537047080, 537047088, 537051150, 537051161, 537051214,
  537051245, 537055269, 537055277, 537055360, 537059339, 537059350, 537059403, 537059434, 537063466, 537067528,
  537067592, 537067623, 537071647, 537071655, 537071738, 537075717, 537075728, 537075781, 537079836, 537079844,
  537079927, 537083906, 537083917, 537083970, 537084001, 537088025, 537088033, 537088116, 537092106, 537092159,
  537092190, 537092236, 537096214, 537096222, 537096305, 537100348, 537100379, 537104403, 537104411, 537104494,
  537108568, 537112592, 537112600, 537112683, 537116673, 537116726, 537116757, 537116803, 537120781, 537124915,
  537124946, 537128970, 537128978, 537129061, 537133104, 537133135, 537137159, 537137167, 537137250, 537141293,
  537141324, 537145348, 537145356, 537145439, 537149482, 537149513, 537149559, 537153537, 537153545, 537153628,
  537157671, 537157702, 537161734, 537161817, 537165860, 537165891, 537169923, 537170006, 537174049, 537174080,
  537178112, 537178195, 537182238, 537182269, 537186384, 537190427, 537190458, 537194573, 537198616, 537198647,
  537198693, 537202762, 537206805, 537206836, 537206882, 537210951, 537214994, 537215025, 537215071, 537219140,
  537223214, 537223260, 537227329, 537231372, 537231403, 537235518, 537239561, 537239592, 537239638, 537243707,
  537247750, 537247781, 537247827, 537251896, 537255939, 537255970, 537260085, 537264128, 537264159, 537264205,
  537272348, 537280537, 537280583, 537284652, 537288726, 537288772, 537292841, 537305104, 537309219, 537313293,
  537317408, 537325597, 537329671, 537329717, 537333786, 537337860, 537337906, 537341975, 537346049, 537350164,
  537358353, 537366542, 537374731, 537391109, 537559085, 553648182, 553648233, 553648247, 553652242, 553652261,
  553652305, 553652371, 553656350, 553656371, 553656422, 553656436, 553660424, 553660494, 553664539, 553664560,
  553664625, 553668613, 553668620, 553668639, 553668683, 553668749, 553672749, 553672800, 553672814, 553676802,
  553676828, 553676872, 553676938, 553680917, 553680938, 553680989, 553681003, 553684998, 553685017, 553685061,
  553685127, 553689106, 553689127, 553689178, 553689192, 553693206, 553693250, 553693316, 553697295, 553697316,
  553697367, 553697381, 553701376, 553701395, 553701439, 553701505, 553705484, 553705505, 553705556, 553705570,
  553709584, 553709628, 553713673, 553713694, 553713745, 553713759, 553717817, 553717883, 553721862, 553721948,
  553722013, 553725962, 553726006, 553730051, 553730072, 553730123, 553730137, 553734151, 553734195, 553734261,
  553738240, 553738261, 553738312, 553738326, 553738391, 553742340, 553742384, 553742450, 553746501, 553746515,
  553750529, 553750573, 553750639, 553750690, 553754639, 553754690, 553754704, 553754769, 553758762, 553758828,
  553762828, 553762879, 553762893, 553766951, 553767017, 553771017, 553771068, 553771082, 553771147, 553775140,
  553775206, 553779206, 553779257, 553779271, 553779336, 553783329, 553783395, 553783446, 553787446, 553787460,
  553787525, 553791518, 553791584, 553791635, 553795584, 553795635, 553795649, 553799707, 553799773, 553803824,
  553803838, 553803903, 553807896, 553807962, 553808013, 553812013, 553812027, 553812092, 553816085, 553816151,
  553816202, 553820202, 553820216, 553820281, 553824274, 553824340, 553828391, 553828405, 553828470, 553832529,
  553832580, 553836580, 553836594, 553836659, 553840652, 553840718, 553840769, 553844769, 553844848, 553848841,
  553848907, 553848958, 553852958, 553853037, 553857030, 553857096, 553857147, 553865219, 553865285, 553865336,
  553869336, 553869350, 553869415, 553873408, 553873474, 553873525, 553877525, 553877604, 553881663, 553881714,
  553885714, 553885728, 553885793, 553889852, 553889903, 553893917, 553893982, 553898041, 553902106, 553902171,
  553906230, 553906281, 553910281, 553910295, 553910360, 553914419, 553914470, 553918470, 553918484, 553918549,
  553922608, 553922659, 553926659, 553926673, 553926738, 553930797, 553930848, 553934848, 553934862, 553934927,
  553938986, 553939037, 553943051, 553943116, 553947175, 553951240, 553951305, 553955364, 553955415, 553959429,
  553959494, 553963553, 553963604, 553967618, 553967683, 553971742, 553971793, 553975872, 553979931, 553979982,
  553984061, 553988120, 553988171, 553992250, 553996309, 553996360, 554000439, 554004498, 554004549, 554008628,
  554012687, 554012738, 554016817, 554020876, 554020927, 554025006, 554029065, 554029116, 554033195, 554037254,
  554041384, 554045443, 554045494, 554049573, 554053632, 554057762, 554061872, 554065951, 554070061, 554074140,
  554078250, 554082329, 554086439, 554090518, 554094628, 554098707, 554102817, 554106896, 554111006, 554115085,
  554119195, 554123274, 554127384, 554131463, 554135573, 554139652, 554143762, 554147841, 554151951, 554156121,
  554160140, 554164310, 554168329, 554176518, 554184707, 570425352, 570425378, 570425429, 570425443, 570433541,
  570433618, 570433632, 570441730, 570441756, 570441807, 570441821, 570449996, 570450010, 570458134, 570458185,
  570458199, 570466323, 570466374, 570466388, 570474512, 570474563, 570474577, 570474631, 570482701, 570482752,
  570482766, 570490890, 570490941, 570490955, 570491009, 570499079, 570499130, 570499144, 570499220, 570507268,
  570507319, 570507333, 570507387, 570515457, 570515508, 570515522, 570515576, 570523697, 570523711, 570523765,
  570531886, 570531900, 570540075, 570540089, 570540143, 570548264, 570548278, 570548332, 570556467, 570556521,
  570564642, 570564656, 570564710, 570564732, 570572831, 570572845, 570572899, 570572921, 570581020, 570581034,
  570581088, 570589223, 570589277, 570597398, 570597412, 570597466, 570605587, 570605601, 570605655, 570605677,
  570613776, 570613790, 570613844, 570621965, 570621979, 570622033, 570622055, 570630154, 570630168, 570630222,
  570638343, 570638357, 570638411, 570638433, 570646546, 570646600, 570646622, 570654721, 570654735, 570654789,
  570654811, 570662924, 570662978, 570663000, 570671113, 570671167, 570671189, 570679302, 570679356, 570679378,
  570687491, 570687545, 570687567, 570695680, 570695734, 570695756, 570703923, 570703945, 570712112, 570712134,
  570720301, 570728490, 570728512, 570736679, 570736701, 570744868, 570744890, 570753079, 570761246, 570761268,
  570769435, 570769457, 570777624, 570777646, 570785813, 570785835, 570794002, 570794024, 570802191, 570802213,
  570810380, 570810402, 570818569, 570818591, 570826758, 570826780, 570834947, 570834969, 570843136, 570843158,
  570851347, 570859536, 570884103, 570900481, 587202595, 587202668, 587202690, 587206666, 587206677, 587206717,
  587206742, 587210784, 587210804, 587210857, 587210879, 587214855, 587214866, 587214906, 587214931, 587215001,
  587218973, 587218993, 587219046, 587223044, 587223055, 587223095, 587223120, 587223190, 587227162, 587227182,
  587227235, 587227257, 587231233, 587231244, 587231284, 587231309, 587235351, 587235371, 587235424, 587235446,
  587239433, 587239498, 587243560, 587243613, 587243635, 587247622, 587247662, 587247687, 587247757, 587251729,
  587251749, 587251802, 587251824, 587255811, 587255851, 587255876, 587259938, 587259991, 587260013, 587264000,
  587264040, 587264065, 587264135, 587268107, 587268127, 587268180, 587268202, 587272229, 587272254, 587272324,
  587276296, 587276316, 587276369, 587276391, 587280418, 587280443, 587280513, 587284485, 587284505, 587284558,
  587284580, 587288607, 587288632, 587288702, 587292674, 587292694, 587292747, 587292769, 587296796, 587296821,
  587296891, 587300883, 587300936, 587300958, 587304985, 587305010, 587305080, 587309072, 587309125, 587309147,
  587313174, 587313199, 587313269, 587317314, 587317336, 587321363, 587321388, 587321458, 587325450, 587325503,
  587325525, 587329552, 587329577, 587329647, 587333639, 587333714, 587337741, 587337766, 587337836, 587341881,
  587341903, 587345930, 587346025, 587350017, 587350070, 587350092, 587350187, 587354144, 587354214, 587358259,
  587358281, 587362308, 587362333, 587362403, 587366448, 587366470, 587370497, 587370522, 587370592, 587374637,
  587374659, 587378711, 587378781, 587382826, 587382848, 587386900, 587386970, 587391015, 587391037, 587395089,
  587395159, 587399204, 587399226, 587403278, 587403348, 587407393, 587407415, 587411467, 587411537, 587415582,
  587415604, 587419726, 587423771, 587423793, 587427845, 587427915, 587431960, 587431982, 587436034, 587436104,
  587440149, 587440171, 587444293, 587448338, 587448360, 587448455, 587452482, 587452594, 587456527, 587456549,
  587460671, 587464716, 587464738, 587464833, 587468860, 587472905, 587472927, 587473022, 587477049, 587481211,
  587485238, 587489283, 587489305, 587493427, 587493539, 587497472, 587497494, 587501616, 587505683, 587509805,
  587513967, 587517994, 587522061, 587522156, 587526183, 587530345, 587534372, 587538439, 587538534, 587542561,
  587546723, 587550750, 587554912, 587558939, 587559051, 587563101, 587567128, 587571290, 587575317, 587579479,
  587583506, 587583618, 587587668, 587591695, 587595857, 587599884, 587604046, 587608073, 587608185, 587612235,
  587616262, 587620424, 587624451, 587628613, 587632640, 587636802, 587653180, 587661369, 587669558, 587677747,
  587685936, 587694125, 587698264, 587702314, 587710503, 587714642, 587722831, 587726881, 587735070, 587743259,
  587751448, 587755587, 587767826, 587771965, 587776015, 587788343, 587800582, 587804721, 587812910, 587870233,
  603979812, 603979818, 603979866, 603988001, 603988007, 603988055, 603996190, 603996196, 603996244, 604004379,
  604004385, 604004433, 604012568, 604012574, 604012622, 604020757, 604020811, 604028946, 604028952, 604029000,
  604037135, 604037141, 604037189, 604045324, 604045378, 604045450, 604053519, 604061702, 604061708, 604061756,
  604069891, 604069897, 604069945, 604078080, 604086275, 604086323, 604086395, 604094464, 604094512, 604094584,
  604102773, 604102787, 604110890, 604119079, 604119151, 604119165, 604127268, 604127340, 604135529, 604143646,
  604143718, 604151835, 604151907, 604151921, 604160024, 604160096, 604168213, 604168285, 604168299, 604176474,
  604184591, 604184663, 604184677, 604192780, 604192852, 604192866, 604201041, 604201055, 604209158, 604209230,
  604209244, 604217347, 604217419, 604217433, 604225536, 604225608, 604225622, 604233797, 604233811, 604241986,
  604242000, 604250175, 604250189, 604258364, 604258378, 604266553, 604266567, 604274742, 604274756, 604282931,
  604282945, 604291120, 604291134, 604299309, 604299323, 604307498, 604307512, 604315687, 604323876, 604323890,
  604332065, 604332079, 604340254, 604340268, 604348443, 604348457, 604356632, 604356646, 604364821, 604364835,
  604373024, 604381199, 604389388, 604389402, 604397591, 604405766, 604405780, 604413955, 604413969, 604422144,
  604422158, 604430347, 604438536, 604446725, 604553306, 620757029, 620761158, 620761179, 620765218, 620769347,
  620773407, 620777536, 620777557, 620781596, 620785725, 620789785, 620793914, 620793935, 620794009, 620797974,
  620802103, 620802124, 620802198, 620806163, 620810292, 620810313, 620814352, 620818481, 620818502, 620822541,
  620826670, 620826691, 620830730, 620834859, 620834880, 620834954, 620843048, 620843069, 620843143, 620847108,
  620851237, 620851258, 620855297, 620859447, 620859521, 620867636, 620867710, 620875804, 620875825, 620875899,
  620883993, 620884014, 620892182, 620892203, 620892277, 620900371, 620900392, 620900466, 620908581, 620908655,
  620916844, 620924959, 620925033, 620933148, 620933222, 620941316, 620941337, 620941411, 620949505, 620949526,
  620949600, 620957789, 620965904, 620965978, 620974167, 620982356, 620990471, 620990545, 620998660, 620998734,
  621006849, 621006923, 621011103, 621015112, 621023301, 621031490, 621039679, 621043859, 621047868, 621064246,
  621072435, 621080624, 621088813, 621097002, 621105191, 621113380, 621121569, 621125749, 621129758, 621137947,
  621146136, 621150316, 621154325, 621158505, 621162514, 621170703, 621174883, 621187081, 621191261, 621195270,
  621203459, 621207639, 621211648, 621215828, 621224017, 621240395, 621273151, 621289529, 621322285, 621346852,
  621355041, 621371419, 621420553, 637534225, 637534246, 637534303, 637542414, 637542435, 637542492, 637542523,
  637550603, 637550681, 637550712, 637558792, 637558813, 637558870, 637558901, 637566981, 637567059, 637575170,
  637575191, 637575248, 637575279, 637583380, 637583437, 637583468, 637591569, 637591626, 637591657, 637599758,
  637599815, 637607947, 637608004, 637608035, 637616224, 637624325, 637624382, 637624413, 637632571, 637632602,
  637640760, 637640791, 637648949, 637648980, 637657138, 637657169, 637657214, 637665327, 637665358, 637665403,
  637673516, 637681705, 637681736, 637689894, 637689925, 637698083, 637698114, 637698159, 637706272, 637706348,
  637714492, 637714537, 637722650, 637722681, 637722726, 637730839, 637730870, 637730915, 637739028, 637739059,
  637739104, 637747248, 637747293, 637755406, 637755437, 637755482, 637763595, 637763626, 637763671, 637771784,
  637771815, 637771860, 637780004, 637780049, 637788162, 637788193, 637788238, 637796382, 637796427, 637804571,
  637804616, 637812760, 637820949, 637820994, 637829138, 637829183, 637837327, 637837372, 637837421, 637845516,
  637853705, 637853750, 637853799, 637861894, 637861939, 637870083, 637870128, 637870177, 637878272, 637878317,
  637886506, 637886555, 637894695, 637902884, 637902933, 637911073, 637927451, 637927500, 637935640, 637943829,
  637952018, 637960207, 637960256, 637968396, 637968445, 637976585, 637984774, 637984823, 638001152, 638001201,
  638009390, 638025768, 638033957, 638050335, 638066713, 638115847, 654311463, 654311505, 654315529, 654315546,
  654315564, 654315616, 654319652, 654319694, 654319729, 654319763, 654323735, 654323805, 654327841, 654327883,
  654327918, 654327952, 654331907, 654331942, 654331994, 654336030, 654336072, 654336107, 654340096, 654340183,
  654344219, 654344261, 654344330, 654348302, 654348320, 654348372, 654352408, 654352450, 654352485, 654356491,
  654356509, 654356561, 654360597, 654360639, 654360674, 654364680, 654364698, 654364750, 654368786, 654368828,
  654368863, 654368897, 654372869, 654372887, 654372939, 654376975, 654377017, 654377052, 654381058, 654381076,
  654381128, 654381206, 654385206, 654385241, 654385275, 654389265, 654389317, 654393353, 654393430, 654397454,
  654397506, 654401542, 654401584, 654401619, 654401653, 654405643, 654405695, 654405773, 654409731, 654409773,
  654409808, 654409842, 654413832, 654413884, 654413962, 654417920, 654417962, 654417997, 654422073, 654426151,
  654426186, 654426220, 654430262, 654430340, 654434340, 654434375, 654434409, 654438451, 654438529, 654442529,
  654442564, 654442598, 654446718, 654450718, 654450787, 654454829, 654454907, 654458907, 654458942, 654458976,
  654463018, 654463096, 654467096, 654467131, 654467165, 654471207, 654471285, 654475285, 654475320, 654475354,
  654479396, 654479474, 654483543, 654487585, 654491663, 654491698, 654491732, 654495774, 654495852, 654499852,
  654499887, 654499921, 654504041, 654508041, 654508076, 654508110, 654512230, 654516230, 654516299, 654520419,
  654524419, 654524454, 654524488, 654528530, 654528608, 654532643, 654532677, 654536719, 654536797, 654540832,
  654540866, 654544986, 654549021, 654549055, 654553097, 654553175, 654557210, 654557244, 654561286, 654561364,
  654565399, 654565433, 654569553, 654573588, 654573622, 654577742, 654581777, 654581811, 654585931, 654589966,
  654594120, 654602309, 654606344, 654606378, 654610498, 654614533, 654614567, 654618687, 654622722, 654622756,
  654626876, 654626981, 654630945, 654635065, 654639134, 654639243, 654647323, 654651443, 654655512, 654663701,
  654667821, 654667926, 654671890, 654676010, 654680079, 654684199, 654688268, 654692388, 654696457, 654700577,
  654700682, 654704755, 654708766, 654712835, 654716955, 654721024, 654733333, 654737511, 654741522, 654741627,
  654757900, 654758005, 654770267, 654790656, 654790761, 654798950, 654803023, 654819401, 654831706, 654835779,
  654856273, 654905407, 654925858, 654929974, 654938163, 654962730, 654970919, 655003675, 655020053, 671088680,
  671088740, 671096869, 671096929, 671105058, 671105118, 671113247, 671113307, 671121436, 671121496, 671129625,
  671129685, 671137814, 671137874, 671146063, 671154192, 671154252, 671162441, 671170570, 671178759, 671178819,
  671186948, 671187008, 671195137, 671195197, 671203386, 671211655, 671219764, 671227953, 671244331, 671252520,
  671252600, 671260709, 671260789, 671268898, 671277087, 671277167, 671285276, 671285356, 671293465, 671309843,
  671309923, 671318032, 671318112, 671326221, 671326301, 671334410, 671334490, 671342599, 671350788, 671350868,
  671358977, 671359057, 671367246, 671375435, 671383624, 671391813, 671400002, 671408191, 671424569, 671432758,
  671440947, 671449136, 671465514, 671473703, 671481892, 671490081, 671498270, 671506459, 671514648, 671522837,
  671531026, 671539215, 671547404, 671555593, 671571971, 671580160, 687865897, 687865947, 687870053, 687874086,
  687874136, 687878242, 687882275, 687882325, 687886431, 687890464, 687890514, 687894620, 687898653, 687898703,
  687902809, 687906892, 687915031, 687919187, 687919269, 687923220, 687923270, 687927376, 687931409, 687931459,
  687935565, 687939598, 687943754, 687947787, 687947837, 687951943, 687955976, 687956026, 687960132, 687964215,
  687968321, 687972354, 687972404, 687976510, 687976592, 687980593, 687984699, 687984781, 687988782, 687992888,
  687992970, 688001077, 688001159, 688009266, 688013349, 688017455, 688021538, 688025726, 688029727, 688033833,
  688033915, 688042022, 688042104, 688050211, 688050293, 688054294, 688058482, 688062483, 688066589, 688066671,
  688074778, 688074860, 688082967, 688083049, 688087050, 688091156, 688091238, 688099345, 688099427, 688103428,
  688107534, 688107616, 688111617, 688115723, 688115805, 688123912, 688123994, 688132183, 688140372, 688148561,
  688156750, 688173128, 688181317, 688189506, 688197695, 688205884, 688214073, 688222262, 688230451, 688238640,
  688246829, 688255018, 688263207, 688271396, 688287774, 688295963, 688304152, 688312341, 688328719, 688336908,
  688345097, 688353286, 688369664, 688443491, 688607271, 704643092, 704643099, 704643138, 704643147, 704643177,
  704651281, 704651288, 704651303, 704651310, 704651327, 704659470, 704659477, 704659492, 704659516, 704659525,
  704659555, 704659593, 704667659, 704667666, 704667681, 704667688, 704667714, 704667744, 704675848, 704675855,
  704675870, 704675877, 704675894, 704675933, 704684044, 704684059, 704684066, 704684083, 704684092, 704684122,
  704684173, 704692226, 704692255, 704692272, 704692311, 704692349, 704700422, 704700437, 704700461, 704700470,
  704700500, 704708611, 704708633, 704708650, 704708659, 704708689, 704708727, 704716800, 704716815, 704716822,
  704716848, 704716878, 704716916, 704716929, 704725004, 704725011, 704725028, 704725037, 704725067, 704725105,
  704725118, 704733217, 704733226, 704733256, 704741382, 704741389, 704741406, 704741415, 704741445, 704741483,
  704741496, 704749571, 704749578, 704749595, 704749604, 704749634, 704749672, 704749685, 704757760, 704757784,
  704757793, 704757861, 704765956, 704765973, 704765982, 704766012, 704766050, 704766063, 704774145, 704774162,
  704774171, 704774201, 704774239, 704774252, 704782360, 704782390, 704782428, 704782441, 704790540, 704790549,
  704790579, 704790617, 704790630, 704790663, 704798738, 704798768, 704798819, 704806927, 704806957, 704806995,
  704807008, 704815107, 704815116, 704815184, 704815197, 704823296, 704823335, 704823373, 704823386, 704831494,
  704831524, 704831562, 704831575, 704831608, 704839683, 704839751, 704839764, 704839797, 704847872, 704847902,
  704847940, 704847953, 704847986, 704856091, 704856129, 704856142, 704864280, 704864318, 704864331, 704872469,
  704872520, 704872553, 704880658, 704880696, 704880709, 704880742, 704888885, 704888898, 704888931, 704897036,
  704897074, 704897087, 704897120, 704905263, 704905309, 704913452, 704913465, 704913498, 704921603, 704921641,
  704921654, 704921687, 704929830, 704929843, 704929876, 704938019, 704938032, 704938065, 704946208, 704946254,
  704954410, 704954443, 704962586, 704962599, 704962632, 704970775, 704970821, 704978964, 704978977, 704979010,
  704987153, 704987166, 704995388, 705003531, 705003544, 705003577, 705011720, 705011766, 705019909, 705019922,
  705019955, 705028111, 705028144, 705036333, 705044489, 705044522, 705052678, 705052711, 705060867, 705069056,
  705069089, 705077278, 705077359, 705085467, 705093656, 705110034, 705118223, 705126412, 721420331, 721424484,
  721424490, 721432673, 721432679, 721436709, 721440868, 721444898, 721449051, 721449057, 721453087, 721457240,
  721457246, 721461276, 721465429, 721465435, 721473618, 721473624, 721481807, 721481813, 721489996, 721494032,
  721498185, 721498191, 721502221, 721506374, 721506380, 721506466, 721510410, 721514563, 721514569, 721518599,
  721522752, 721522758, 721522844, 721526788, 721530947, 721534977, 721539130, 721539136, 721547319, 721547325,
  721555514, 721563697, 721563703, 721571886, 721571892, 721571978, 721580167, 721588264, 721588270, 721596453,
  721596459, 721604642, 721604734, 721612837, 721612923, 721621020, 721621026, 721629215, 721629301, 721637398,
  721637404, 721637490, 721645587, 721645679, 721653776, 721653782, 721661971, 721662057, 721670160, 721670246,
  721678349, 721678435, 721686532, 721686624, 721694721, 721694727, 721694813, 721702916, 721703002, 721711105,
  721711191, 721719380, 721727569, 721735758, 721743947, 721760325, 721768514, 721776703, 721784892, 721793081,
  721801270, 721817648, 721825837, 721834026, 721850404, 721866782, 721874971, 721891349, 721899538, 721907727,
  721915916, 721932294, 721948672, 738197530, 738197548, 738197576, 738197614, 738205737, 738205765, 738205803,
  738213926, 738213954, 738213992, 738222115, 738222181, 738222211, 738230286, 738230304, 738230332, 738230370,
  738238493, 738238521, 738238559, 738238589, 738246664, 738246682, 738246710, 738246748, 738254871, 738254899,
  738254937, 738254967, 738263042, 738263060, 738263088, 738263126, 738263156, 738271249, 738271277, 738279438,
  738279466, 738279504, 738287627, 738287655, 738287693, 738295816, 738295844, 738295882, 738304033, 738304071,
  738304101, 738304159, 738312194, 738312222, 738312260, 738312290, 738320411, 738320449, 738320479, 738328638,
  738328668, 738336789, 738336827, 738336857, 738344978, 738345016, 738345046, 738353205, 738353235, 738361356,
  738361394, 738361424, 738369583, 738377734, 738377772, 738377802, 738385923, 738385961, 738385991, 738394112,
  738394180, 738402339, 738402369, 738410528, 738410558, 738418717, 738418747, 738426936, 738426994, 738435095,
  738435125, 738435183, 738443284, 738443314, 738443372, 738451503, 738451561, 738459662, 738459692, 738467851,
  738476040, 738476070, 738476128, 738484229, 738484259, 738484317, 738492418, 738492448, 738492506, 738500637,
  738500695, 738508826, 738508884, 738517015, 738517073, 738525204, 738525262, 738533393, 738533451, 738541582,
  738541640, 738549771, 738549829, 738557960, 738566149, 738566207, 738574338, 738574396, 738582585, 738590774,
  738598963, 738607152, 738615341, 738623530, 738631719, 738639908, 738656286, 738664475, 738672664, 738705420,
  738713609, 754974765, 754978821, 754978867, 754978927, 754982954, 754987010, 754987116, 754991143, 754991200,
  754995245, 754995305, 754999332, 755003434, 755003494, 755007521, 755007578, 755011683, 755015710, 755015767,
  755019812, 755019872, 755023956, 755028061, 755032088, 755032145, 755036250, 755040277, 755040334, 755044439,
  755048466, 755052568, 755052628, 755056655, 755060817, 755064844, 755064901, 755068946, 755069006, 755073033,
  755073090, 755077135, 755077195, 755077285, 755081279, 755085384, 755089411, 755089468, 755093513, 755093573,
  755101702, 755101762, 755105846, 755109891, 755109951, 755114035, 755118080, 755118140, 755122224, 755126329,
  755130413, 755134518, 755138602, 755142707, 755142797, 755146791, 755150896, 755154980, 755159085, 755159175,
  755163169, 755167274, 755171358, 755175463, 755175553, 755179547, 755183652, 755187736, 755187854, 755191841,
  755191931, 755195925, 755196043, 755200030, 755200120, 755204114, 755208219, 755208309, 755212303, 755212421,
  755216408, 755216498, 755224687, 755228681, 755232786, 755232876, 755236870, 755240975, 755241065, 755245059,
  755245177, 755249164, 755249254, 755253248, 755257443, 755261555, 755265542, 755265632, 755269744, 755273731,
  755273821, 755281920, 755282010, 755286122, 755290199, 755298388, 755302500, 755306577, 755310689, 755314766,
  755318878, 755322955, 755327067, 755331144, 755335256, 755339333, 755347522, 755351634, 755355711, 755359823,
  755372089, 755376201, 755380278, 755388467, 755396656, 755400768, 755404845, 755408957, 755413034, 755421223,
  755425335, 755429412, 755437601, 755441713, 755445790, 755453979, 755458091, 755466280, 755470357, 755474469,
  755478546, 755490847, 755494924, 755499036, 755503113, 755507225, 755511302, 755515414, 755519491, 755527680,
  755539981, 755556359, 755564548, 755572737, 771751974, 771752051, 771760163, 771760240, 771768360, 771768429,
  771776541, 771776549, 771776618, 771784730, 771784738, 771792919, 771792927, 771792996, 771801108, 771801116,
  771801185, 771809305, 771817486, 771817563, 771825675, 771825752, 771833864, 771833872, 771833941, 771842053,
  771842061, 771842130, 771850242, 771850250, 771850319, 771858439, 771858508, 771866628, 771866697, 771874817,
  771874886, 771874960, 771883075, 771891264, 771899453, 771907642, 771924020, 771932209, 771940398, 771940472,
  771948587, 771956776, 771964965, 771965039, 771973228, 771973246, 771981343, 771989532, 771997795, 771997813,
  772005910, 772005984, 772022288, 772022362, 772022380, 772030477, 772030551, 772038666, 772038740, 772038758,
  772046855, 772055044, 772055118, 772063233, 772071496, 772071514, 772079703, 772087874, 772096063, 772096081,
  772104252, 772112459, 772120630, 772120648, 772128819, 772137008, 772137026, 772145197, 772145215, 772153386,
  772153404, 772161575, 772169764, 772169782, 772186142, 772186160, 772194349, 772202520, 772210709, 772218898,
  772218916, 772227087, 772227105, 772235294, 772243465, 772259861, 788529199, 788533364, 788537388, 788537465,
  788545577, 788549742, 788553843, 788557931, 788561955, 788562032, 788566120, 788570144, 788570221, 788574309,
  788578410, 788586522, 788586599, 788590687, 788594788, 788598876, 788602900, 788602977, 788607065, 788607159,
  788615254, 788619278, 788619355, 788623443, 788627467, 788627544, 788631632, 788635656, 788635733, 788639821,
  788643845, 788643922, 788648010, 788652034, 788656199, 788660300, 788664388, 788668489, 788672577, 788672671,
  788676678, 788680766, 788688955, 788689049, 788693056, 788697144, 788701245, 788705427, 788709434, 788713616,
  788717623, 788721711, 788721805, 788725812, 788729900, 788729994, 788734001, 788738089, 788742190, 788750379,
  788754467, 788754561, 788758568, 788762656, 788762750, 788766757, 788770939, 788774946, 788779034, 788783135,
  788787317, 788791324, 788795412, 788795506, 788803601, 788803695, 788807702, 788811790, 788815891, 788819979,
  788824080, 788828168, 788828262, 788832269, 788836357, 788836451, 788840458, 788844640, 788848647, 788852829,
  788856836, 788861018, 788865025, 788869207, 788885585, 788901963, 788910152, 788918341, 788934719, 788942908,
  788951097, 788975664, 788983853, 788992042, 789000231, 789008420, 789016609, 789024798, 789041176, 789049365,
  789057554, 789065743, 789073932, 789082121, 805306416, 805306424, 805306488, 805310472, 805310479, 805310500,
  805310530, 805310557, 805314605, 805314613, 805314677, 805318661, 805318689, 805318719, 805322794, 805322802,
  805326850, 805326857, 805326878, 805326908, 805326935, 805326977, 805330983, 805330991, 805331055, 805335046,
  805335067, 805335124, 805335166, 805339172, 805339180, 805339244, 805343235, 805343256, 805343286, 805343313,
  805343355, 805347361, 805347369, 805347433, 805351424, 805351445, 805351475, 805351502, 805351544, 805351557,
  805355550, 805355622, 805359634, 805359664, 805359691, 805359733, 805359746, 805363739, 805363747, 805363811,
  805367880, 805367935, 805371928, 805371936, 805372000, 805376042, 805376069, 805376111, 805380117, 805380125,
  805380189, 805384201, 805384231, 805384300, 805388306, 805388314, 805388378, 805392420, 805392489, 805392502,
  805396495, 805396503, 805396567, 805400579, 805400609, 805400636, 805404692, 805408768, 805408867, 805408880,
  805412873, 805412881, 805412945, 805416987, 805417014, 805417069, 805421062, 805421134, 805425176, 805425245,
  805425258, 805429323, 805433365, 805433392, 805433434, 805433447, 805437440, 805437448, 805437512, 805441581,
  805441623, 805441636, 805445637, 805445701, 805449743, 805449770, 805449812, 805449825, 805453826, 805457932,
  805457959, 805458014, 805462079, 805466148, 805466203, 805470268, 805474310, 805474337, 805474392, 805478457,
  805482499, 805482526, 805482568, 805482581, 805486646, 805490688, 805490715, 805490757, 805490770, 805490813,
  805498904, 805498959, 805503024, 805507093, 805507135, 805511213, 805511309, 805515324, 805515380, 805519402,
  805519498, 805523471, 805523513, 805531660, 805531702, 805531715, 805531758, 805535780, 805539849, 805539891,
  805539904, 805539947, 805543969, 805548038, 805548080, 805548093, 805548136, 805552158, 805556227, 805556269,
  805556282, 805556325, 805560347, 805564471, 805568536, 805572660, 805572703, 805576725, 805580836, 805580849,
  805580892, 805584914, 805589025, 805589038, 805589081, 805593103, 805597227, 805597270, 805601292, 805605403,
  805605416, 805605459, 805609481, 805613592, 805613605, 805613648, 805617670, 805621781, 805621794, 805621837,
  805625859, 805634048, 805634144, 805638159, 805638172, 805638215, 805642333, 805646348, 805646361, 805646404,
  805654593, 805658711, 805662782, 805666900, 805670971, 805675089, 805679104, 805679117, 805679160, 805683278,
  805687306, 805687349, 805691467, 805695495, 805703684, 805703727, 805707845, 805711873, 805711916, 805728294,
  805732412, 805736483, 805744672, 805752861, 805761050, 805765168, 805769239, 805777428, 805777498, 805781546,
  805789735, 805793876, 805797924, 805818373, 805818443, 805838869, 805892144, 822083720, 822087710, 822087766,
  822087801, 822091822, 822091850, 822091909, 822095899, 822095955, 822095990, 822100011, 822100039, 822104088,
  822104144, 822104179, 822108200, 822112277, 822112333, 822112368, 822116389, 822116417, 822120466, 822120522,
  822120557, 822124578, 822124606, 822124665, 822128655, 822128711, 822128746, 822132767, 822132795, 822132854,
  822136844, 822136900, 822140984, 822141043, 822145033, 822145089, 822145124, 822145222, 822149145, 822149173,
  822149232, 822153222, 822153278, 822153313, 822157334, 822157362, 822157421, 822161411, 822161467, 822161502,
  822165523, 822165551, 822165610, 822169600, 822169656, 822169691, 822173712, 822173740, 822173799, 822173845,
  822177845, 822177880, 822181901, 822181929, 822181988, 822186034, 822186069, 822190090, 822190118, 822190177,
  822190223, 822194223, 822194258, 822198279, 822198307, 822198366, 822202412, 822202447, 822206468, 822206496,
  822206555, 822206601, 822210601, 822210636, 822210734, 822214657, 822214685, 822214744, 822218790, 822218825,
  822222933, 822222979, 822226979, 822227014, 822231063, 822231122, 822231168, 822235168, 822235203, 822239252,
  822239311, 822239357, 822243357, 822243392, 822247441, 822247500, 822251546, 822251581, 822251679, 822255630,
  822255689, 822255735, 822259735, 822259770, 822263819, 822263878, 822267924, 822267959, 822272067, 822272113,
  822276113, 822276148, 822280197, 822280256, 822280302, 822284302, 822284337, 822288386, 822288491, 822292491,
  822292526, 822296634, 822296680, 822300680, 822300715, 822300813, 822304823, 822304869, 822308869, 822308904,
  822313012, 822313058, 822317058, 822317093, 822317191, 822321201, 822321247, 822329390, 822329436, 822337579,
  822337625, 822341758, 822345768, 822345814, 822349849, 822349947, 822353957, 822354003, 822358136, 822362146,
  822362192, 822366227, 822370335, 822370381, 822374416, 822378524, 822378570, 822382605, 822382703, 822386713,
  822386759, 822394902, 822394948, 822399081, 822403091, 822403137, 822407172, 822407270, 822411280, 822411326,
  822415361, 822415459, 822419469, 822419515, 822423648, 822427658, 822427704, 822435847, 822435893, 822440026,
  822444036, 822444082, 822448215, 822452225, 822452271, 822464593, 822468649, 822480971, 822485027, 822489160,
  822493216, 822497349, 822501405, 822505538, 822517783, 822521916, 822530105, 822534161, 822538294, 822546483,
  822550539, 822558728, 822562861, 822566917, 822571050, 822579239, 822595617, 822603806, 822636562, 822661129,
  822677507, 838860850, 838869039, 838877228, 838885417, 838893606, 838893681, 838901795, 838909984, 838918173,
  838918248, 838926362, 838926437, 838934551, 838934626, 838942740, 838942815, 838950929, 838951004, 838959118,
  838967307, 838967382, 838975496, 838975571, 838983685, 838983760, 838991949, 839000138, 839008327, 839024705,
  839041083, 839049272, 839057461, 839065650, 839082028, 839106595, 839114784, 839122973, 839131162, 839131262,
  839147540, 839163918, 839180296, 839180396, 839188485, 839196674, 839196774, 839213152, 839262286, 839295042,
  839303231, 839311420, 839327798, 839344176, 839352365, 839385121, 855638028, 855638067, 855638081, 855642219,
  855642238, 855646217, 855646256, 855646270, 855650359, 855650408, 855650427, 855654445, 855654459, 855658548,
  855658597, 855658616, 855658637, 855662595, 855662634, 855662648, 855666737, 855666786, 855666826, 855670784,
  855670823, 855674926, 855674975, 855674994, 855679012, 855679026, 855683115, 855683164, 855683183, 855687201,
  855687215, 855691304, 855691353, 855691372, 855691393, 855695390, 855699493, 855699542, 855699561, 855699582,
  855703579, 855703593, 855707731, 855707750, 855707771, 855711768, 855711782, 855715871, 855715920, 855715939,
  855715960, 855724060, 855724109, 855724128, 855724149, 855728146, 855732249, 855732298, 855732317, 855732338,
  855736335, 855736349, 855740438, 855740487, 855740506, 855740527, 855744524, 855744538, 855748627, 855748676,
  855748695, 855748716, 855752713, 855752727, 855756865, 855756884, 855756905, 855760916, 855765005, 855765054,
  855765073, 855765094, 855769091, 855773194, 855773243, 855773262, 855777280, 855781383, 855781432, 855781451,
  855781472, 855789572, 855789621, 855789640, 855789661, 855789742, 855797761, 855797810, 855797829, 855797850,
  855806039, 855814188, 855814207, 855814228, 855822377, 855822396, 855822417, 855830566, 855830606, 855838755,
  855838774, 855838795, 855846944, 855846963, 855846984, 855855133, 855855152, 855855173, 855855254, 855863322,
  855863341, 855863362, 855863443, 855871511, 855871530, 855871551, 855879700, 855879719, 855879740, 855887889,
  855887908, 855887929, 855896078, 855896097, 855896199, 855904267, 855904286, 855904307, 855912475, 855912496,
  855920645, 855920664, 855920685, 855928834, 855928853, 855928874, 855928955, 855937042, 855937063, 855945231,
  855945252, 855945333, 855953441, 855953522, 855961609, 855961630, 855969819, 855969900, 855977987, 855978008,
  855986176, 855986197, 855994386, 856002575, 856010764, 856010845, 856018953, 856019034, 856027142, 856035331,
  856043520, 856051790, 856059979, 856060012, 856068168, 856076357, 856076390, 856084546, 856092735, 856109113,
  856117302, 856125491, 856133680, 856133713, 856141869, 856150058, 856150091, 856158247, 856174658, 856182847,
  856191003, 856199192, 856207414, 856223759, 856240170, 856248326, 856256515, 856272926, 872415284, 872415340,
  872423435, 872423473, 872423529, 872431624, 872431662, 872431718, 872439813, 872439907, 872448040, 872448096,
  872456285, 872464418, 872464474, 872464496, 872480796, 872480852, 872480874, 872488985, 872489041, 872497174,
  872497230, 872497252, 872505419, 872505441, 872513608, 872513630, 872521797, 872529930, 872529986, 872530008,
  872538119, 872538175, 872546308, 872546364, 872554553, 872554575, 872562742, 872562764, 872570931, 872570953,
  872579120, 872579142, 872587309, 872587331, 872595498, 872611876, 872611898, 872628276, 872636443, 872636465,
  872644632, 872652821, 872652843, 872661010, 872661032, 872669199, 872669291, 872677388, 872685577, 872693766,
  872693788, 872710144, 872710166, 872734733, 872734803, 872742922, 872742992, 872751181, 872759300, 872759370,
  872767489, 872775782, 872783971, 872792126, 872800315, 872800349, 872808504, 872816693, 872824916, 872833071,
  872833105, 872849449, 872857638, 872874016, 872906772, 872923150, 889192501, 889204864, 889208879, 889213053,
  889217068, 889221242, 889221271, 889229431, 889233446, 889237620, 889241635, 889245838, 889249824, 889253998,
  889262187, 889262216, 889270376, 889270405, 889274391, 889278565, 889278594, 889282580, 889286754, 889290769,
  889294943, 889298958, 889303132, 889303161, 889307147, 889311321, 889311350, 889315336, 889319510, 889319539,
  889323525, 889327699, 889327728, 889335888, 889335917, 889344077, 889344106, 889352266, 889352295, 889360455,
  889360484, 889368644, 889368673, 889368750, 889376833, 889376862, 889385051, 889393211, 889393240, 889401400,
  889409589, 889409618, 889417778, 889417807, 889425967, 889425996, 889434156, 889434185, 889442345, 889442374,
  889442451, 889450534, 889450563, 889458723, 889458752, 889466912, 889466941, 889467018, 889475101, 889483319,
  889491508, 889491585, 889499668, 889499697, 889507857, 889507886, 889507963, 889516046, 889516075, 889516152,
  889524235, 889524264, 889532424, 889540613, 889540642, 889548802, 889548831, 889557020, 889565209, 889565286,
  889573475, 889581587, 889589776, 889589853, 889597965, 889598042, 889606154, 889606231, 889614343, 889622532,
  889630721, 889638987, 889647176, 889663554, 889671743, 889696310, 889720877, 889729066, 889770011, 889786389,
  889827334, 905969718, 905969727, 905977907, 905977916, 905986096, 905986105, 905986177, 905994294, 905994366,
  906002474, 906002483, 906010663, 906010672, 906018852, 906018861, 906018933, 906027041, 906027050, 906027122,
  906035230, 906035239, 906035311, 906051617, 906051689, 906059797, 906059806, 906059878, 906067986, 906076175,
  906076184, 906076256, 906084364, 906084373, 906084445, 906092562, 906092634, 906100742, 906100823, 906108931,
  906108940, 906109012, 906125318, 906125390, 906133507, 906133579, 906141696, 906141768, 906158146, 906166335,
  906174524, 906190902, 906207280, 906231847, 906248225, 906256414, 906264711, 906272792, 906280981, 906289170,
  906305548, 906321926, 906330115, 906469457, 906477625, 906494003, 906494024, 906502192, 922746909, 922746935,
  922746970, 922751007, 922751069, 922751112, 922755098, 922755159, 922759196, 922759258, 922763287, 922763313,
  922763348, 922767447, 922767490, 922771476, 922771502, 922771537, 922775574, 922775636, 922779691, 922779726,
  922783763, 922783825, 922783868, 922787854, 922787880, 922787915, 922792014, 922792057, 922796043, 922796069,
  922796104, 922800141, 922800246, 922804232, 922804258, 922804293, 922808330, 922808392, 922808435, 922816519,
  922816624, 922820610, 922820671, 922824770, 922824813, 922828825, 922828860, 922832897, 922832959, 922833002,
  922837014, 922837049, 922841191, 922845203, 922849337, 922849380, 922853392, 922857526, 922857569, 922861581,
  922861616, 922861701, 922865715, 922865758, 922869770, 922873904, 922873947, 922877994, 922882093, 922882136,
  922886148, 922886268, 922890282, 922890325, 922894337, 922894372, 922898514, 922902561, 922902646, 922906660,
  922914849, 922914892, 922918939, 922923038, 922923081, 922927213, 922931227, 922931270, 922935317, 922939459,
  922943506, 922943591, 922947648, 922951695, 922955837, 922959884, 922959969, 922963983, 922968073, 922972172,
  922972215, 922976262, 922976347, 922980361, 922980404, 922984451, 922984536, 922988593, 922992640, 922992725,
  922996739, 923000914, 923004928, 923004971, 923009103, 923013160, 923017292, 923021349, 923025481, 923029538,
  923033670, 923041859, 923045916, 923050048, 923054105, 923058237, 923062294, 923066426, 923070483, 923074615,
  923078672, 923086861, 923090993, 923095050, 923099182, 923103239, 923107371, 923119617, 923123749, 923131938,
  923136105, 923140127, 923144294, 923148316, 923156505, 923168861, 923172883, 923177050, 923181072, 923189261,
  923197450, 923205639, 923209806, 923222017, 923226184, 923234373, 923250751, 923258940, 923267129, 923275318,
  923283507, 923340830, 923345021, 923414531, 923541557, 939524132, 939524152, 939524184, 939532373, 939532385,
  939540510, 939540530, 939540562, 939540574, 939548699, 939548719, 939548751, 939556888, 939556908, 939556940,
  939556952, 939565097, 939565129, 939565141, 939573286, 939573318, 939573330, 939581455, 939581475, 939581507,
  939581519, 939589696, 939589708, 939597833, 939597853, 939597885, 939597897, 939597937, 939606086, 939606126,
  939614263, 939614315, 939622400, 939622420, 939622464, 939622504, 939630609, 939630653, 939638798, 939638830,
  939638842, 939646987, 939655176, 939655208, 939655220, 939655260, 939663365, 939663409, 939663449, 939671554,
  939671586, 939671598, 939671638, 939679775, 939679787, 939679827, 939687964, 939687976, 939688016, 939696165,
  939704342, 939704354, 939704394, 939712531, 939712583, 939712651, 939720720, 939720732, 939720772, 939728909,
  939728921, 939728961, 939737098, 939737110, 939737150, 939745339, 939753476, 939753488, 939753528, 939761665,
  939761677, 939761717, 939769866, 939769906, 939778055, 939778095, 939786244, 939786284, 939786352, 939794433,
  939794541, 939810851, 939819040, 939819108, 939843607, 939859985, 939860053, 939868174, 939868242, 939884552,
  939884620, 939892741, 939892809, 939900930, 939900998, 939917376, 939941987, 939974743, 940015688, 956301369,
  956301416, 956305473, 956309558, 956309605, 956313621, 956313662, 956313683, 956317747, 956317794, 956321810,
  956321851, 956321927, 956329999, 956330061, 956334172, 956338229, 956338250, 956342314, 956346418, 956346494,
  956350550, 956354566, 956354607, 956354628, 956354683, 956358692, 956358739, 956362755, 956362796, 956362817,
  956362872, 956366881, 956366928, 956370944, 956371006, 956371061, 956375117, 956379174, 956379195, 956379250,
  956383259, 956383306, 956387363, 956387384, 956387439, 956391448, 956391495, 956395573, 956395628, 956399769,
  956403741, 956403762, 956403817, 956407826, 956407873, 956416015, 956416062, 956420119, 956420140, 956420195,
  956424251, 956428308, 956428329, 956428384, 956432440, 956432525, 956436573, 956440582, 956440629, 956444686,
  956444707, 956444762, 956448818, 956452951, 956457092, 956461064, 956461085, 956461140, 956465281, 956469253,
  956469274, 956473385, 956477442, 956477518, 956481574, 956485652, 956489763, 956493841, 956493896, 956497952,
  956498037, 956502085, 956506141, 956506226, 956510219, 956510274, 956518408, 956518463, 956526652, 956530793,
  956534786, 956534841, 956534955, 956547086, 956547171, 956551219, 956555275, 956555360, 956563464, 956563549,
  956567597, 956571653, 956571738, 956575786, 956579842, 956579927, 956583975, 956588116, 956592164, 956600353,
  956604494, 956616731, 956620872, 956624920, 956629061, 956641298, 956641412, 956649487, 956649601, 956653628,
  956657790, 956661817, 956665865, 956670006, 956674054, 956678195, 956682243, 956686384, 956690432, 956690546,
  956698735, 956702762, 956706924, 956710951, 956715113, 956719140, 956727329, 956731491, 956735518, 956743707,
  956756058, 956760085, 956772436, 956776463, 956792841, 956797003, 956821570, 956854326, 956870704, 956928027,
  956952594, 973078586, 973078605, 973086775, 973086794, 973094964, 973094983, 973103153, 973103172, 973111342,
  973127720, 973127739, 973127807, 973135909, 973135928, 973144098, 973144117, 973144185, 973152287, 973160476,
  973160495, 973160563, 973168684, 973168752, 973176854, 973176873, 973176941, 973185043, 973185062, 973185130,
  973193251, 973193319, 973201421, 973201440, 973201508, 973209610, 973209697, 973217799, 973217818, 973225988,
  973226007, 973226075, 973234177, 973234196, 973234264, 973242385, 973242453, 973250574, 973250642, 973258763,
  973258831, 973267020, 973275141, 973283330, 973283398, 973291587, 973299776, 973307965, 973316154, 973324343,
  973332532, 973340721, 973348910, 973357099, 973365288, 973381666, 973398044, 973406233, 973414422, 973422611,
  973447178, 973455367, 973471745, 973545562, 973594696, 989855803, 989859986, 989863992, 989872181, 989876364,
  989880370, 989888559, 989896748, 989904937, 989913126, 989917309, 989921315, 989925498, 989929504, 989933687,
  989937693, 989941876, 989945882, 989950065, 989954071, 989958254, 989958310, 989962260, 989966443, 989978638,
  989986827, 989991010, 989999199, 989999255, 990007388, 990011394, 990015577, 990031955, 990040144, 990040200,
  990048333, 990048389, 990056522, 990064711, 990072900, 990081089, 990081145, 990089278, 990089334, 990097467,
  990097523, 990105656, 990105712, 990113845, 990113901, 990122090, 990130279, 990138412, 990146601, 990146657,
  990154790, 990154846, 990162979, 990163035, 990171168, 990179357, 990179413, 990187546, 990187602, 990195853,
  990203980, 990212113, 990212169, 990220302, 990220358, 990228491, 990228547, 990236680, 990244869, 990244987,
  990253058, 990253114, 990253176, 990261303, 990269492, 990269554, 990277681, 990285870, 990302248, 990310437,
  990318626, 990326815, 990335066, 990343193, 990351382, 990359571, 990367760, 990375949, 990384138, 990392327,
  990392389, 990400516, 990408705, 990416956, 990433334, 990441523, 990466090, 990507035, 990523413, 990556169,
  1006633020, 1006641209, 1006641219, 1006649398, 1006649408, 1006649474, 1006657587, 1006657597, 1006665776, 1006665786,
  1006673965, 1006673975, 1006682154, 1006682164, 1006690353, 1006698532, 1006698542, 1006698608, 1006706731, 1006706797,
  1006706811, 1006714910, 1006714920, 1006715000, 1006723099, 1006723109, 1006731288, 1006731298, 1006739477, 1006739487,
  1006747666, 1006747676, 1006747742, 1006747756, 1006755865, 1006755931, 1006764044, 1006764054, 1006764120, 1006764134,
  1006772309, 1006772323, 1006780422, 1006780432, 1006780498, 1006780512, 1006788611, 1006788687, 1006788701, 1006796800,
  1006796810, 1006804999, 1006805065, 1006813188, 1006813254, 1006813268, 1006821377, 1006821443, 1006821457, 1006829632,
  1006829646, 1006846010, 1006846024, 1006862388, 1006862402, 1006870577, 1006870591, 1006878766, 1006878780, 1006886955,
  1006886969, 1006895144, 1006895158, 1006903333, 1006911522, 1006911536, 1006919711, 1006919725, 1006927900, 1006927914,
  1006936089, 1006936103, 1006944278, 1006944292, 1006952467, 1006960656, 1006960670, 1006968845, 1006977034, 1006985223,
  1006985237, 1006993412, 1006993426, 1007001601, 1007001615, 1007009804, 1007026182, 1007034371, 1007042560, 1023410237,
  1023418426, 1023422612, 1023426615, 1023442993, 1023447179, 1023451182, 1023463557, 1023467560, 1023471746, 1023475749,
  1023479935, 1023483938, 1023488124, 1023488190, 1023496313, 1023500316, 1023504502, 1023508505, 1023512691, 1023516694,
  1023520880, 1023533072, 1023537258, 1023545447, 1023565828, 1023570014, 1023574017, 1023578203, 1023594647, 1023602770,
  1023610959, 1023611025, 1023619148, 1023627337, 1023635526, 1023643715, 1023651904, 1023651970, 1023660093, 1023668282,
  1023668348, 1023676471, 1023676537, 1023684660, 1023692849, 1023692915, 1023701038, 1023701104, 1023709293, 1023717416,
  1023717482, 1023725605, 1023725671, 1023733860, 1023741983, 1023750172, 1023750238, 1023758361, 1023758427, 1023766550,
  1023766616, 1023774739, 1023774805, 1023782928, 1023782994, 1023791117, 1023799306, 1023799372, 1023815684, 1023815750,
  1023815806, 1023823939, 1023832128, 1023840317, 1023848506, 1023848562, 1023856695, 1023864884, 1023873073, 1023881262,
  1023881318, 1023889451, 1023889507, 1023897640, 1023938585, 1023946774, 1023946830, 1023987775, 1023995964, 1024004097,
  1024012342, 1024102421, 1040187454, 1040187484, 1040195643, 1040195673, 1040203832, 1040203862, 1040212021, 1040212051,
  1040220210, 1040220240, 1040228399, 1040228429, 1040236588, 1040236618, 1040244777, 1040244807, 1040252996, 1040261155,
  1040261185, 1040269344, 1040269374, 1040277533, 1040277563, 1040285752, 1040302100, 1040302130, 1040302193, 1040310319,
  1040318478, 1040326697, 1040334856, 1040334886, 1040343075, 1040343138, 1040351234, 1040351264, 1040359453, 1040367642,
  1040367705, 1040375831, 1040384083, 1040392272, 1040400398, 1040400461, 1040408587, 1040408650, 1040416776, 1040416839,
  1040424965, 1040425028, 1040433154, 1040441406, 1040449595, 1040457784, 1040474162, 1040498729, 1040515107, 1040523296,
  1040547863, 1040556052, 1040572430, 1056964638, 1056964639, 1056964707, 1056968743, 1056968776, 1056968815, 1056972827,
  1056972828, 1056972860, 1056976965, 1056977049, 1056981016, 1056981017, 1056981049, 1056981085, 1056985154, 1056985193,
  1056985238, 1056989238, 1056989274, 1056993310, 1056993343, 1056993382, 1056997394, 1056997395, 1056997427, 1056997463,
  1057001499, 1057001571, 1057005583, 1057005584, 1057005616, 1057009688, 1057009721, 1057009760, 1057013772, 1057013773,
  1057013805, 1057017877, 1057017910, 1057017949, 1057017994, 1057021961, 1057021962, 1057021994, 1057022030, 1057026066,
  1057026099, 1057026138, 1057026183, 1057030150, 1057030151, 1057030219, 1057034255, 1057034288, 1057034327, 1057038339,
  1057042444, 1057042477, 1057042516, 1057042561, 1057046529, 1057046561, 1057046597, 1057050633, 1057050705, 1057050750,
  1057050805, 1057054750, 1057054786, 1057058822, 1057058855, 1057058894, 1057058939, 1057062975, 1057067011, 1057067044,
  1057067083, 1057067128, 1057071128, 1057075200, 1057075233, 1057075272, 1057079353, 1057083422, 1057083506, 1057087506,
  1057087542, 1057091611, 1057091650, 1057091695, 1057095695, 1057095731, 1057099884, 1057103884, 1057103920, 1057107989,
  1057108028, 1057108073, 1057112073, 1057112109, 1057116217, 1057116262, 1057116319, 1057120262, 1057124367, 1057124406,
  1057124451, 1057124506, 1057128451, 1057128487, 1057132556, 1057132595, 1057132640, 1057140745, 1057140784, 1057140829,
  1057148934, 1057148973, 1057149018, 1057149075, 1057153054, 1057157162, 1057157207, 1057161243, 1057165312, 1057165351,
  1057165453, 1057173540, 1057173585, 1057173642, 1057177621, 1057181729, 1057181774, 1057185810, 1057189918, 1057189963,
  1057193999, 1057198107, 1057198152, 1057198207, 1057202188, 1057202323, 1057206341, 1057206398, 1057214485, 1057214530,
  1057218566, 1057222674, 1057222774, 1057226755, 1057230863, 1057230963, 1057230965, 1057239052, 1057239097, 1057239154,
  1057247241, 1057247286, 1057247341, 1057247343, 1057255430, 1057255475, 1057255530, 1057263619, 1057263664, 1057263721,
  1057267835, 1057271808, 1057271908, 1057271910, 1057280097, 1057284213, 1057288231, 1057288286, 1057288288, 1057296420,
  1057296475, 1057300591, 1057304609, 1057304664, 1057304666, 1057312798, 1057312853, 1057312855, 1057316969, 1057320987,
  1057321044, 1057329176, 1057329231, 1057329233, 1057333347, 1057337365, 1057337420, 1057337422, 1057337491, 1057345554,
  1057345609, 1057345611, 1057353743, 1057353798, 1057353800, 1057361932, 1057361987, 1057361989, 1057366103, 1057370176,
  1057370178, 1057374292, 1057378310, 1057382481, 1057386499, 1057386554, 1057398859, 1057402934, 1057407048, 1057411121,
  1057411123, 1057419310, 1057427499, 1057435688, 1057435690, 1057443877, 1057460255, 1057468444, 1057468446, 1057476633,
  1057476635, 1057493013, 1057493082, 1057501200, 1057517578, 1057525838, 1057558594, 1057628225, 1073741851, 1073741859,
  1073741874, 1073741888, 1073741914, 1073741943, 1073745977, 1073745999, 1073750035, 1073750048, 1073750063, 1073754188,
  1073754245, 1073758229, 1073758237, 1073758252, 1073758266, 1073758292, 1073758321, 1073762355, 1073762377, 1073766418,
  1073766426, 1073766455, 1073766510, 1073766517, 1073770566, 1073774602, 1073774607, 1073774615, 1073774630, 1073774644,
  1073774670, 1073774699, 1073778733, 1073778755, 1073782791, 1073782796, 1073782804, 1073782819, 1073782833, 1073786922,
  1073786944, 1073790980, 1073790985, 1073790993, 1073791008, 1073791022, 1073791048, 1073791077, 1073791084, 1073795111,
  1073799174, 1073799182, 1073799211, 1073799237, 1073803322, 1073803379, 1073807386, 1073807400, 1073807426, 1073807455,
  1073811511, 1073815552, 1073815560, 1073815575, 1073815589, 1073815615, 1073815651, 1073819678, 1073819757, 1073823778,
  1073823804, 1073823833, 1073823840, 1073827867, 1073827889, 1073827946, 1073831938, 1073831953, 1073831993, 1073832022,
  1073832029, 1073840142, 1073840156, 1073840182, 1073840211, 1073844245, 1073844267, 1073844324, 1073848331, 1073848345,
  1073848371, 1073848400, 1073848407, 1073852456, 1073852513, 1073856534, 1073856560, 1073856589, 1073856630, 1073860645,
  1073860702, 1073864709, 1073864785, 1073868891, 1073872898, 1073872912, 1073872938, 1073872967, 1073872974, 1073877023,
  1073877080, 1073881127, 1073881156, 1073881163, 1073881197, 1073885212, 1073885269, 1073889290, 1073889316, 1073889345,
  1073889352, 1073893401, 1073893458, 1073897534, 1073897541, 1073905694, 1073905723, 1073905730, 1073909836, 1073913857,
  1073913883, 1073913912, 1073913919, 1073913953, 1073917968, 1073918025, 1073922072, 1073922101, 1073922108, 1073922142,
  1073926157, 1073926214, 1073930261, 1073930290, 1073930297, 1073930331, 1073934346, 1073934403, 1073938450, 1073938479,
  1073938520, 1073942592, 1073946639, 1073946668, 1073946675, 1073946709, 1073946731, 1073950724, 1073950781, 1073954828,
  1073954857, 1073954864, 1073958913, 1073958970, 1073963017, 1073963046, 1073963053, 1073963087, 1073963109, 1073967159,
  1073971206, 1073971235, 1073971276, 1073971325, 1073975348, 1073979431, 1073979487, 1073983537, 1073987584, 1073987613,
  1073987620, 1073987654, 1073991726, 1073995802, 1073995809, 1073999915, 1074003991, 1074003998, 1074004032, 1074004054,
  1074008104, 1074012180, 1074012187, 1074020369, 1074020376, 1074020410, 1074020432, 1074028558, 1074028621, 1074032671,
  1074036747, 1074036754, 1074036788, 1074040860, 1074044936, 1074044943, 1074044977, 1074044999, 1074049049, 1074053125,
  1074053132, 1074053188, 1074053231, 1074057238, 1074061321, 1074061355, 1074061377, 1074065427, 1074069510, 1074069544,
  1074069566, 1074073616, 1074081805, 1074085944, 1074089994, 1074098183, 1074102349, 1074110489, 1074114561, 1074118678,
  1074118727, 1074135056, 1074135105, 1074143294, 1074151499, 1074159623, 1074167812, 1074192444, 1074233389, 1074249751,
  1074282523, 1090519096, 1090519105, 1090519175, 1090523152, 1090523220, 1090527294, 1090531409, 1090531486, 1090535483,
  1090539530, 1090539675, 1090543663, 1090543672, 1090547719, 1090547787, 1090551852, 1090551861, 1090551931, 1090555908,
  1090555976, 1090560041, 1090560050, 1090564165, 1090564242, 1090568239, 1090568309, 1090572354, 1090576419, 1090576428,
  1090576498, 1090580620, 1090584608, 1090584617, 1090584687, 1090588732, 1090588809, 1090592797, 1090592806, 1090592876,
  1090596921, 1090600995, 1090601065, 1090605110, 1090609175, 1090613299, 1090617443, 1090625553, 1090625562, 1090625632,
  1090629677, 1090633742, 1090633751, 1090633821, 1090637866, 1090641931, 1090646132, 1090650129, 1090650199, 1090654244,
  1090654321, 1090658318, 1090658388, 1090662433, 1090662510, 1090666577, 1090670622, 1090670699, 1090674766, 1090678811,
  1090678888, 1090682955, 1090687077, 1090691074, 1090691144, 1090695189, 1090695266, 1090699333, 1090703378, 1090703455,
  1090711567, 1090711644, 1090715711, 1090719756, 1090723900, 1090727945, 1090728022, 1090732089, 1090736134, 1090740278,
  1090744323, 1090752512, 1090752589, 1090756656, 1090760778, 1090764845, 1090768967, 1090773034, 1090785345, 1090797601,
  1090801723, 1090805790, 1090813979, 1090818101, 1090822168, 1090826290, 1090830357, 1090838546, 1090838661, 1090846735,
  1090854924, 1090863113, 1090863228, 1090867235, 1090871302, 1090871417, 1090879491, 1090891802, 1090899991, 1090904173,
  1090920551, 1090924558, 1090936929, 1090940936, 1090949125, 1090969685, 1090986063, 1091035197, 1091067953, 1091100709,
  1091182599, 1107296295, 1107296364, 1107304484, 1107304511, 1107304522, 1107304553, 1107312673, 1107312700, 1107312711,
  1107312742, 1107320848, 1107320889, 1107329078, 1107329120, 1107337226, 1107337240, 1107337267, 1107337278, 1107337309,
  1107345415, 1107345429, 1107345467, 1107353604, 1107353645, 1107353656, 1107353687, 1107361793, 1107361834, 1107361845,
  1107361876, 1107369996, 1107370023, 1107370034, 1107370065, 1107378212, 1107378223, 1107378254, 1107386412, 1107386443,
  1107394590, 1107394601, 1107394632, 1107402752, 1107402779, 1107402790, 1107402821, 1107410968, 1107411010, 1107419157,
  1107419168, 1107419199, 1107427346, 1107427357, 1107427388, 1107435535, 1107435577, 1107443724, 1107443735, 1107451913,
  1107451924, 1107451955, 1107452012, 1107460102, 1107460113, 1107460144, 1107468291, 1107468302, 1107468333, 1107476480,
  1107476522, 1107484680, 1107484711, 1107484768, 1107492869, 1107492957, 1107501058, 1107501089, 1107501146, 1107509278,
  1107509335, 1107509380, 1107517524, 1107525656, 1107533845, 1107542034, 1107550223, 1107550280, 1107558412, 1107566601,
  1107566658, 1107583036, 1107591168, 1107599414, 1107599459, 1107607603, 1107615792, 1107623981, 1107624026, 1107632170,
  1107632243, 1107648548, 1107656782, 1107681304, 1107681349, 1107681377, 1107697682, 1107697727, 1107705871, 1107714133,
  1107771428, 1107795995, 1107796023, 1107828779, 1107845129, 1107918858, 1124073539, 1124081728, 1124098106, 1124106295,
  1124114484, 1124122673, 1124126868, 1124130862, 1124139051, 1124155429, 1124163618, 1124167813, 1124176002, 1124188185,
  1124192380, 1124196374, 1124200569, 1124204563, 1124208758, 1124212752, 1124216947, 1124220941, 1124229130, 1124241514,
  1124266081, 1124274270, 1124282459, 1124290648, 1124298837, 1124307026, 1124315215, 1124331593, 1124339782, 1124347971,
  1124356160, 1124380727, 1124388916, 1124397105, 1124405294, 1124413483, 1124429861, 1124438050, 1124446239, 1124462617,
  1124478995, 1124487283, 1124495373, 1124503562, 1124503661, 1124511751, 1124528129, 1124552795, 1124618342, 1140850704,
  1140850756, 1140858893, 1140858945, 1140867082, 1140875271, 1140875323, 1140883460, 1140883512, 1140891701, 1140916268,
  1140932646, 1140940835, 1140949024, 1140957213, 1140965402, 1140973591, 1140981780, 1140998158, 1141014536, 1141030914,
  1141031016, 1141039205, 1141063772, 1141071961, 1141080150, 1141080178, 1141088339, 1141096528, 1141104717, 1141104745,
  1141121123, 1141129284, 1141129312, 1141145662, 1141145690, 1141162040, 1141186607, 1141194824, 1141203013, 1141219363,
  1141219391, 1141252119, 1141260308, 1141276714, 1141301281, 1141317659, 1141350415, 1157627961, 1157632079, 1157632092,
  1157636150, 1157636162, 1157640268, 1157640281, 1157644339, 1157644351, 1157648470, 1157652611, 1157656646, 1157656659,
  1157660717, 1157660729, 1157664835, 1157664848, 1157668906, 1157668918, 1157668989, 1157673037, 1157677107, 1157681213,
  1157681226, 1157685296, 1157685367, 1157689402, 1157689415, 1157693473, 1157693485, 1157697683, 1157701662, 1157701674,
  1157701745, 1157705780, 1157705793, 1157709851, 1157709863, 1157713969, 1157713982, 1157718040, 1157718123, 1157722158,
  1157722250, 1157726229, 1157726312, 1157730347, 1157730360, 1157734430, 1157734501, 1157738536, 1157738549, 1157742607,
  1157742619, 1157742690, 1157746725, 1157746738, 1157750796, 1157750808, 1157750879, 1157754914, 1157758997, 1157759068,
  1157763103, 1157763116, 1157767174, 1157767186, 1157767257, 1157771292, 1157771384, 1157775363, 1157775375, 1157775446,
  1157783552, 1157783635, 1157787670, 1157787683, 1157791753, 1157791824, 1157795859, 1157795872, 1157804048, 1157804061,
  1157808131, 1157812237, 1157812250, 1157812329, 1157816320, 1157816391, 1157820426, 1157820439, 1157820518, 1157824580,
  1157828615, 1157828628, 1157828707, 1157832769, 1157836804, 1157836896, 1157840958, 1157844993, 1157845006, 1157845085,
  1157849147, 1157853195, 1157853274, 1157857336, 1157861463, 1157869652, 1157873714, 1157877762, 1157881903, 1157886030,
  1157890092, 1157898281, 1157902408, 1157910597, 1157914659, 1157918786, 1157922848, 1157926975, 1157931037, 1157939226,
  1157943353, 1157947415, 1157951542, 1157955604, 1157967920, 1157971982, 1157976109, 1157980171, 1157984298, 1157988360,
  1157992487, 1157996549, 1158000676, 1158017054, 1158041621, 1158041759, 1158049810, 1158057999, 1158066188, 1158074377,
  1158082566, 1158090755, 1158098944, 1158156378, 1158320158, 1158352941, 1158369319, 1174405143, 1174405165, 1174405190,
  1174413332, 1174413354, 1174413379, 1174413419, 1174413434, 1174421521, 1174421543, 1174421568, 1174421623, 1174429710,
  1174429732, 1174429757, 1174429797, 1174437899, 1174437921, 1174437946, 1174437986, 1174446088, 1174446110, 1174446135,
  1174446175, 1174454324, 1174454364, 1174454379, 1174462466, 1174462488, 1174462553, 1174470677, 1174470702, 1174470742,
  1174470757, 1174478866, 1174478891, 1174478931, 1174487120, 1174487135, 1174495244, 1174495269, 1174495309, 1174495324,
  1174503433, 1174503458, 1174503498, 1174503513, 1174511622, 1174511647, 1174511687, 1174511702, 1174519876, 1174519891,
  1174528000, 1174528080, 1174536214, 1174536254, 1174536269, 1174544403, 1174544443, 1174544458, 1174552592, 1174552632,
  1174552697, 1174560781, 1174560836, 1174568970, 1174569010, 1174569025, 1174569075, 1174577199, 1174577214, 1174585348,
  1174585388, 1174585403, 1174593537, 1174593577, 1174593592, 1174601766, 1174609970, 1174618144, 1174618159, 1174618209,
  1174626333, 1174626348, 1174626398, 1174634537, 1174642711, 1174642726, 1174642776, 1174650900, 1174650915, 1174650965,
  1174659089, 1174659104, 1174667278, 1174667293, 1174667343, 1174675467, 1174675482, 1174675573, 1174683721, 1174691845,
  1174691860, 1174700034, 1174700049, 1174708288, 1174716427, 1174716518, 1174724616, 1174732805, 1174732855, 1174740994,
  1174741044, 1174757422, 1174773800, 1174782030, 1174798367, 1174798408, 1174806597, 1174822934, 1174822975, 1174831123,
  1174847501, 1174855731, 1174888487, 1174904865, 1174921243, 1174953999, 1174994944, 1191182407, 1191190596, 1191206974,
  1191215163, 1191223352, 1191227553, 1191239730, 1191252120, 1191256108, 1191264297, 1191268498, 1191272486, 1191280675,
  1191297053, 1191305242, 1191313431, 1191321620, 1191325821, 1191346187, 1191354376, 1191358577, 1191366766, 1191374955,
  1191383144, 1191391333, 1191399522, 1191407711, 1191415900, 1191432278, 1191440467, 1191448656, 1191456845, 1191465034,
  1191473223, 1191489601, 1191497790, 1191505979, 1191514168, 1191522357, 1191530546, 1191538735, 1191555113, 1191571491,
  1191579680, 1191587869, 1191596058, 1191604247, 1191612436, 1191637003, 1191637145, 1191653381, 1191661570, 1191874626,
  1207959624, 1207967813, 1207967825, 1207976002, 1207976014, 1207984203, 1207992380, 1207992392, 1208000581, 1208008758,
  1208008770, 1208016947, 1208025136, 1208025148, 1208041514, 1208049715, 1208057892, 1208057904, 1208066081, 1208066093,
  1208074270, 1208074282, 1208082459, 1208082471, 1208090648, 1208090756, 1208098837, 1208107038, 1208115227, 1208123404,
  1208123416, 1208139782, 1208139794, 1208147971, 1208156160, 1208164361, 1208164457, 1208172550, 1208172646, 1208188928,
  1208189024, 1208197213, 1208221780, 1208238158, 1208246347, 1208254536, 1208279103, 1208295481, 1208311859, 1208320048,
  1208336426, 1208344615, 1208369182, 1208393749, 1208410127, 1208418316, 1208442883, 1224736841, 1224745030, 1224753219,
  1224757423, 1224769597, 1224781990, 1224785975, 1224810542, 1224851487, 1224855691, 1224859676, 1224867865, 1224876054,
  1224880258, 1224884243, 1224888447, 1224900621, 1224904825, 1224908810, 1224913014, 1224916999, 1224925188, 1224929392,
  1224933377, 1224937581, 1224962148, 1224978526, 1224986715, 1224994904, 1225035849, 1225044038, 1225068605, 1225076794,
  1225084983, 1225093172, 1225101361, 1225109550, 1225117739, 1225125928, 1225142306, 1225150495, 1225158684, 1225175062,
  1225183251, 1225191440, 1225216007, 1225224196, 1241514058, 1241530436, 1241538625, 1241546814, 1241555003, 1241563192,
  1241571381, 1241579570, 1241587759, 1241595948, 1241604137, 1241604206, 1241612326, 1241620515, 1241628704, 1241636893,
  1241637004, 1241645082, 1241661460, 1241669649, 1241677907, 1241686096, 1241694216, 1241694285, 1241702405, 1241702474,
  1241710594, 1241727041, 1241743419, 1241751608, 1241759797, 1241759839, 1241767986, 1241784364, 1241800784, 1241808973,
  1241825309, 1241841687, 1241849918, 1241858107, 1241923619, 1258291275, 1258295382, 1258299464, 1258303571, 1258307653,
  1258311760, 1258315842, 1258319949, 1258324031, 1258328138, 1258340409, 1258344516, 1258348598, 1258352705, 1258356787,
  1258360894, 1258369083, 1258377272, 1258381354, 1258385561, 1258393750, 1258397732, 1258401839, 1258405921, 1258410028,
  1258414110, 1258414205, 1258426406, 1258430583, 1258438677, 1258442784, 1258446866, 1258450973, 1258455055, 1258459162,
  1258463339, 1258467351, 1258467451, 1258471433, 1258471528, 1258483829, 1258491918, 1258496000, 1258496095, 1258500107,
  1258504284, 1258508296, 1258512473, 1258516485, 1258516585, 1258520662, 1258524674, 1258528851, 1258537040, 1258545229,
  1258553418, 1258557530, 1258561607, 1258565719, 1258569796, 1258573908, 1258577985, 1258586174, 1258590286, 1258594363,
  1258598475, 1258602552, 1258606664, 1258614853, 1258618930, 1258627119, 1258631231, 1258639420, 1258643497, 1258651686,
  1258655798, 1258659875, 1258663987, 1258676253, 1258680365, 1258684442, 1258688554, 1258692631, 1258700820, 1258709009,
  1258713121, 1258717198, 1258721310, 1258729499, 1258733576, 1258741765, 1258770444, 1258786822, 1258803200, 1275068450,
  1275068492, 1275076681, 1275084828, 1275084870, 1275093017, 1275093059, 1275101206, 1275109437, 1275117584, 1275117626,
  1275125815, 1275133962, 1275142151, 1275142193, 1275150340, 1275150382, 1275158529, 1275166760, 1275183138, 1275199516,
  1275207705, 1275215894, 1275224083, 1275240461, 1275248650, 1275256839, 1275273217, 1275297898, 1275387977, 1275445300,
  1275469867, 1275486245, 1291845732, 1291849735, 1291849772, 1291849776, 1291849794, 1291853898, 1291853921, 1291853942,
  1291857924, 1291857961, 1291857965, 1291857983, 1291862087, 1291866113, 1291866150, 1291866154, 1291866172, 1291866242,
  1291870276, 1291870299, 1291870320, 1291870325, 1291874343, 1291878465, 1291878488, 1291882528, 1291882532, 1291882550,
  1291886654, 1291886677, 1291886703, 1291890717, 1291890721, 1291890739, 1291890833, 1291894843, 1291898906, 1291898910,
  1291898998, 1291903055, 1291903076, 1291907095, 1291907099, 1291907117, 1291907187, 1291911221, 1291911244, 1291911265,
  1291915284, 1291915288, 1291915376, 1291919410, 1291919433, 1291919454, 1291923473, 1291923477, 1291923565, 1291927599,
  1291927622, 1291927643, 1291927648, 1291931662, 1291931684, 1291931754, 1291931778, 1291935811, 1291935832, 1291939855,
  1291939873, 1291939943, 1291943977, 1291944000, 1291944021, 1291944026, 1291948040, 1291948044, 1291948062, 1291952166,
  1291952189, 1291952210, 1291956233, 1291956251, 1291956321, 1291956345, 1291960378, 1291960404, 1291964422, 1291964440,
  1291964510, 1291964534, 1291968544, 1291968567, 1291968588, 1291968593, 1291972611, 1291972629, 1291972699, 1291976733,
  1291976756, 1291976777, 1291980800, 1291980818, 1291980888, 1291980912, 1291984922, 1291984966, 1291989007, 1291989077,
  1291989101, 1291993111, 1291993134, 1291993155, 1291993160, 1291997196, 1291997266, 1291997321, 1292001300, 1292001323,
  1292001349, 1292005385, 1292005455, 1292005479, 1292009489, 1292009512, 1292013574, 1292013644, 1292013668, 1292017678,
  1292017701, 1292017722, 1292021763, 1292021833, 1292025890, 1292025916, 1292029952, 1292030046, 1292034079, 1292034100,
  1292034105, 1292038235, 1292038266, 1292042245, 1292042268, 1292042289, 1292042294, 1292046400, 1292046424, 1292050434,
  1292050457, 1292050478, 1292050483, 1292054589, 1292054613, 1292058646, 1292058667, 1292058672, 1292062778, 1292062802,
  1292062833, 1292066835, 1292066861, 1292070967, 1292070991, 1292071022, 1292075024, 1292079156, 1292079180, 1292079211,
  1292083213, 1292083234, 1292083239, 1292087345, 1292087400, 1292091509, 1292095534, 1292095558, 1292095589, 1292099591,
  1292099617, 1292103723, 1292107780, 1292107801, 1292107806, 1292111912, 1292115969, 1292115990, 1292115995, 1292120101,
  1292120125, 1292124184, 1292124303, 1292128290, 1292128314, 1292132368, 1292132454, 1292136479, 1292136503, 1292136534,
  1292140557, 1292140562, 1292144668, 1292144692, 1292144723, 1292148746, 1292148751, 1292152857, 1292152881, 1292156935,
  1292156940, 1292161070, 1292161101, 1292165129, 1292169259, 1292173313, 1292173318, 1292173399, 1292177424, 1292177448,
  1292181507, 1292181588, 1292185637, 1292189696, 1292193802, 1292193826, 1292193857, 1292201991, 1292202015, 1292202046,
  1292210180, 1292210204, 1292210235, 1292218369, 1292218393, 1292226613, 1292230722, 1292234771, 1292238911, 1292242960,
  1292251149, 1292251180, 1292255289, 1292259338, 1292259369, 1292263478, 1292267558, 1292271667, 1292275716, 1292283905,
  1292288045, 1292288083, 1292292125, 1292296234, 1292300314, 1292304423, 1292345368, 1292349448, 1292353557, 1292357637,
  1292365826, 1292378124, 1292386313, 1292402691, 1292464248, 1292603471, 1308622926, 1308631058, 1308631092, 1308631115,
  1308631128, 1308639247, 1308639304, 1308639317, 1308647470, 1308647493, 1308655625, 1308655659, 1308655682, 1308655695,
  1308663814, 1308663871, 1308663884, 1308672060, 1308680192, 1308680249, 1308688438, 1308696604, 1308704793, 1308704816,
  1308704829, 1308712982, 1308713005, 1308713018, 1308721194, 1308721207, 1308729360, 1308729383, 1308729396, 1308737572,
  1308737585, 1308745738, 1308745761, 1308745774, 1308753927, 1308753950, 1308762116, 1308762139, 1308762152, 1308770305,
  1308770341, 1308778530, 1308778601, 1308786706, 1308794908, 1308803084, 1308803168, 1308811273, 1308811286, 1308811357,
  1308819462, 1308819475, 1308819546, 1308827664, 1308835840, 1308852231, 1308852302, 1308860491, 1308868609, 1308876869,
  1308885058, 1308893247, 1308901436, 1308909625, 1308917814, 1308926003, 1308926036, 1308934192, 1308950570, 1308975137,
  1308983326, 1308983359, 1308991515, 1308999704, 1309007893, 1309016082, 1309024271, 1309032460, 1309048838, 1309089853,
  1325400143, 1325416521, 1325424710, 1325432899, 1325441088, 1325449277, 1325457466, 1325482033, 1325506600, 1325514789,
  1325539356, 1325547545, 1325555734, 1325559947, 1325563923, 1325572112, 1325576325, 1325580301, 1325596679, 1325609081,
  1325613057, 1325617270, 1325641837, 1325650026, 1325690971, 1325707349, 1325715538, 1325723727, 1325756483, 1325781050,
  1325789239, 1325805617, 1325813806, 1325821995, 1325838373, 1325879318, 1325920263, 1325928452, 1342177360, 1342181402,
  1342181437, 1342181487, 1342189626, 1342189676, 1342193738, 1342197815, 1342197865, 1342205969, 1342210116, 1342214158,
  1342218305, 1342222347, 1342222382, 1342222432, 1342226494, 1342230571, 1342230621, 1342234683, 1342238810, 1342242872,
  1342246914, 1342246949, 1342246999, 1342251061, 1342259250, 1342263377, 1342267439, 1342271516, 1342275628, 1342279755,
  1342287944, 1342296083, 1342296133, 1342300195, 1342304322, 1342308384, 1342312461, 1342312511, 1342312556, 1342320700,
  1342328839, 1342328889, 1342332951, 1342337028, 1342337078, 1342337123, 1342341140, 1342345217, 1342349329, 1342353456,
  1342353501, 1342357518, 1342361645, 1342365707, 1342369834, 1342369879, 1342373896, 1342378023, 1342386212, 1342386257,
  1342390274, 1342394401, 1342394446, 1342402590, 1342402635, 1342410779, 1342410824, 1342418968, 1342419013, 1342419083,
  1342427157, 1342427202, 1342435391, 1342451769, 1342459913, 1342464095, 1342468147, 1342476336, 1342484480, 1342484525,
  1342500903, 1342505040, 1342509092, 1342517281, 1342517351, 1342521418, 1342533659, 1342537796, 1342541848, 1342550037,
  1342558226, 1342566415, 1342566485, 1342574604, 1342590982, 1342595119, 1342607360, 1358954577, 1358958685, 1358966874,
  1358970955, 1358975063, 1358983252, 1358987333, 1358991441, 1358995522, 1358999630, 1359007819, 1359011900, 1359016008,
  1359024197, 1359032386, 1359036467, 1359048764, 1359052845, 1359056953, 1359061034, 1359069223, 1359073331, 1359081520,
  1359089709, 1359093790, 1359097898, 1359101979, 1359110168, 1359114276, 1359126546, 1359130654, 1359134735, 1359138843,
  1359142924, 1359147032, 1359155221, 1359159302, 1359163518, 1359167491, 1359171599, 1359171707, 1359179788, 1359187977,
  1359196166, 1359196274, 1359204355, 1359212544, 1359220841, 1359237219, 1359269975, 1359278164, 1359286353, 1359294542,
  1359319109, 1359327298, 1359343676, 1359376432, 1359384621, 1359392810, 1359417377, 1359441944, 1359450133, 1359458322,
  1359466511, 1359474700, 1375731794, 1375739983, 1375756361, 1375764550, 1375772739, 1375780928, 1375789117, 1375797306,
  1375805495, 1375821873, 1375830062, 1375838251, 1375846440, 1375854629, 1375862818, 1375879196, 1375895574, 1375903763,
  1375911952, 1375936519, 1375944708, 1375952897, 1375969375, 1375985753, 1376026698, 1376026721, 1376034887, 1376043099,
  1376051265, 1376067666, 1376084044, 1376100399, 1376116777, 1376231446, 1392509011, 1392525389, 1392541767, 1392549956,
  1392558145, 1392566334, 1392574523, 1392582712, 1392590901, 1392615468, 1392623657, 1392648224, 1392656413, 1392672791,
  1392689169, 1392697358, 1392705547, 1392709766, 1392721925, 1392730114, 1392734333, 1392750711, 1392783467, 1392808034,
  1392824412, 1392848979, 1392906302, 1392939058, 1392963625, 1392971814, 1392980003, 1392996381, 1393012759, 1393029137,
  1393037326, 1409286184, 1409286198, 1409294373, 1409294387, 1409294417, 1409302562, 1409302576, 1409310751, 1409310765,
  1409310809, 1409318940, 1409318954, 1409318984, 1409327143, 1409327173, 1409327187, 1409335318, 1409335332, 1409335362,
  1409335376, 1409343551, 1409351696, 1409351710, 1409351740, 1409351754, 1409359885, 1409359929, 1409359943, 1409368088,
  1409368118, 1409368132, 1409368166, 1409384452, 1409384510, 1409392641, 1409392655, 1409392685, 1409392699, 1409392733,
  1409400844, 1409400874, 1409400922, 1409409077, 1409417222, 1409417266, 1409417300, 1409425441, 1409425455, 1409425489,
  1409433600, 1409433630, 1409433644, 1409441819, 1409441833, 1409441867, 1409450008, 1409450022, 1409450056, 1409466434,
  1409474575, 1409482764, 1409482778, 1409482830, 1409490953, 1409490967, 1409491001, 1409499142, 1409499156, 1409499190,
  1409499208, 1409507331, 1409507345, 1409515520, 1409515568, 1409515586, 1409523723, 1409523757, 1409531912, 1409531946,
  1409540101, 1409540135, 1409540153, 1409548290, 1409556513, 1409564720, 1409572891, 1409572909, 1409581080, 1409581098,
  1409589269, 1409605647, 1409605665, 1409613854, 1409630214, 1409630232, 1409638403, 1409638421, 1409646592, 1409646670,
  1409654799, 1409662988, 1409679366, 1409712182, 1409761316, 1426063380, 1426063423, 1426063445, 1426067578, 1426071569,
  1426071634, 1426079758, 1426079823, 1426087947, 1426087990, 1426092145, 1426096136, 1426096179, 1426096201, 1426100334,
  1426104325, 1426104390, 1426108523, 1426112514, 1426112557, 1426116712, 1426120746, 1426120768, 1426128935, 1426137124,
  1426137146, 1426145313, 1426145335, 1426149468, 1426153502, 1426157657, 1426161691, 1426161713, 1426165846, 1426169880,
  1426169902, 1426174035, 1426178069, 1426178091, 1426182224, 1426186280, 1426190413, 1426194447, 1426194469, 1426198602,
  1426202636, 1426202658, 1426210847, 1426214980, 1426219014, 1426223258, 1426227203, 1426231358, 1426235392, 1426235414,
  1426239547, 1426247736, 1426251792, 1426255925, 1426259981, 1426264114, 1426264238, 1426272303, 1426276359, 1426280492,
  1426280581, 1426284548, 1426288681, 1426288770, 1426292737, 1426296870, 1426321437, 1426329626, 1426346004, 1426362382,
  1426370660, 1426378760, 1426378884, 1426395138, 1426395227, 1426395262, 1426403416, 1426403451, 1426419829, 1426427983,
  1426452550, 1426460774, 1426468928, 1426485341, 1426501684, 1426501719, 1426518097, 1426526251, 1426575385, 1426583695,
  1426591763, 1426624554, 1426632743, 1426690066, 1426714633, 1426796658, 1442848851, 1442865229, 1442873418, 1442881607,
  1442889796, 1442897985, 1442906174, 1442914363, 1442922552, 1442930741, 1442947119, 1442963497, 1442979875, 1442988064,
  1442996253, 1443004442, 1443012631, 1443020820, 1443037198, 1443053576, 1443061765, 1443069954, 1443233851, 1443307564,
  1459617866, 1459621988, 1459622002, 1459626055, 1459630177, 1459630191, 1459634244, 1459634257, 1459638366, 1459646569,
  1459650635, 1459654744, 1459658811, 1459658824, 1459662933, 1459662947, 1459667000, 1459671122, 1459671136, 1459675202,
  1459687500, 1459687514, 1459691567, 1459695703, 1459699756, 1459699769, 1459703878, 1459703892, 1459707945, 1459707958,
  1459712067, 1459712081, 1459716147, 1459720256, 1459720270, 1459724323, 1459724336, 1459728445, 1459732512, 1459732525,
  1459740701, 1459740714, 1459744823, 1459744837, 1459748903, 1459753026, 1459757079, 1459757092, 1459761201, 1459761215,
  1459769404, 1459773457, 1459773470, 1459777579, 1459777593, 1459781646, 1459785782, 1459789835, 1459798024, 1459798037,
  1459802146, 1459802160, 1459806213, 1459806226, 1459810335, 1459810349, 1459818538, 1459822604, 1459826713, 1459830793,
  1459834902, 1459834916, 1459835018, 1459843091, 1459843105, 1459843227, 1459847171, 1459851280, 1459851294, 1459855360,
  1459859469, 1459859483, 1459867658, 1459867672, 1459875847, 1459884036, 1459884050, 1459892225, 1459892239, 1459892341,
  1459908719, 1459916806, 1459924995, 1459925097, 1459933306, 1459957853, 1459966042, 1459998818, 1460006987, 1460015176,
  1460023385, 1460031554, 1460039743, 1460047952, 1460056121, 1460056141, 1460064310, 1460064330, 1460072519, 1460088897,
  1460097086, 1460105255, 1460129822, 1460129842, 1460138011, 1460146220, 1460228110, 1476395060, 1476403249, 1476427852,
  1476436005, 1476436041, 1476452383, 1476460572, 1476468797, 1476476986, 1476485139, 1476485175, 1476493328, 1476493364,
  1476501553, 1476509742, 1476517931, 1476526084, 1476526120, 1476526176, 1476534273, 1476534365, 1476542498, 1476542554,
  1476550743, 1476558876, 1476567065, 1476567121, 1476575254, 1476591632, 1476599877, 1476624388, 1476624444, 1476640822,
  1476649011, 1476673578, 1476681767, 1476714523, 1476722712, 1476730901, 1476747355, 1476755468, 1476788224, 1493172313,
  1493180502, 1493188691, 1493205069, 1493213258, 1493221447, 1493229636, 1493246014, 1493254203, 1493270581, 1493278770,
  1493303337, 1493319715, 1493327904, 1493336093, 1493352471, 1493360660, 1493368849, 1493385227, 1493393416, 1493401605,
  1493409794, 1493479534, 1493487723, 1493512290, 1493536857, 1493553235, 1493594180, 1493643314, 1493651503, 1493667881,
  1493676070, 1493741582, 1493757960, 1509949453, 1509949530, 1509957642, 1509957719, 1509965831, 1509965908, 1509974020,
  1509974097, 1509998664, 1510006853, 1510015042, 1510015057, 1510023231, 1510031420, 1510039609, 1510039624, 1510047813,
  1510055987, 1510064176, 1510072365, 1510080554, 1510080569, 1510088743, 1510096932, 1510096947, 1510105121, 1510105136,
  1510113310, 1510121499, 1510129688, 1510137877, 1510137892, 1510146066, 1510154270, 1510162459, 1510178822, 1510178837,
  1510187011, 1510187026, 1510203404, 1510211593, 1510219782, 1510236160, 1510285393, 1510293582, 1510334527, 1510367283,
  1510400039, 1510432795, 1526726747, 1526730769, 1526730775, 1526730809, 1526730863, 1526734930, 1526738958, 1526738964,
  1526743119, 1526743125, 1526747147, 1526747153, 1526747187, 1526751314, 1526755376, 1526759497, 1526759503, 1526763525,
  1526763531, 1526763565, 1526763619, 1526767686, 1526771714, 1526771720, 1526771754, 1526771858, 1526775875, 1526775881,
  1526779909, 1526779943, 1526788098, 1526788132, 1526792259, 1526796321, 1526796375, 1526796425, 1526800442, 1526800448,
  1526804510, 1526804564, 1526804614, 1526808631, 1526812753, 1526816826, 1526816878, 1526820942, 1526825009, 1526825015,
  1526825067, 1526829131, 1526833198, 1526837266, 1526837320, 1526845509, 1526849582, 1526849634, 1526849689, 1526853698,
  1526857771, 1526857823, 1526861887, 1526865960, 1526870022, 1526870126, 1526874143, 1526874149, 1526874201, 1526878211,
  1526878265, 1526882332, 1526882338, 1526886454, 1526886504, 1526890521, 1526890527, 1526890579, 1526894643, 1526894693,
  1526898768, 1526902832, 1526902882, 1526906899, 1526911021, 1526911145, 1526915146, 1526919260, 1526923335, 1526927399,
  1526927449, 1526931472, 1526931524, 1526931579, 1526935588, 1526939655, 1526943777, 1526943827, 1526947850, 1526947902,
  1526951966, 1526952016, 1526956033, 1526960155, 1526960205, 1526968344, 1526968394, 1526972469, 1526976533, 1526976648,
  1526980658, 1526980713, 1526984722, 1526984772, 1526988847, 1526988893, 1526992911, 1526997082, 1526997091, 1527001100,
  1527001150, 1527009289, 1527009339, 1527013469, 1527017478, 1527017528, 1527021603, 1527025667, 1527029847, 1527033856,
  1527033906, 1527046216, 1527050284, 1527050349, 1527054405, 1527058547, 1527062548, 1527066662, 1527070737, 1527070783,
  1527078926, 1527083114, 1527095304, 1527095359, 1527103539, 1527119917, 1527123985, 1527132248, 1527136295, 1527140363,
  1527148552, 1527156815, 1527169060, 1527177249, 1527193618, 1527193627, 1527210005, 1527214138, 1527222327, 1527226383,
  1527234563, 1527242761, 1527267328, 1527279650, 1527312406, 1527320595, 1543520326, 1543528531, 1543536720, 1543544893,
  1543553082, 1543561271, 1543569460, 1543569476, 1543577649, 1543585838, 1543585854, 1543594027, 1543602216, 1543610421,
  1543618610, 1543626799, 1543634972, 1543643161, 1543643177, 1543651350, 1543659555, 1543667728, 1543667744, 1543675917,
  1543675933, 1543684106, 1543684122, 1543700484, 1543708673, 1543716878, 1543741445, 1543749634, 1560285249, 1560289370,
  1560293438, 1560301669, 1560305748, 1560309816, 1560309858, 1560313937, 1560318005, 1560318047, 1560322171, 1560330315,
  1560330360, 1560334383, 1560334425, 1560338504, 1560338549, 1560342572, 1560342614, 1560346693, 1560350761, 1560358950,
  1560358992, 1560363071, 1560367139, 1560371305, 1560375328, 1560375370, 1560383559, 1560387638, 1560391706, 1560391748,
  1560395827, 1560399895, 1560399937, 1560404061, 1560408084, 1560408126, 1560412205, 1560416315, 1560420394, 1560424462,
  1560424504, 1560428628, 1560432651, 1560432693, 1560436772, 1560436817, 1560440882, 1560444961, 1560445006, 1560449029,
  1560449071, 1560453195, 1560457218, 1560457260, 1560461339, 1560461384, 1560469528, 1560469573, 1560473638, 1560477717,
  1560481827, 1560485906, 1560485951, 1560494095, 1560494140, 1560498205, 1560502284, 1560506394, 1560510518, 1560514583,
  1560518662, 1560522772, 1560526896, 1560530961, 1560535040, 1560539150, 1560547339, 1560551463, 1560563717, 1560567841,
  1560571906, 1560572030, 1560580219, 1560584219, 1560592408, 1560596597, 1560600597, 1560604786, 1560616975, 1560633353,
  1560637542, 1560645731, 1560649731, 1560657920, 1560662109, 1560703054, 1560743999, 1560768566, 1560801322, 1577082965,
  1577099343, 1577115721, 1577123910, 1577132099, 1577140288, 1577148477, 1577181233, 1577197611, 1577205800, 1577213989,
  1577238556, 1577246745, 1577254934, 1577263123, 1577271312, 1577279501, 1577287690, 1577304068, 1577312257, 1593835615,
  1593839657, 1593839664, 1593847853, 1593856035, 1593860182, 1593864231, 1593868371, 1593872420, 1593880602, 1593880609,
  1593884749, 1593888791, 1593888798, 1593896980, 1593896987, 1593901127, 1593905169, 1593905176, 1593909316, 1593909385,
  1593913358, 1593913365, 1593921547, 1593921554, 1593925694, 1593929743, 1593933883, 1593937932, 1593942072, 1593946114,
  1593946121, 1593954310, 1593958450, 1593958519, 1593962499, 1593974828, 1593991206, 1593991275, 1593995443, 1593999395,
  1594007584, 1594007653, 1594015773, 1594023962, 1594024031, 1594032220, 1594040409, 1594048529, 1594056718, 1594056787,
  1594064907, 1594064976, 1594073165, 1594089474, 1594089543, 1594130488, 1594138677, 1594146866, 1594155055, 1594163244,
  1594171433, 1594175601, 1594179622, 1594204189, 1594212378, 1594216546, 1594220567, 1594232924, 1594236945, 1594245134,
  1610616871, 1610616883, 1610620944, 1610620958, 1610621000, 1610625072, 1610629133, 1610629147, 1610629189, 1610629210,
  1610633249, 1610633261, 1610637322, 1610637378, 1610641438, 1610641450, 1610645511, 1610645525, 1610645567, 1610649627,
  1610649639, 1610653700, 1610653714, 1610653756, 1610657816, 1610661889, 1610661903, 1610661945, 1610661966, 1610661982,
  1610662005, 1610666017, 1610670092, 1610670134, 1610670155, 1610670171, 1610674194, 1610674206, 1610674313, 1610678281,
  1610678323, 1610678344, 1610682383, 1610686470, 1610686512, 1610686549, 1610690572, 1610690691, 1610694659, 1610694701,
  1610694722, 1610694738, 1610694761, 1610698761, 1610702848, 1610702890, 1610702911, 1610702927, 1610706950, 1610706962,
  1610707069, 1610711100, 1610711139, 1610719268, 1610723328, 1610727457, 1610727478, 1610735683, 1610739718, 1610743856,
  1610743895, 1610747907, 1610748017, 1610752045, 1610752084, 1610756096, 1610760213, 1610760234, 1610760250, 1610768402,
  1610768423, 1610768462, 1610772581, 1610776591, 1610776612, 1610776628, 1610776651, 1610780773, 1610784801, 1610784817,
  1610784840, 1610792969, 1610792990, 1610793006, 1610793029, 1610797151, 1610801158, 1610809384, 1610817536, 1610817557,
  1610817573, 1610821715, 1610825746, 1610825785, 1610829923, 1610833935, 1610833951, 1610833974, 1610838093, 1610842163,
  1610842217, 1610846282, 1610846285, 1610846301, 1610850313, 1610850352, 1610862660, 1610862663, 1610862679, 1610866691,
  1610866707, 1610874880, 1610879038, 1610879057, 1610883085, 1610887227, 1610891274, 1610891297, 1610891351, 1610895416,
  1610895419, 1610899486, 1610899540, 1610903608, 1610907675, 1610911813, 1610915864, 1610919983, 1610920002, 1610924053,
  1610928172, 1610928191, 1610936361, 1610936364, 1610940431, 1610944550, 1610944553, 1610944569, 1610952739, 1610960928,
  1610960947, 1610964998, 1610973187, 1610973241, 1610977325, 1610981376, 1610993684, 1610993703, 1611001873, 1611001892,
  1611010081, 1611034629, 1611042837, 1611075593, 1627390049, 1627414616, 1627422805, 1627430994, 1627439183, 1627463750,
  1627471939, 1627480128, 1627500746, 1627521073, 1627529262, 1627537451, 1627553829, 1627562018, 1627570207, 1627578396,
  1627586585, 1627594774, 1627619341, 1627635719, 1627652097, 1627795550, 1627926574, 1644167231, 1644175420, 1644175455,
  1644183609, 1644183644, 1644191798, 1644199987, 1644200022, 1644208176, 1644208211, 1644216365, 1644224589, 1644232743,
  1644232778, 1644240932, 1644240967, 1644249121, 1644249156, 1644257310, 1644257345, 1644265534, 1644265590, 1644273688,
  1644273723, 1644290066, 1644290101, 1644290157, 1644298255, 1644298290, 1644306444, 1644306479, 1644314633, 1644314668,
  1644322822, 1644322857, 1644322934, 1644339235, 1644339312, 1644347424, 1644347480, 1644347501, 1644355613, 1644355669,
  1644363802, 1644371991, 1644380180, 1644388369, 1644388446, 1644396558, 1644404747, 1644404803, 1644412936, 1644421125,
  1644421181, 1644429314, 1644437559, 1644445769, 1644486693, 1644494882, 1644535848, 1644560394, 1644568583, 1660948516,
  1660948537, 1660948594, 1660948622, 1660956726, 1660956811, 1660960861, 1660964894, 1660964915, 1660969050, 1660973083,
  1660973104, 1660973161, 1660977239, 1660981272, 1660985491, 1660989461, 1660989482, 1660997650, 1661001806, 1661005860,
  1661005917, 1661005945, 1661009995, 1661014049, 1661022217, 1661022238, 1661022295, 1661026373, 1661030406, 1661030512,
  1661034562, 1661042751, 1661046784, 1661046805, 1661046862, 1661055051, 1661055079, 1661059129, 1661063240, 1661063268,
  1661067318, 1661071429, 1661083696, 1661083759, 1661083787, 1661087807, 1661095996, 1661100074, 1661100137, 1661104128,
  1661104185, 1661104213, 1661108263, 1661112374, 1661112402, 1661116452, 1661116515, 1661120563, 1661124641, 1661128752,
  1661128780, 1661132830, 1661145130, 1661145158, 1661149208, 1661149271, 1661157397, 1661161536, 1661165677, 1661169697,
  1661169725, 1661173775, 1661177886, 1661177914, 1661181964, 1661182027, 1661186075, 1661186103, 1661190216, 1661194264,
  1661198342, 1661198405, 1661202481, 1661210642, 1661210670, 1661214783, 1661218831, 1661218859, 1661227020, 1661227048,
  1661231161, 1661235209, 1661235237, 1661243398, 1661251587, 1661251615, 1661255728, 1661259776, 1661267993, 1661272106,
  1661276182, 1661276286, 1661280295, 1661284371, 1661296673, 1661300749, 1661308938, 1661309042, 1661313051, 1661321240,
  1661329429, 1661333505, 1661345807, 1661349987, 1661378563, 1661390932, 1661407310, 1677746267, 1677770834, 1677795401,
  1677803590, 1677819968, 1677836346, 1677852724, 1677869102, 1677885480, 1677893669, 1677901858, 1677910047, 1677918236,
  1677926425, 1677934614, 1677959181, 1677967370, 1694531673, 1694556240, 1694572618, 1694597185, 1694613563, 1694621752,
  1694629941, 1694638130, 1694670886, 1694679075, 1694711831, 1694728209, 1694736398, 1694752776, 1694760965, 1694769154,
  1694855290, 1694994503, 1695043637, 1695076393, 1695092771, 1711276056, 1711284245, 1711292434, 1711292512, 1711300623,
  1711308890, 1711325190, 1711325268, 1711333379, 1711333457, 1711341568, 1711349863, 1711366213, 1711382591, 1711382608,
  1711390780, 1711390797, 1711398986, 1711407158, 1711415347, 1711423536, 1711431725, 1711431742, 1711431753, 1711448131,
  1711456309, 1711464481, 1711464498, 1711464509, 1711472687, 1711480859, 1711480876, 1711489048, 1711489065, 1711497254,
  1711497265, 1711505426, 1711505443, 1711513615, 1711513643, 1711521821, 1711521832, 1711546371, 1711554560, 1711562766,
  1711579144, 1711595533, 1728110674, 1728118863, 1728143430, 1728167997, 1728176186, 1728184375, 1728200753, 1728208942,
  1728217131, 1728233509, 1728241698, 1728266265, 1728274454, 1728282643, 1728315399, 1728323588, 1728606263, 1744871437,
  1744879626, 1744887815, 1744904193, 1744920647, 1744928836, 1744961592, 1744977970, 1744994348, 1745002537, 1745076238,
  1761611809, 1761611842, 1761615919, 1761620031, 1761620086, 1761624108, 1761624163, 1761632297, 1761636376, 1761636409,
  1761640486, 1761644565, 1761644653, 1761652754, 1761652787, 1761656864, 1761656919, 1761660943, 1761661031, 1761665053,
  1761669165, 1761673242, 1761673297, 1761677321, 1761677354, 1761681431, 1761685510, 1761685543, 1761689620, 1761689675,
  1761693699, 1761693732, 1761693787, 1761697809, 1761701888, 1761701921, 1761705998, 1761710110, 1761714187, 1761714242,
  1761718299, 1761718354, 1761722376, 1761722431, 1761726488, 1761726543, 1761730565, 1761734732, 1761734797, 1761738754,
  1761738809, 1761742866, 1761742921, 1761742986, 1761746998, 1761751055, 1761755187, 1761759244, 1761759299, 1761767488,
  1761775622, 1761775677, 1761775742, 1761783811, 1761783866, 1761787943, 1761792000, 1761792055, 1761796132, 1761800244,
  1761804321, 1761804381, 1761808498, 1761812510, 1761816622, 1761820699, 1761824811, 1761837077, 1761841189, 1761845266,
  1761849378, 1761853455, 1761857567, 1761861777, 1761865821, 1761869833, 1761869937, 1761873945, 1761874010, 1761878022,
  1761882134, 1761882199, 1761886211, 1761898512, 1761910838, 1761910911, 1761914890, 1761919027, 1761923079, 1761939457,
  1761939522, 1761955900, 1761972278, 1761992801, 1761996845, 1762005034, 1762021412, 1762033673, 1762041935, 1762046054,
  1762070546, 1762078735, 1762091069, 1762103302, 1762131985, 1762140203, 1762242685, 1762254935, 1778442325, 1778475081,
  1778483270, 1778524215, 1778540593, 1778556971, 1778565160, 1778581538, 1778597916, 1778614294, 1778622483, 1778647050,
  1778655239, 1795244109, 1795285054, 1795325999, 1795358755, 1795391511, 1795407889, 1795440645, 1795600491, 1795657814,
  1811996759, 1812021326, 1812037704, 1812062271, 1812070460, 1812103234, 1812111405, 1812119594, 1812135972, 1812152350,
  1812152368, 1812160557, 1812176917, 1812176935, 1812217862, 1812226051, 1812242447, 1812267014, 1828716653, 1828724842,
  1828749409, 1828790354, 1828806732, 1828814921, 1828847677, 1828864055, 1828880433, 1828888622, 1828905000, 1828921378,
  1828929567, 1828937756, 1829204062, 1829376031, 1829400598, 1845493825, 1845502007, 1845510196, 1845518385, 1845518392,
  1845526574, 1845534763, 1845542952, 1845542959, 1845551141, 1845559337, 1845567519, 1845567526, 1845575708, 1845575715,
  1845583897, 1845592086, 1845600275, 1845600282, 1845608464, 1845608471, 1845608516, 1845616653, 1845616660, 1845616705,
  1845633031, 1845633038, 1845633083, 1845649409, 1845665839, 1845739540, 1845780485, 1845788674, 1845813311, 1845837878,
  1845846067, 1845862454, 1845919777, 1862271017, 1862279206, 1862283389, 1862287395, 1862287465, 1862295584, 1862303843,
  1862311962, 1862320151, 1862324334, 1862328340, 1862332523, 1862336529, 1862344718, 1862352907, 1862361166, 1862373468,
  1862377474, 1862377544, 1862385733, 1862389846, 1862402111, 1862410300, 1862414413, 1862418489, 1862426678, 1862430791,
  1862434867, 1862438980, 1862447169, 1862459434, 1862471736, 1862484001, 1862488114, 1862496303, 1862500379, 1862504492,
  1862520870, 1862524946, 1862529059, 1862533135, 1862553626, 1862557702, 1862578193, 1862586382, 1862594571, 1862602760,
  1862610949, 1862635601, 1862660168, 1862668357, 1862676546, 1862684735, 1862717491, 1879048264, 1879052301, 1879052319,
  1879056453, 1879060490, 1879060508, 1879060514, 1879068697, 1879068703, 1879076868, 1879076930, 1879085057, 1879085081,
  1879085119, 1879089209, 1879093264, 1879093270, 1879093308, 1879101453, 1879101459, 1879101497, 1879109648, 1879109686,
  1879113776, 1879117837, 1879117875, 1879121965, 1879126026, 1879126064, 1879130194, 1879134253, 1879142404, 1879142442,
  1879150593, 1879150642, 1879158831, 1879167009, 1879171099, 1879175209, 1879183387, 1879183398, 1879187477, 1879191576,
  1879195666, 1879195706, 1879199765, 1879199776, 1879203855, 1879207965, 1879208035, 1879216143, 1879216154, 1879232532,
  1879244800, 1879248899, 1879253029, 1879257088, 1879257169, 1879261218, 1879265371, 1879269407, 1879273547, 1879281736,
  1879285785, 1879306316, 1879314505, 1879318629, 1879326730, 1879355437, 1879371828, 1879380017, 1879380067, 1879396395,
  1879404571, 1879425062, 1879429151, 1879445529, 1895907411, 1895915600, 1895956545, 1895981112, 1896005679, 1896054813,
  1896063002, 1896071191, 1896095758, 1912684565, 1912692817, 1912717384, 1912725510, 1912733699, 1912741888, 1912750159,
  1912758329, 1912766518, 1912774707, 1912774726, 1912856597, 1912856616, 1912864847, 1912889353, 1912889372, 1912922170,
  1912946737, 1929396236, 1929404425, 1929412614, 1929420803, 1929428992, 1929461845, 1929494581, 1929494601, 1929502770,
  1929535526, 1929543715, 1929560093, 1929560113, 1929568282, 1929592849, 1929609247, 1929617436, 1929625605, 1929642003,
  1929674759, 1929982019, 1946263629, 1946312763, 1946329141, 1946353708, 1946370086, 1946386502, 1946419220, 1946435598,
  1946484770, 1962938398, 1962954776, 1962954827, 1962962965, 1962971205, 1962979394, 1962987583, 1962991712, 1962995721,
  1963003910, 1963012150, 1963020288, 1963028582, 1963040846, 1963053095, 1963053149, 1963061338, 1963069473, 1963077662,
  1963085851, 1963085905, 1963089980, 1963094040, 1963098169, 1963102229, 1963110418, 1963114547, 1963118607, 1963143174,
  1963143228, 1963147303, 1963159552, 1963163681, 1963167795, 1963176066, 1963184173, 1963192362, 1963196495, 1963200551,
  1963212815, 1963241496, 1963298901, 1963331657, 1963339846, 1963348035, 1963393031, 1963413547, 1979883575, 1979899953,
  1979908142, 1979932709, 1979965465, 1979998221, 1996488732, 1996492846, 1996492875, 1996501064, 1996505110, 1996505168,
  1996509224, 1996513299, 1996513357, 1996513390, 1996521579, 1996525602, 1996525631, 1996529677, 1996529735, 1996533791,
  1996546055, 1996546113, 1996550169, 1996550198, 1996554244, 1996554335, 1996558358, 1996562433, 1996562491, 1996566547,
  1996566576, 1996574736, 1996582925, 1996582954, 1996587058, 1996591114, 1996595247, 1996603469, 1996607492, 1996607521,
  1996611625, 1996615681, 1996615710, 1996623899, 1996636192, 1996640277, 1996644381, 1996648466, 1996664844, 1996668948,
  1996668981, 1996673033, 1996677137, 1996681222, 1996685359, 1996689411, 1996693515, 1996705888, 1996742682, 1996746833,
  1996767249, 1996816451, 1996837034, 1996865585, 1996881963, 1996902461, 1996910650, 1996935217, 1996963853, 1996976162,
  1996984351, 2013397064, 2013429820, 2013446198, 2013478954, 2013478974, 2013495332, 2013495352, 2013519899, 2013560864,
  2013626376, 2030047302, 2030055491, 2030063680, 2030071869, 2030080058, 2030104625, 2030121003, 2030125147, 2030137381,
  2030145570, 2030161948, 2030174281, 2030194704, 2030211082, 2030215226, 2030235649, 2030264360, 2030321683, 2030370817,
  2030395461, 2030411839, 2030493729, 2030526485, 2047123467, 2063609873, 2063618062, 2063626251, 2063634440, 2063642751,
  2063650818, 2063659129, 2063663203, 2063695959, 2063712337, 2063716452, 2063732830, 2063741019, 2063753282, 2063806531,
  2063831098, 2063839287, 2063843361, 2063847476, 2063872043, 2063896610, 2063904799, 2063921177, 2063925251, 2063929366,
  2063937555, 2063945744, 2063953933, 2063962122, 2080522310, 2080636956, 2080874497, 2097234015, 2097348661, 2097356850,
  2097381417, 2097397795, 2097430551, 2097455118, 2113929276, 2113937465, 2113953845, 2113970223, 2113978476, 2113986599,
  2113986601, 2114011166, 2114019357, 2114027546, 2114035733, 2114043922, 2114043924, 2114060321, 2114068491, 2114068510,
  2114084869, 2114084888, 2114109455, 2114117644, 2114166823, 2114191411, 2130886717, 2130903095, 2147483718, 2147487758,
  2147504136, 2147524647, 2147549204, 2147557393, 2147557403, 2147581970, 2147598348, 2147606537, 2147606553, 2147623022,
  2147631104, 2147655717, 2147663876, 2147688490, 2147770391, 2147819525, 2164277371, 2164338810, 2164404322, 2164445267,
  2164469834, 2164486212, 2164490285, 2164510779, 2164527157, 2164531230, 2164535346, 2164539419, 2164563986, 2164568102,
  2164609047, 2164617236, 2164625425, 2164666370, 2181046381, 2181226557, 2181242935, 2181251106, 2181259313, 2181308447,
  2181406855, 2197995585, 2198028341, 2198036530, 2198110231, 2198142987, 2214617129, 2214633535, 2214674480, 2214723690,
  2214731803, 2214928393, 2214961171, 2215010367, 2231369753, 2231386131, 2231402509, 2231406638, 2231410698, 2231414827,
  2231414853, 2231431205, 2231435265, 2231439394, 2231443591, 2231447583, 2231447650, 2231455798, 2231455839, 2231463961,
  2231472150, 2231480365, 2231488554, 2231488595, 2231496717, 2231504906, 2231504932, 2231504973, 2231513121, 2231521310,
  2231541859, 2231545877, 2231545918, 2231554066, 2231562255, 2231570444, 2231570485, 2231578633, 2231578674, 2231586822,
  2231603241, 2231607342, 2231611430, 2231619619, 2231635997, 2231640127, 2231656505, 2231676942, 2231685131, 2231689261,
  2231705639, 2231709698, 2231722017, 2231787529, 2248261724, 2248376370, 2264928274, 2264952841, 2264961030, 2265010302,
  2265104453, 2265120831, 2265296917, 2281734164, 2298724399, 2298740777, 2298822667, 2315509828, 2332278833, 2348826664,
  2348834853, 2348941354, 2348949543, 2349178885, 2365616129, 2365943842, 2399162399, 2399166549, 2399178777, 2399178823,
  2399182927, 2399203344, 2399203390, 2399219722, 2399223823, 2399244289, 2399260713, 2399297573, 2399313951, 2399330329,
  2399330431, 2399342603, 2399379463, 2415939605, 2415980571, 2415988739, 2415996949, 2416021516, 2416046083, 2416054272,
  2416087091, 2416119847, 2432725022, 2432733211, 2432741400, 2432774156, 2432790534, 2432798723, 2432806912, 2432979033,
  2449817620, 2466254870, 2466259011, 2466263059, 2466287626, 2466295815, 2466324523, 2466357279, 2466361398, 2466390035,
  2466402343, 2466406413, 2466418721, 2466418798, 2466459666, 2466467855, 2466484233, 2466492422, 2466549822, 2500100137,
  2566922273, 2566955029, 2566971407, 2567057534, 2567082060, 2567204895, 2567229462, 2583699470, 2600468543, 2600501299,
  2600558622, 2601000995, 2684399687, 2684428316, 2684481557, 2684497935, 2701160465, 2701201410, 2701283376, 2701299754,
  2701307970, 2701357077, 2701398022, 2768293931, 2768322617, 2768359478, 2768662566, 2835435534, 2869071887, 2936221732,
  3070517249, 3137413137, 3271708754]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
lemma certificate : labels.all valid = true ∧ labels.IsChain (· < ·) ∧
    ((hits label labels).2 ||| positions (List.range 56) ||| mask 18) %
    (1 <<< 1048576) = (1 <<< 1048576)-1 := by
  decide +kernel

lemma extract {b n size : ℕ} (hn : n < size) (h : b % (1 <<< size) = (1 <<< size)-1) :
    b.testBit n = true := by
  rw [Nat.shiftLeft_eq, one_mul] at h
  have v := congrArg (fun t => Nat.testBit t n) h
  simpa [hn] using v



theorem range_bound (n : ℕ) (lo : 55 < n) (hi : n < 1048576) (hn : ¬4 ∣ n) : 2 ≤ a n := by
  obtain ⟨valids,ordered,c⟩ := certificate
  have good := List.all_eq_true.mp valids
  have hd : labels.Nodup := (List.isChain_iff_pairwise.mp ordered).imp (fun h => ne_of_lt h)
  have h := extract hi c
  simp only [Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with (many | small) | bad
  · obtain ⟨i,hi',j,hj,ne,bi,bj⟩ := double_hit _ _ n hd many
    obtain ⟨u,hu⟩ := translate (good i hi') bi
    obtain ⟨v,hv⟩ := translate (good j hj) bj
    have distinct : assemble i u ≠ assemble j v := fun eq => ne (by simpa only [recover] using congrArg index eq)
    exact (Set.one_lt_ncard (finite_reps n)).mpr ⟨_,hu,_,hv,distinct⟩
  · have : n < 56 := List.mem_range.mp (position_mem small)
    omega
  · exact False.elim (hn (four bad))

theorem squarefree_bound (n : ℕ) (lo : 55 < n) (hi : n < 1048576) (hsq : Squarefree n) : 2 ≤ a n := by
  apply range_bound n lo hi
  exact fun h => (Nat.squarefree_iff_prime_squarefree.mp hsq) 2 Nat.prime_two h
end SunCover
#print axioms SunCover.squarefree_bound


/-!
A bounded conclusion about the full predicate, including arbitrary powers of 4.
The bound constrains the cofactor only. The last theorem below shows what would
still suffice for a full proof. It is conditional.
-/
namespace OMA.R_oeis_a273107_R1
open OMA.S_oeis_a273107

private theorem restricted (n : ℕ) (hn : 0 < n)
    (H : ∃ k m : ℕ, n = 4^k*m ∧ m < 1048576) :
    (n ≠ 1 → n ≠ 5 → 0 < a n) ∧ (a n = 1 →
      n ∈ ({7, 9, 23, 25, 31, 55} : Finset ℕ) ∨
      (∃ k m : ℕ, 1 ≤ k ∧ m ∈ ({1, 5} : Finset ℕ) ∧ n = 2 ^ k * m) ∨
      (∃ k m : ℕ, m ∈ ({3, 13, 21} : Finset ℕ) ∧ n = 2 ^ (2 * k + 1) * m)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h4 : 4 ∣ n
    · obtain ⟨m,rfl⟩ := h4
      by_cases hm : m = 1 ∨ m = 5
      · rcases hm with rfl | rfl
        · exact seeds 4 (by decide)
        · exact seeds 20 (by decide)
      have sub : ∃ k b : ℕ, m = 4^k*b ∧ b < 1048576 := by
        obtain ⟨k,b,eq,hb⟩ := H
        cases k with
        | zero =>
          simp at eq
          exact ⟨0,m,by simp,by omega⟩
        | succ j =>
          rw [pow_succ, mul_comm (4^j), mul_assoc] at eq
          exact ⟨j,b,by omega,hb⟩
      obtain ⟨pos,rare⟩ := ih m (by omega) (by omega) sub
      have hp := pos (by omega) (by omega)
      have hs : a m ≤ a (4*m) := scale 2 m (by decide)
      refine ⟨fun _ _ => hp.trans_le hs, ?_⟩
      intro h
      rcases rare (by omega) with he | ⟨k,u,hk,hu,he⟩ | ⟨k,u,hu,he⟩
      · have := stepFour m he
        omega
      · right; left
        refine ⟨k+2,u,by omega,hu,?_⟩
        rw [he,pow_add]
        ring
      · right; right
        refine ⟨k+1,u,hu,?_⟩
        rw [he,show 2*(k+1)+1 = 2*k+1+2 by omega,pow_add]
        ring
    have hi : n < 1048576 := by
      obtain ⟨k,b,eq,hb⟩ := H
      cases k with
      | zero => simpa [eq] using hb
      | succ j =>
        rw [pow_succ, mul_comm (4^j), mul_assoc] at eq
        exact False.elim (h4 ⟨_,eq⟩)
    by_cases hm : n ∈ ({1, 2, 5, 6, 7, 9, 10, 23, 25, 26, 31, 42, 55, 4, 20} : Finset ℕ)
    · exact seeds n hm
    have two : 2 ≤ a n := by
      by_cases low : n ≤ 55
      · apply small
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        omega
      exact SunCover.range_bound n (by omega) hi h4
    exact ⟨fun _ _ => by omega,fun _ => by omega⟩

theorem through_powers : (∀ n : ℕ, 0 < n → (∃ k m : ℕ, n = 4^k*m ∧ m < 1048576) → ((5 < n → 0 < a n) ∧ (a n = 1 →
      n ∈ ({7, 9, 23, 25, 31, 55} : Finset ℕ) ∨
      (∃ k m : ℕ, 1 ≤ k ∧ m ∈ ({1, 5} : Finset ℕ) ∧ n = 2 ^ k * m) ∨
      (∃ k m : ℕ, m ∈ ({3, 13, 21} : Finset ℕ) ∧ n = 2 ^ (2 * k + 1) * m)))) := by
  intro n hn H
  obtain ⟨pos,rare⟩ := restricted n hn H
  exact ⟨fun _ => pos (by omega) (by omega), rare⟩

def covered (n : ℕ) : Prop :=
  (n.Prime ∧ (n % 24 = 1 ∨ n % 24 = 19)) ∨
  (n % 2 = 1 ∧ ¬ IsSquare n ∧ IsSquare (-2 : ZMod n) ∧ IsSquare (-3 : ZMod n)) ∨
  (¬ n.Prime ∧ n % 2 = 1 ∧ ∃ d : ℕ, (d = 2 ∨ d = 3) ∧ ¬ d ∣ n ∧ IsSquare (-(d : ZMod n)))

theorem covered_bound (n : ℕ) (hn : 2 ≤ n) (hs : Squarefree n) (H : covered n) : 2 ≤ a n := by
  rcases H with ⟨hp,hm⟩ | ⟨odd,ns,r,s⟩ | ⟨hc,odd,d,hd,nd,root⟩
  · exact SunBinary.prime_classes hp hm
  · exact SunBinary.two_roots odd ns r s
  · exact SunBinary.composite hn hs hc odd hd nd root

theorem sufficient
    (A : ∀ n : ℕ, 1048576 ≤ n → Squarefree n → ¬covered n → 2 ≤ a n)
    (B : ∀ p m : ℕ, p.Prime → 7 ≤ p →
      m ∈ ({1, 2, 5, 6, 7, 10, 23, 26, 31, 42, 55} : Finset ℕ) →
      1048576 ≤ p^2*m → 2 ≤ a (p^2*m)) :
    (∀ n : ℕ, 0 < n → ((5 < n → 0 < a n) ∧ (a n = 1 →
      n ∈ ({7, 9, 23, 25, 31, 55} : Finset ℕ) ∨
      (∃ k m : ℕ, 1 ≤ k ∧ m ∈ ({1, 5} : Finset ℕ) ∧ n = 2 ^ k * m) ∨
      (∃ k m : ℕ, m ∈ ({3, 13, 21} : Finset ℕ) ∧ n = 2 ^ (2 * k + 1) * m)))) := by
  apply main
  · intro n lo hs
    by_cases hi : n < 1048576
    · exact SunCover.squarefree_bound n lo hi hs
    by_cases c : covered n
    · exact covered_bound n (by omega) hs c
    exact A n (by omega) hs c
  · intro p m hp hp7 hm
    by_cases big : 1048576 ≤ p^2*m
    · exact B p m hp hp7 hm big
    by_cases h : p = 7 ∧ m = 1
    · rcases h with ⟨rfl,rfl⟩
      exact small 49 (by decide)
    refine SunCover.range_bound _ ?_ (by omega) ?_
    swap
    · have no : ¬2 ∣ p := fun h => by
        have := (Nat.dvd_prime hp).mp h
        omega
      have rem : (p^2) % 4 = 1 := by
        have hh := Nat.mod_lt p (by decide : 0 < 4)
        rw [Nat.pow_mod]
        interval_cases hh' : p % 4 <;> first | decide | omega
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, rem, one_mul]
      omega
    · have pp : 49 ≤ p^2 := by nlinarith
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      by_cases h1 : m = 1
      · subst m
        have : 8 ≤ p := by omega
        nlinarith
      have := Nat.mul_le_mul_left (p^2) (show 2 ≤ m by omega)
      omega
end OMA.R_oeis_a273107_R1
#print axioms OMA.R_oeis_a273107_R1.through_powers
#print axioms OMA.R_oeis_a273107_R1.sufficient
