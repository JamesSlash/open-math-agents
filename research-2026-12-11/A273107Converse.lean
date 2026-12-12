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

-- Converse for the exceptional list, independently of either open estimate.
-- Credit: @JamesSlash
namespace A273107Converse
open OMA.S_oeis_a273107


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


private def witness : ℕ → ℕ × ℕ × ℕ × ℕ
  | 2 => (1, 0, 1, 0)
  | 4 => (1, 1, 1, 1)
  | 6 => (1, 0, 1, 2)
  | 7 => (1, 1, 1, 2)
  | 9 => (2, 0, 2, 1)
  | 10 => (0, 3, 1, 0)
  | 20 => (3, 1, 1, 3)
  | 23 => (2, 1, 3, 3)
  | 25 => (1, 2, 4, 2)
  | 26 => (0, 3, 1, 4)
  | 31 => (3, 3, 3, 2)
  | 42 => (2, 2, 5, 3)
  | 55 => (6, 1, 3, 3)
  | _ => (0,0,0,0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private theorem table : ∀ i j k : Fin 8, 0 < i.val+j.val → 0 < k.val →
    i.val^2+j.val^2+k.val^2 ≤ 55 →
    ∀ s : Fin 176, (8*i.val+12*j.val)^2+(15*k.val)^2 = s.val*s.val →
    ∀ l : Fin 8, let n := i.val^2+j.val^2+k.val^2+l.val^2
      n ∈ ({2, 4, 6, 7, 9, 10, 20, 23, 25, 26, 31, 42, 55} : Finset ℕ) → (i.val,j.val,k.val,l.val) = witness n := by
  decide +kernel

private theorem first (n : ℕ) (hm : n ∈ ({2, 4, 6, 7, 9, 10, 20, 23, 25, 26, 31, 42, 55} : Finset ℕ)) : a n = 1 := by
  have h55 : n ≤ 55 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    omega
  have present : P n (witness n).1 (witness n).2.1 (witness n).2.2.1 (witness n).2.2.2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide,by decide,⟨17,by decide⟩,by decide⟩
    · exact ⟨by decide,by decide,⟨25,by decide⟩,by decide⟩
    · exact ⟨by decide,by decide,⟨17,by decide⟩,by decide⟩
    · exact ⟨by decide,by decide,⟨25,by decide⟩,by decide⟩
    · exact ⟨by decide,by decide,⟨34,by decide⟩,by decide⟩
    · exact ⟨by decide,by decide,⟨39,by decide⟩,by decide⟩
    · exact ⟨by decide,by decide,⟨39,by decide⟩,by decide⟩
    · exact ⟨by decide,by decide,⟨53,by decide⟩,by decide⟩
    · exact ⟨by decide,by decide,⟨68,by decide⟩,by decide⟩
    · exact ⟨by decide,by decide,⟨39,by decide⟩,by decide⟩
    · exact ⟨by decide,by decide,⟨75,by decide⟩,by decide⟩
    · exact ⟨by decide,by decide,⟨85,by decide⟩,by decide⟩
    · exact ⟨by decide,by decide,⟨75,by decide⟩,by decide⟩
  unfold a
  have eq : {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2} = {witness n} := by
    apply Set.Subset.antisymm
    · rintro ⟨x,y,z,w⟩ ht
      change P n x y z w at ht
      obtain ⟨hp,hz,⟨s,hs⟩,he⟩ := ht
      have bound (u : ℕ) (hu : u^2 ≤ n) : u < 8 := by nlinarith
      have hx := bound x (by omega)
      have hy := bound y (by omega)
      have hzz := bound z (by omega)
      have hw := bound w (by omega)
      have hs' : s < 176 := by
        have a := Nat.pow_le_pow_left (show 8*x+12*y ≤ 140 by omega) 2
        have b := Nat.pow_le_pow_left (show 15*z ≤ 105 by omega) 2
        nlinarith
      apply Set.mem_singleton_iff.mpr
      rw [← he] at hm ⊢
      exact table ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hzz⟩ hp hz (by dsimp; omega) ⟨s,hs'⟩ hs ⟨w,hw⟩ hm
    · exact Set.singleton_subset_iff.mpr present
  rw [eq, Set.ncard_singleton]

private theorem parity (x y z w : ℕ) (h : 8 ∣ x^2+y^2+z^2+w^2) :
    2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ w := by
  have oddSq (t : ℕ) : (t^2 % 8 = 0 ∨ t^2 % 8 = 4) ∧ 2 ∣ t ∨ t^2 % 8 = 1 := by
    rw [Nat.pow_mod]
    have hlt := Nat.mod_lt t (by decide : 0 < 8)
    interval_cases h' : t % 8 <;> norm_num <;> omega
  have hx := oddSq x
  have hy := oddSq y
  have hz := oddSq z
  have hw := oddSq w
  omega

theorem evenScale (m : ℕ) (hm : 2 ∣ m) : a (4*m) = a m := by
  refine Nat.le_antisymm ?_ (scale 2 m (by decide))
  have divs (x y z w : ℕ) (ht : P (4*m) x y z w) :
      2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z ∧ 2 ∣ w :=
    parity x y z w (by rw [ht.2.2.2]; omega)
  unfold a
  apply Set.ncard_le_ncard_of_injOn
    (fun t => (t.1/2,t.2.1/2,t.2.2.1/2,t.2.2.2/2)) _ _ (finiteReps _)
  · rintro ⟨x,y,z,w⟩ ht
    change P (4*m) x y z w at ht
    obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩,⟨l,rfl⟩⟩ := divs x y z w ht
    obtain ⟨hp,hz,⟨s,hs⟩,he⟩ := ht
    have hs2 : 2 ∣ s := by
      apply (Nat.prime_two.dvd_mul.mp (show 2 ∣ s*s by rw [← hs]; ring_nf; omega)).elim id id
    obtain ⟨r,rfl⟩ := hs2
    change P m (2*i/2) (2*j/2) (2*k/2) (2*l/2)
    simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    refine ⟨by omega,by omega,⟨r,?_⟩,?_⟩
    · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
      linear_combination hs
    · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
      linear_combination he
  · rintro ⟨x,y,z,w⟩ ht ⟨i,j,k,l⟩ hu he
    obtain ⟨hx,hy,hz,hw⟩ := divs x y z w ht
    obtain ⟨hi,hj,hk,hl⟩ := divs i j k l hu
    simp only [Prod.mk.injEq] at he ⊢
    omega

private theorem propagate (m j : ℕ) (hm : 2 ∣ m) : a (2^(2*j)*m) = a m := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2*(j+1)=2+2*j by omega,pow_add, mul_assoc]
    exact (evenScale _ (dvd_mul_of_dvd_right hm _)).trans ih

theorem converse (n : ℕ) (h :
      n ∈ ({7, 9, 23, 25, 31, 55} : Finset ℕ) ∨
      (∃ k m : ℕ, 1 ≤ k ∧ m ∈ ({1, 5} : Finset ℕ) ∧ n = 2 ^ k * m) ∨
      (∃ k m : ℕ, m ∈ ({3, 13, 21} : Finset ℕ) ∧ n = 2 ^ (2 * k + 1) * m)) :
    a n = 1 := by
  rcases h with h | ⟨k,m,hk,hm,rfl⟩ | ⟨k,m,hm,rfl⟩
  · apply first
    simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
    omega
  · have hsplit : k = 2*((k-1)/2)+1 ∨ k = 2*((k-2)/2)+2 := by omega
    rcases hsplit with he | he
    · conv_lhs => rw [he,pow_add,mul_assoc,propagate _ _ (by refine ⟨m,?_⟩; ring)]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      apply first
      rcases hm with rfl|rfl <;> decide
    · conv_lhs => rw [he,pow_add,mul_assoc,propagate _ _ (by refine ⟨2*m,?_⟩; ring)]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      apply first
      rcases hm with rfl|rfl <;> decide
  · rw [pow_add,mul_assoc,propagate _ _ (by refine ⟨m,?_⟩; ring)]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    apply first
    rcases hm with rfl|rfl|rfl <;> decide

end A273107Converse
#print axioms A273107Converse.converse
