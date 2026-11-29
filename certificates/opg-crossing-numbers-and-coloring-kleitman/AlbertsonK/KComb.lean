/-
# Kleitman's theorem for K_{5,n}: the combinatorial core

Abstract data `KD α` of a good drawing of K_{5,n} with white vertices in `α`: a rotation index
`π u : Fin 24` per white vertex and the number `y u v` of crossings between the stars of
`u` and `v`, with the consequences of the K_{2,3} parity law (`ge`, `par`) and the infeasibility
of the K_{5,6} core configuration (`core`). We prove `2·Z(5,|A|) ≤ T A` (`T A = 2 cr`), following
Kleitman (1970): antipodal pairs, averaging, parity, and the deficit argument (cf. Prop. 6 of
Cesar–Medina–Salazar, arXiv:1210.1988).
-/
import AlbertsonK.KTab2

open Finset AlbertsonK.KTab

namespace AlbertsonK

def Z5k (t : ℕ) : ℕ := 4 * (t / 2) * ((t - 1) / 2)

structure KD (α : Type*) where
  π : α → Fin 24
  y : α → α → ℕ
  symm : ∀ u v, y u v = y v u
  ge : ∀ u v, u ≠ v → Dt (π u) (π v) ≤ y u v
  par : ∀ u v, u ≠ v → y u v % 2 = Dt (π u) (π v) % 2
  core : ∀ f : Fin 6 → α, Function.Injective f →
    (∀ a b : Fin 6, a < 5 → b < 5 → a ≠ b → y (f a) (f b) = 2) →
    (∀ a : Fin 6, a < 5 → y (f a) (f 5) = 1) → False

namespace KD

variable {α : Type*} [DecidableEq α] (K : KD α)

def cr (A : Finset α) (v : α) : ℕ := ∑ u ∈ A.erase v, K.y u v

def T (A : Finset α) : ℕ := ∑ v ∈ A, K.cr A v

lemma cr_erase {A : Finset α} {u v : α} (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v) :
    K.cr A u = K.cr (A.erase v) u + K.y v u := by
  unfold cr
  have hv' : v ∈ A.erase u := mem_erase.2 ⟨huv.symm, hv⟩
  rw [← add_sum_erase _ _ hv', add_comm, erase_right_comm]

lemma T_erase {A : Finset α} {v : α} (hv : v ∈ A) :
    K.T A = K.T (A.erase v) + 2 * K.cr A v := by
  unfold T
  rw [← add_sum_erase _ _ hv]
  have : ∑ u ∈ A.erase v, K.cr A u = ∑ u ∈ A.erase v, (K.cr (A.erase v) u + K.y v u) := by
    refine sum_congr rfl fun u hu => ?_
    obtain ⟨h1, h2⟩ := mem_erase.1 hu
    exact K.cr_erase h2 hv h1
  rw [this, sum_add_distrib]
  have h2 : ∑ u ∈ A.erase v, K.y v u = K.cr A v := by
    unfold cr; exact sum_congr rfl fun u _ => K.symm v u
  rw [h2]; ring

lemma sum_T_erase (A : Finset α) :
    ∑ v ∈ A, K.T (A.erase v) + 2 * K.T A = A.card * K.T A := by
  have : ∑ v ∈ A, (K.T (A.erase v) + 2 * K.cr A v) = ∑ v ∈ A, K.T A :=
    sum_congr rfl fun v hv => (K.T_erase hv).symm
  rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at this
  exact this

lemma card_erase2 {A : Finset α} {u v : α} (hu : u ∈ A) (hv : v ∈ A) (h : u ≠ v) :
    ((A.erase u).erase v).card = A.card - 2 := by
  rw [card_erase_of_mem (mem_erase.2 ⟨h.symm, hv⟩), card_erase_of_mem hu]; omega

/-- Equality case of a bounded sum. -/
lemma eq_of_sum {s : Finset α} (f : α → ℕ) (c : ℕ) (hle : ∀ x ∈ s, f x ≤ c)
    (hs : ∑ x ∈ s, f x = s.card * c) : ∀ x ∈ s, f x = c := by
  by_contra hne
  push_neg at hne
  obtain ⟨x, hx, hxc⟩ := hne
  have hlt : f x < c := lt_of_le_of_ne (hle x hx) hxc
  have : ∑ y ∈ s, f y < ∑ _y ∈ s, c := sum_lt_sum hle ⟨x, hx, hlt⟩
  rw [sum_const, smul_eq_mul] at this; omega

/-- A symmetric double sum (over ordered distinct pairs) is even. -/
lemma dsum_even (g : α → α → ℤ) (hg : ∀ u v, g u v = g v u) (A : Finset α) :
    Even (∑ v ∈ A, ∑ u ∈ A.erase v, g u v) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert w A hw ih =>
    rw [sum_insert hw, erase_insert hw]
    have : ∑ v ∈ A, ∑ u ∈ (insert w A).erase v, g u v =
        ∑ v ∈ A, ∑ u ∈ A.erase v, g u v + ∑ v ∈ A, g w v := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun v hv => ?_
      have hvw : v ≠ w := fun h => hw (h ▸ hv)
      rw [erase_insert_of_ne hvw.symm, sum_insert (fun h => hw (mem_of_mem_erase h)), add_comm]
    rw [this]
    have h2 : ∑ u ∈ A, g u w = ∑ v ∈ A, g w v := sum_congr rfl fun u _ => hg u w
    rw [h2]
    obtain ⟨m, hm⟩ := ih
    exact ⟨m + ∑ v ∈ A, g w v, by rw [hm]; ring⟩

/-- `T A ≡ 0 (mod 4)` when `|A|` is odd. -/
lemma T_mod4 (A : Finset α) (hA : Odd A.card) : 4 ∣ K.T A := by
  let s : α → ℤ := fun u => if sg (K.π u) then 1 else 0
  have hy : ∀ u v, u ≠ v → Even ((K.y u v : ℤ) - (s u + s v)) := by
    intro u v huv
    have h1 := K.par u v huv
    have h2 := Dt_par (K.π u) (K.π v)
    rw [h2] at h1
    simp only [s]
    rw [Int.even_iff]
    split_ifs at h1 ⊢ <;> simp_all <;> omega
  have hsplit : (K.T A : ℤ) = ∑ v ∈ A, ∑ u ∈ A.erase v, (s u + s v) +
      ∑ v ∈ A, ∑ u ∈ A.erase v, ((K.y u v : ℤ) - (s u + s v)) := by
    rw [← sum_add_distrib]; unfold T cr; push_cast
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_add_distrib]; exact sum_congr rfl fun u _ => by ring
  -- second part: 2 * even
  let m : α → α → ℤ := fun u v => if u = v then 0 else ((K.y u v : ℤ) - (s u + s v)) / 2
  have hm : ∀ v ∈ A, ∀ u ∈ A.erase v, (K.y u v : ℤ) - (s u + s v) = 2 * m u v := by
    intro v _ u hu
    have huv : u ≠ v := (mem_erase.1 hu).1
    simp only [m, if_neg huv]
    obtain ⟨c, hc⟩ := hy u v huv
    omega
  have hmsym : ∀ u v, m u v = m v u := by
    intro u v
    simp only [m]
    by_cases h : u = v
    · simp [h]
    · rw [if_neg h, if_neg (Ne.symm h), K.symm u v]; ring_nf
  have hpart2 : ∑ v ∈ A, ∑ u ∈ A.erase v, ((K.y u v : ℤ) - (s u + s v)) =
      2 * ∑ v ∈ A, ∑ u ∈ A.erase v, m u v := by
    rw [mul_sum]; refine sum_congr rfl fun v hv => ?_
    rw [mul_sum]; exact sum_congr rfl fun u hu => hm v hv u hu
  obtain ⟨e2, he2⟩ := dsum_even m hmsym A
  -- first part: 2 (|A|-1) Σ s
  have hpart1 : ∑ v ∈ A, ∑ u ∈ A.erase v, (s u + s v) = 2 * ((A.card - 1 : ℕ) : ℤ) * ∑ v ∈ A, s v := by
    have hc : ∀ v ∈ A, ∑ u ∈ A.erase v, (s u + s v) =
        (∑ u ∈ A, s u - s v) + ((A.card - 1 : ℕ) : ℤ) * s v := by
      intro v hv
      rw [sum_add_distrib, sum_const, card_erase_of_mem hv, nsmul_eq_mul, ← sum_erase_add _ _ hv]
      ring
    rw [sum_congr rfl hc, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    have h1 : 1 ≤ A.card := by obtain ⟨k, hk⟩ := hA; omega
    push_cast [h1]; ring
  obtain ⟨k, hk⟩ := hA
  have hc1 : ((A.card - 1 : ℕ) : ℤ) = 2 * k := by rw [hk]; push_cast; ring
  have : (K.T A : ℤ) = 4 * (k * ∑ v ∈ A, s v + e2) := by
    rw [hsplit, hpart1, hpart2, he2, hc1]; ring
  exact_mod_cast (show (4 : ℤ) ∣ K.T A from ⟨_, this⟩)

end KD

end AlbertsonK
