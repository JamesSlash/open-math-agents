/-
# Kleitman's theorem for K_{5,n}: the induction (abstract data)
-/
import AlbertsonK.KComb

open Finset AlbertsonK.KTab

namespace AlbertsonK.KD

variable {α : Type*} [DecidableEq α] (K : KD α)

lemma Z5k_even (k : ℕ) : Z5k (2 * k) = 4 * k * (k - 1) := by
  unfold Z5k; rw [show 2 * k / 2 = k by omega, show (2 * k - 1) / 2 = k - 1 by omega]

lemma Z5k_odd (k : ℕ) : Z5k (2 * k + 1) = 4 * k * k := by
  unfold Z5k; rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 - 1) / 2 = k by omega]

lemma cr_le_of {A : Finset α} {v : α} (hv : v ∈ A) {c : ℕ} (h : c ≤ K.T (A.erase v)) :
    2 * K.cr A v ≤ K.T A - c := by
  have := K.T_erase hv; omega

lemma y_pos_dt {u v : α} (huv : u ≠ v) (h : K.y u v = 1) : Dt (K.π u) (K.π v) = 1 := by
  have h1 := K.ge u v huv; have h2 := K.par u v huv; omega

lemma y_two_dt {u v : α} (huv : u ≠ v) (h : K.y u v = 2) :
    Dt (K.π u) (K.π v) ≤ 2 ∧ Dt (K.π u) (K.π v) % 2 = 0 := by
  have h1 := K.ge u v huv; have h2 := K.par u v huv; omega

/-- The odd step, assuming the bound for smaller sets. -/
lemma odd_step (k : ℕ) (hk : 1 ≤ k) (A : Finset α) (hA : A.card = 2 * k + 1)
    (ih : ∀ B : Finset α, B.card < A.card → 2 * Z5k B.card ≤ K.T B) :
    8 * k * k ≤ K.T A := by
  have ihB : ∀ B : Finset α, B.card = 2 * k → 8 * k * (k - 1) ≤ K.T B := by
    intro B hB; have := ih B (by omega); rw [hB, Z5k_even] at this; linarith
  have ihC : ∀ B : Finset α, B.card = 2 * k - 1 → 8 * (k - 1) * (k - 1) ≤ K.T B := by
    intro B hB
    have := ih B (by omega)
    rw [hB, show 2 * k - 1 = 2 * (k - 1) + 1 by omega, Z5k_odd] at this; linarith
  by_cases hanti : ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ K.y u v = 0
  · obtain ⟨u, hu, v, hv, huv, h0⟩ := hanti
    set B := (A.erase u).erase v with hBdef
    have hB : B.card = 2 * k - 1 := by rw [KD.card_erase2 hu hv huv, hA]; omega
    have hvu : v ∈ A.erase u := mem_erase.2 ⟨huv.symm, hv⟩
    have e1 := K.T_erase hu
    have e2 := K.T_erase hvu
    rw [← hBdef] at e2
    have e3 : K.cr A u = K.y v u + ∑ w ∈ B, K.y w u := by
      unfold cr; rw [← add_sum_erase _ _ hvu]
    have e4 : K.cr (A.erase u) v = ∑ w ∈ B, K.y w v := rfl
    have hw : ∀ w ∈ B, 4 ≤ K.y w u + K.y w v := by
      intro w hwB
      have hwv : w ≠ v := (mem_erase.1 hwB).1
      have hwu : w ≠ u := (mem_erase.1 (mem_of_mem_erase hwB)).1
      have hd : Dt (K.π u) (K.π v) = 0 := by have := K.ge u v huv; omega
      have := Dt_anti _ _ (K.π w) hd
      rw [Dt_symm (K.π u), Dt_symm (K.π v)] at this
      have := K.ge w u hwu; have := K.ge w v hwv; omega
    have hsum : 4 * B.card ≤ ∑ w ∈ B, (K.y w u + K.y w v) := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]; exact sum_le_sum hw
    rw [sum_add_distrib] at hsum
    have := ihC B hB
    rw [hB] at hsum
    have hk2 : 8 * k * k = 8 * (k - 1) * (k - 1) + 8 * (2 * k - 1) := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, Nat.add_sub_cancel]; ring
    omega
  push_neg at hanti
  have hpos : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → 1 ≤ K.y u v := by
    intro u hu v hv huv; have := hanti u hu v hv huv; omega
  have h4 : 4 ∣ K.T A := K.T_mod4 A ⟨k, hA⟩
  have havg := K.sum_T_erase A
  have hsumge : (2 * k + 1) * (8 * k * (k - 1)) ≤ ∑ v ∈ A, K.T (A.erase v) := by
    rw [← hA, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun v hv => ihB _ (by rw [card_erase_of_mem hv, hA]; omega)
  rw [hA] at havg
  -- k = 1
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · have hk1 : k = 1 := by omega
    subst hk1
    have hcr : ∀ v ∈ A, 2 ≤ K.cr A v := by
      intro v hv
      have hc : (A.erase v).card = 2 := by rw [card_erase_of_mem hv, hA]
      obtain ⟨a, b, hab, he⟩ := card_eq_two.1 hc
      have ha : a ∈ A.erase v := by rw [he]; simp
      have hb : b ∈ A.erase v := by rw [he]; simp
      unfold cr; rw [he, sum_pair hab]
      have := hpos a (mem_of_mem_erase ha) v hv (mem_erase.1 ha).1
      have := hpos b (mem_of_mem_erase hb) v hv (mem_erase.1 hb).1
      omega
    have : 2 * A.card ≤ K.T A := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]; exact sum_le_sum hcr
    rw [hA] at this; omega
  -- k ≥ 2: T ≥ 8k² - 4
  obtain ⟨m, hm⟩ := h4
  have hTge : 8 * k * k - 4 ≤ K.T A := by
    by_contra hlt
    push_neg at hlt
    have hm' : m + 2 ≤ 2 * k * k := by
      have : 8 * k * k = 4 * (2 * k * k) := by ring
      rw [hm] at hlt; omega
    have h1 : (2 * k - 1) * K.T A = ∑ v ∈ A, K.T (A.erase v) := by
      have : (2 * k + 1) * K.T A = (2 * k - 1) * K.T A + 2 * K.T A := by
        rw [← add_mul]; congr 1; omega
      omega
    have h2 : (2 * k + 1) * (8 * k * (k - 1)) ≤ (2 * k - 1) * (4 * m) := by
      rw [← hm, h1]; exact hsumge
    have h3 : (2 * k - 1) * (4 * (m + 2)) ≤ (2 * k - 1) * (4 * (2 * k * k)) :=
      Nat.mul_le_mul_left _ (by omega)
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    rw [show 2 * (j + 2) - 1 = 2 * j + 3 by omega] at h2 h3
    rw [show j + 2 - 1 = j + 1 by omega] at h2
    nlinarith
  rcases Nat.lt_or_ge (K.T A) (8 * k * k) with hlt | hge
  swap; · exact hge
  exfalso
  have hT : K.T A = 8 * k * k - 4 := by
    have : 8 * k * k = 4 * (2 * k * k) := by ring
    omega
  -- polynomial identities (k ≥ 2)
  have q0 : 8 * k * k = 8 * (k * k) := by ring
  have q1 : 2 * k * (4 * k - 2) + 4 * k = 8 * (k * k) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [show 4 * (j + 1) - 2 = 4 * j + 2 by omega]; ring
  have q2 : (2 * k + 1) * (4 * k - 2) + 2 = 8 * (k * k) := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [show 4 * (j + 1) - 2 = 4 * j + 2 by omega]; ring
  have q3 : (2 * k - 1) * (4 * k - 2) + 8 * k = 8 * (k * k) + 2 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [show 4 * (j + 1) - 2 = 4 * j + 2 by omega, show 2 * (j + 1) - 1 = 2 * j + 1 by omega]; ring
  -- vertex bounds
  have hcrle : ∀ v ∈ A, K.cr A v ≤ 4 * k - 2 := by
    intro v hv
    have := K.T_erase hv
    have := ihB (A.erase v) (by rw [card_erase_of_mem hv, hA]; omega)
    have hkk : 8 * k * k - 4 - 8 * k * (k - 1) = 8 * k - 4 := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      simp [Nat.mul_succ, Nat.succ_mul, Nat.mul_add, Nat.add_mul]; omega
    omega
  -- full vertices
  have hfull : ∀ v ∈ A, K.cr A v = 4 * k - 2 → ∀ u ∈ A, u ≠ v →
      K.cr A u = 4 * k - 4 + K.y v u := by
    intro v hv hcv u hu huv
    set A' := A.erase v with hA'd
    have hA' : A'.card = 2 * k := by rw [card_erase_of_mem hv, hA]; omega
    have hTA' : K.T A' = 8 * k * (k - 1) := by
      have := K.T_erase hv
      rw [← hA'd] at this
      have := ihB A' hA'
      have hkk : 8 * k * k - 4 - 2 * (4 * k - 2) = 8 * k * (k - 1) := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
        simp [Nat.mul_succ, Nat.succ_mul, Nat.mul_add, Nat.add_mul]; omega
      omega
    have hle : ∀ w ∈ A', K.cr A' w ≤ 4 * (k - 1) := by
      intro w hw
      have := K.T_erase hw
      have := ihC (A'.erase w) (by rw [card_erase_of_mem hw, hA'])
      have hkk : 8 * k * (k - 1) - 8 * (k - 1) * (k - 1) = 2 * (4 * (k - 1)) := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
        simp [Nat.mul_succ, Nat.succ_mul, Nat.mul_add, Nat.add_mul]; omega
      omega
    have heq := KD.eq_of_sum (s := A') (K.cr A') (4 * (k - 1)) hle (by
      rw [show K.T A' = ∑ w ∈ A', K.cr A' w from rfl] at hTA'; rw [hTA', hA']
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel]; ring)
    have hu' : u ∈ A' := mem_erase.2 ⟨huv, hu⟩
    rw [K.cr_erase hu hv huv, heq u hu']; omega
  -- find the deficient vertices
  have hTsum : ∑ v ∈ A, K.cr A v = 8 * k * k - 4 := hT
  obtain ⟨x1, hx1, hx1lt⟩ : ∃ x ∈ A, K.cr A x < 4 * k - 2 := by
    by_contra hno; push_neg at hno
    have : ∀ v ∈ A, K.cr A v = 4 * k - 2 := fun v hv => le_antisymm (hcrle v hv) (hno v hv)
    rw [sum_congr rfl this, sum_const, smul_eq_mul, hA] at hTsum
    omega
  have hrest1 : ∑ v ∈ A.erase x1, K.cr A v = 8 * k * k - 4 - K.cr A x1 := by
    rw [← hTsum, ← add_sum_erase _ _ hx1]; omega
  have hcard1 : (A.erase x1).card = 2 * k := by rw [card_erase_of_mem hx1, hA]; omega
  have hsum1le : ∑ v ∈ A.erase x1, K.cr A v ≤ 2 * k * (4 * k - 2) := by
    rw [← hcard1, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun v hv => hcrle v (mem_of_mem_erase hv)
  have hx1ge : 4 * k - 4 ≤ K.cr A x1 := by
    omega
  rcases Nat.lt_or_ge (K.cr A x1) (4 * k - 3) with hc1 | hc1
  · -- deficit 2 at x1: all others full, contradiction with no antipodal pair
    have hall : ∀ v ∈ A.erase x1, K.cr A v = 4 * k - 2 := by
      apply KD.eq_of_sum (K.cr A) (4 * k - 2) (fun v hv => hcrle v (mem_of_mem_erase hv))
      rw [hrest1, hcard1]
      omega
    obtain ⟨v, hv⟩ : (A.erase x1).Nonempty := by rw [← card_pos, hcard1]; omega
    have hvx : v ≠ x1 := (mem_erase.1 hv).1
    have := hfull v (mem_of_mem_erase hv) (hall v hv) x1 hx1 hvx.symm
    have := hpos v (mem_of_mem_erase hv) x1 hx1 hvx
    omega
  -- deficit 1 at x1
  have hc1' : K.cr A x1 = 4 * k - 3 := by omega
  obtain ⟨x2, hx2, hx2lt⟩ : ∃ x ∈ A.erase x1, K.cr A x < 4 * k - 2 := by
    by_contra hno; push_neg at hno
    have : ∀ v ∈ A.erase x1, K.cr A v = 4 * k - 2 :=
      fun v hv => le_antisymm (hcrle v (mem_of_mem_erase hv)) (hno v hv)
    rw [sum_congr rfl this, sum_const, smul_eq_mul, hcard1, hc1'] at hrest1
    omega
  have hx21 : x2 ≠ x1 := (mem_erase.1 hx2).1
  have hx2A : x2 ∈ A := mem_of_mem_erase hx2
  set F := (A.erase x1).erase x2 with hFdef
  have hcardF : F.card = 2 * k - 1 := by rw [card_erase_of_mem hx2, hcard1]
  have hrest2 : ∑ v ∈ F, K.cr A v = 8 * k * k - 4 - K.cr A x1 - K.cr A x2 := by
    rw [hFdef]; have := add_sum_erase _ (K.cr A) hx2; omega
  have hsum2le : ∑ v ∈ F, K.cr A v ≤ (2 * k - 1) * (4 * k - 2) := by
    rw [← hcardF, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun v hv => hcrle v (mem_of_mem_erase (mem_of_mem_erase hv))
  have hc2' : K.cr A x2 = 4 * k - 3 := by
    omega
  have hFfull : ∀ v ∈ F, K.cr A v = 4 * k - 2 := by
    apply KD.eq_of_sum (K.cr A) (4 * k - 2)
      (fun v hv => hcrle v (mem_of_mem_erase (mem_of_mem_erase hv)))
    rw [hrest2, hcardF, hc1', hc2']
    omega
  have memF : ∀ v ∈ F, v ∈ A ∧ v ≠ x1 ∧ v ≠ x2 := fun v hv =>
    ⟨mem_of_mem_erase (mem_of_mem_erase hv), (mem_erase.1 (mem_of_mem_erase hv)).1,
      (mem_erase.1 hv).1⟩
  have hyx1 : ∀ v ∈ F, K.y v x1 = 1 := by
    intro v hv; obtain ⟨hvA, h1, _⟩ := memF v hv
    have := hfull v hvA (hFfull v hv) x1 hx1 h1.symm; omega
  have hyx2 : ∀ v ∈ F, K.y v x2 = 1 := by
    intro v hv; obtain ⟨hvA, _, h2⟩ := memF v hv
    have := hfull v hvA (hFfull v hv) x2 hx2A h2.symm; omega
  have hyFF : ∀ v ∈ F, ∀ w ∈ F, v ≠ w → K.y v w = 2 := by
    intro v hv w hw hvw
    have := hfull v (memF v hv).1 (hFfull v hv) w (memF w hw).1 hvw.symm
    rw [hFfull w hw] at this; omega
  have hy12 : K.y x2 x1 = 2 * k - 2 := by
    have e : K.cr A x1 = K.y x2 x1 + ∑ w ∈ F, K.y w x1 := by
      unfold cr; rw [← add_sum_erase _ _ hx2]
    rw [sum_congr rfl hyx1, sum_const, smul_eq_mul, hcardF, hc1'] at e
    omega
  -- rotations
  have hdt1 : ∀ v ∈ F, Dt (K.π x1) (K.π v) = 1 := fun v hv => by
    rw [Dt_symm]; exact K.y_pos_dt (memF v hv).2.1 (hyx1 v hv)
  have hinj : Set.InjOn K.π F := by
    intro v hv w hw hvw
    by_contra hne
    have := (K.y_two_dt hne (hyFF v hv w hw hne)).1
    rw [hvw, Dt_self] at this; omega
  have hk3 : 2 * k - 1 ≤ 5 := by
    rw [← hcardF, ← N1_len (K.π x1)]
    rw [← card_image_of_injOn hinj, ← List.toFinset_card_of_nodup (N1_nodup _)]
    apply card_le_card
    intro r hr
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hr
    rw [List.mem_toFinset]; exact mem_N1 (hdt1 v hv)
  rcases Nat.lt_or_ge k 3 with hk | hk
  · -- k = 2
    have hk2' : k = 2 := by omega
    subst hk2'
    obtain ⟨a, b, c, hab, hac, hbc, hF⟩ := card_eq_three.1 hcardF
    have ha : a ∈ F := by rw [hF]; simp
    have hb : b ∈ F := by rw [hF]; simp
    have hc : c ∈ F := by rw [hF]; simp
    have h12 := K.y_two_dt hx21 (by rw [hy12])
    rw [Dt_symm] at h12
    have h2v : ∀ v ∈ F, Dt (K.π x2) (K.π v) = 1 := fun v hv => by
      rw [Dt_symm]; exact K.y_pos_dt (memF v hv).2.2 (hyx2 v hv)
    exact k2 (K.π x1) (K.π x2) (K.π a) (K.π b) (K.π c) h12.1 h12.2
      (hdt1 a ha) (hdt1 b hb) (hdt1 c hc) (h2v a ha) (h2v b hb) (h2v c hc)
      (K.y_two_dt hab (hyFF a ha b hb hab)).1 (K.y_two_dt hab (hyFF a ha b hb hab)).2
      (K.y_two_dt hac (hyFF a ha c hc hac)).1 (K.y_two_dt hac (hyFF a ha c hc hac)).2
      (K.y_two_dt hbc (hyFF b hb c hc hbc)).1 (K.y_two_dt hbc (hyFF b hb c hc hbc)).2
  · -- k = 3: the K_{5,6} core
    have hk3' : k = 3 := by omega
    subst hk3'
    have hF5 : F.card = 5 := hcardF
    let e := F.equivFin
    let f : Fin 6 → α := fun i => if h : (i : ℕ) < 5 then (e.symm ⟨i, by rw [hF5]; exact h⟩ : α) else x1
    have hfF : ∀ i : Fin 6, (i : ℕ) < 5 → f i ∈ F := by
      intro i hi; simp only [f, dif_pos hi]; exact (e.symm _).2
    have hf5 : f 5 = x1 := by simp [f]
    apply K.core f
    · intro i j hij
      by_cases hi : (i : ℕ) < 5 <;> by_cases hj : (j : ℕ) < 5
      · simp only [f, dif_pos hi, dif_pos hj] at hij
        have := e.symm.injective (Subtype.ext hij)
        exact Fin.ext (by simpa using congrArg Fin.val this)
      · exfalso; have h1 := hfF i hi
        have h2 : f j = x1 := by simp only [f, dif_neg hj]
        rw [hij, h2] at h1; exact (memF _ h1).2.1 rfl
      · exfalso; have h1 := hfF j hj
        have h2 : f i = x1 := by simp only [f, dif_neg hi]
        rw [← hij, h2] at h1; exact (memF _ h1).2.1 rfl
      · exact Fin.ext (by omega)
    · intro a b ha hb hab
      replace ha : (a : ℕ) < 5 := by simpa [Fin.lt_iff_val_lt_val] using ha
      replace hb : (b : ℕ) < 5 := by simpa [Fin.lt_iff_val_lt_val] using hb
      apply hyFF _ (hfF a ha) _ (hfF b hb)
      intro h
      simp only [f] at h; rw [dif_pos ha, dif_pos hb] at h
      have := e.symm.injective (Subtype.ext h)
      exact hab (Fin.ext (by simpa using congrArg Fin.val this))
    · intro a ha
      replace ha : (a : ℕ) < 5 := by simpa [Fin.lt_iff_val_lt_val] using ha
      rw [hf5]; exact hyx1 _ (hfF a ha)

/-- **Kleitman's bound for the abstract data.** -/
theorem bound : ∀ A : Finset α, 2 * Z5k A.card ≤ K.T A := by
  intro A
  induction h : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    have ih' : ∀ B : Finset α, B.card < A.card → 2 * Z5k B.card ≤ K.T B :=
      fun B hB => ih _ (h ▸ hB) B rfl
    obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' n
    · -- even
      subst hk
      rw [Z5k_even]
      rcases Nat.lt_or_ge k 2 with hk2 | hk2
      · interval_cases k <;> simp
      have havg := K.sum_T_erase A
      have hsumge : (2 * k) * (8 * (k - 1) * (k - 1)) ≤ ∑ v ∈ A, K.T (A.erase v) := by
        rw [← h, ← smul_eq_mul, ← sum_const]
        refine sum_le_sum fun v hv => ?_
        have := ih' (A.erase v) (by rw [card_erase_of_mem hv]; omega)
        rw [card_erase_of_mem hv, h, show 2 * k - 1 = 2 * (k - 1) + 1 by omega, Z5k_odd] at this
        linarith
      rw [h] at havg
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      rw [show j + 2 - 1 = j + 1 by omega] at hsumge ⊢
      have hS : ∑ v ∈ A, K.T (A.erase v) = 2 * (j + 1) * K.T A := by
        have : 2 * (j + 2) * K.T A = 2 * (j + 1) * K.T A + 2 * K.T A := by ring
        omega
      have : 2 * (j + 1) * (8 * (j + 2) * (j + 1)) ≤ 2 * (j + 1) * K.T A := by
        rw [← hS]; nlinarith
      have := Nat.le_of_mul_le_mul_left this (by omega)
      linarith
    · subst hk
      rw [Z5k_odd]
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · subst hk0; simp
      have := K.odd_step k hk0 A h ih'
      linarith

end AlbertsonK.KD

#print axioms AlbertsonK.KD.bound
