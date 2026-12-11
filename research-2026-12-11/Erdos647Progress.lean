import Mathlib

/-!
# Erdős 647. What is left after testing every power of a fixed set of primes?

Write n = t M^a, with n ≤ (2^(r-1))^a. Once a ≥ r² 2^r, every
violation at m = n-k has k < 2^a. Write g = gcd(m,M^a) and u = m/g.
Then g divides k, u is coprime to M, and u has to be composite.
Even counting all divisors of m supported on the primes of M and
their complementary partners can never witness a violation here.
This is a necessary condition, not a proof that an endpoint exists.
-/

open Finset

namespace Erdos647Progress

private lemma expBound (r a : ℕ) (hr : 0 < r) :
    (a + 1) ^ r ≤ r ^ r * 2 ^ a := by
  have h : a + 1 ≤ r * 2 ^ (a / r) := by
    have hq := Nat.div_add_mod a r
    have hm := Nat.mod_lt a hr
    have h2 : a / r + 1 ≤ 2 ^ (a / r) := Nat.lt_two_pow_self
    refine le_trans ?_ (Nat.mul_le_mul_left r h2)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  refine (Nat.pow_le_pow_left h r).trans ?_
  rw [mul_pow, ← pow_mul, Nat.mul_comm (a / r) r]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le a r))

/-- A uniform divisor bound for any positive integral exponent. -/
theorem divisorPower (r m : ℕ) (hr : 0 < r) (hm : 0 < m) :
    m.divisors.card ^ r ≤ (r ^ r) ^ (2 ^ r) * m := by
  let c := fun p : ℕ => if p < 2 ^ r then r ^ r else 1
  have localBound (p : ℕ) (hp : p ∈ m.primeFactors) (b : ℕ) :
      (b+1) ^ r ≤ c p * p ^ b := by
    by_cases h : p < 2 ^ r
    · rw [show c p = r ^ r from if_pos h]
      exact (expBound r b hr).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le b))
    · rw [show c p = 1 from if_neg h, one_mul]
      have h2 : b + 1 ≤ 2 ^ b := Nat.lt_two_pow_self
      refine (Nat.pow_le_pow_left h2 r).trans ?_
      rw [← pow_mul, Nat.mul_comm b r, pow_mul]
      exact Nat.pow_le_pow_left (le_of_not_gt h) b
  have hprod : (∏ p ∈ m.primeFactors, c p) ≤ (r ^ r) ^ (2 ^ r) := by
    have hc : (m.primeFactors.filter (· < 2 ^ r)).card ≤ 2 ^ r := by
      simpa using card_le_card (show m.primeFactors.filter (· < 2 ^ r) ⊆ range (2 ^ r) from
        fun _ hx => mem_range.mpr (mem_filter.mp hx).2)
    unfold c
    rw [prod_ite]
    simpa using Nat.pow_le_pow_right (pow_pos hr r) hc
  have h := prod_le_prod' (s := m.primeFactors)
    (fun p hp => localBound p hp (m.factorization p))
  rw [prod_pow, prod_mul_distrib, ← Nat.card_divisors hm.ne',
    ← Nat.prod_primeFactors_pow_factorization hm.ne'] at h
  exact h.trans (Nat.mul_le_mul_right _ hprod)

/-- A cutoff below which the valuations of the small primes cannot change. -/
theorem smallShift {r a n k : ℕ} (hr : 0 < r) (ha : r * r * 2 ^ r ≤ a)
    (hn : n ≤ (2 ^ (r-1)) ^ a) (hk : k < n) (bad : k+2 < (n-k).divisors.card) :
    k < 2 ^ a := by
  have bound : (r ^ r) ^ (2 ^ r) ≤ 2 ^ a := by
    have h : r ≤ 2 ^ r := Nat.lt_two_pow_self.le
    calc
      _ ≤ ((2 ^ r) ^ r) ^ (2 ^ r) :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left h r) _
      _ = 2 ^ (r * r * 2 ^ r) := by rw [pow_mul 2 (r * r), pow_mul]
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
  have ht : (n-k).divisors.card ≤ 2 ^ a := by
    apply (Nat.pow_le_pow_iff_left hr.ne').mp
    calc
      _ ≤ _ := divisorPower r (n-k) hr (by omega)
      _ ≤ 2 ^ a * (2 ^ (r-1)) ^ a := Nat.mul_le_mul bound ((Nat.sub_le n k).trans hn)
      _ = (2 ^ a) ^ r := by
        rw [← mul_pow, ← pow_succ', Nat.sub_add_cancel hr, ← pow_mul, Nat.mul_comm r a, pow_mul]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/LonelyRunnerConjecture.lonely_runner_conjecture.variants.tao_2017.R1.H1.R1.H2.R1.H2.lean#L22-L37 (via LTS Wiki)
theorem pow_dvd_of_dvd_div_gcd {P K a p : ℕ} (ha : 0 < a) (hpP : p ∣ P)
    (hpa : p ∣ a / Nat.gcd a (P ^ K)) : p ^ (K + 1) ∣ a := by
  have hg : 0 < Nat.gcd a (P ^ K) := Nat.gcd_pos_of_pos_left _ ha
  have cop : Nat.Coprime (a / Nat.gcd a (P ^ K)) (P ^ K / Nat.gcd a (P ^ K)) :=
    Nat.coprime_div_gcd_div_gcd hg
  have hc : Nat.Coprime p (P ^ K / Nat.gcd a (P ^ K)) := Nat.Coprime.coprime_dvd_left hpa cop
  have hpk : p ^ K ∣ Nat.gcd a (P ^ K) * (P ^ K / Nat.gcd a (P ^ K)) := by
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right a (P ^ K))]
    exact pow_dvd_pow_of_dvd hpP K
  have hpg : p ^ K ∣ Nat.gcd a (P ^ K) :=
    Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.pow_left K hc) hpk
  have h : p ^ K * p ∣ Nat.gcd a (P ^ K) * (a / Nat.gcd a (P ^ K)) := Nat.mul_dvd_mul hpg hpa
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left a (P ^ K))] at h
  have e : p ^ (K + 1) = p ^ K * p := pow_succ p K
  rw [e]
  exact h

theorem rough {M n k a : ℕ} (h : M ^ a ∣ n) (hpos : 0 < k) (hk : k < 2 ^ a)
    (hkn : k < n) : ((n-k) / Nat.gcd (n-k) (M ^ a)).Coprime M := by
  apply Nat.coprime_of_dvd
  intro p hp hpu hpM
  have hpow := pow_dvd_of_dvd_div_gcd (show 0 < n-k by omega) hpM hpu
  have hpm : p ^ a ∣ n-k := dvd_trans (pow_dvd_pow p (Nat.le_succ a)) hpow
  have hpn := dvd_trans (pow_dvd_pow_of_dvd hpM a) h
  have hpk := (Nat.dvd_sub_iff_right hkn.le hpn).mp hpm
  exact (not_le.mpr hk) ((Nat.pow_le_pow_left hp.two_le a).trans (Nat.le_of_dvd hpos hpk))

theorem smallSide (k : ℕ) (hk : 0 < k) : 2 * k.divisors.card ≤ k + 2 := by
  have hs : k.divisors ⊆ insert k (Icc 1 (k/2)) := by
    intro d hd
    obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
    by_cases he : d = k
    · exact mem_insert.mpr (.inl he)
    apply mem_insert.mpr
    right
    refine mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdvd hk, ?_⟩
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    obtain ⟨b,hb⟩ := hdvd
    have hb2 : 2 ≤ b := by
      by_contra! hb'
      interval_cases b <;> simp_all
    calc
      _ ≤ d * b := Nat.mul_le_mul_left _ hb2
      _ = k := hb.symm
  have h := (card_le_card hs).trans (card_insert_le _ _)
  rw [Nat.card_Icc] at h
  omega

/-- Under the endpoint conditions every violation has a composite cofactor
after removing *all* prime powers over M. Its exact divisor budget is explicit. -/
theorem obstruction {M r a n k : ℕ} (hr : 0 < r) (ha : r * r * 2 ^ r ≤ a)
    (h : M ^ a ∣ n) (hn : n ≤ (2 ^ (r-1)) ^ a) (hk : 0 < k) (hkn : k < n)
    (bad : k+2 < (n-k).divisors.card) :
    let g := Nat.gcd (n-k) (M ^ a)
    let u := (n-k) / g
    k < 2^a ∧ g ∣ k ∧ u.Coprime M ∧ 1 < u ∧ ¬ u.Prime ∧
    k+2 < g.divisors.card * u.divisors.card ∧
    ∀ d : ℕ, d ∣ n-k → (∃ j : ℕ, d ∣ M ^ j) → d ∣ k := by
  let g := Nat.gcd (n-k) (M ^ a)
  let u := (n-k) / g
  have hg : g ∣ M ^ a := Nat.gcd_dvd_right _ _
  have hg' : g ∣ n-k := Nat.gcd_dvd_left _ _
  have gk := (Nat.dvd_sub_iff_right hkn.le (hg.trans h)).mp hg'
  have hs := smallShift hr ha hn hkn bad
  have hu : u.Coprime M := rough h hk hs hkn
  have hgu : g.Coprime u := (Nat.Coprime.of_dvd_right hg (hu.pow_right a)).symm
  have fact : g * u = n-k := Nat.mul_div_cancel' hg'
  have count : k + 2 < g.divisors.card * u.divisors.card := by
    rw [← hgu.card_divisors_mul, fact]
    exact bad
  have gu : g ≤ k := Nat.le_of_dvd hk gk
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have tooMany : 2 < u.divisors.card := by
    by_contra! hle
    have h1 := Nat.mul_le_mul_left g.divisors.card hle
    have h2 := smallSide g gp
    omega
  refine ⟨hs, gk, hu, (show 1 < u from lt_of_lt_of_le (by omega : 1 < u.divisors.card) (Nat.card_divisors_le_self u)), ?_, count, ?_⟩
  · intro hprime
    rw [hprime.divisors] at tooMany
    have ht : (insert 1 ({u} : Finset ℕ)).card ≤ 2 :=
      (card_insert_le _ _).trans (by simp)
    exact (not_le.mpr tooMany) ht
  · intro d hd hsm
    obtain ⟨j, hj⟩ := hsm
    have hc := (Nat.Coprime.of_dvd_right hj (hu.pow_right j)).symm
    rw [← fact] at hd
    exact (hc.dvd_of_dvd_mul_right hd).trans gk

/-- Even the union of the smooth divisors and their complementary partners
can never reject one of these endpoints. Smoothness has no exponent cutoff. -/
theorem smoothScreen {M r a n k : ℕ} (hr : 0 < r) (ha : r * r * 2 ^ r ≤ a)
    (h : M ^ a ∣ n) (hn : n ≤ (2 ^ (r-1)) ^ a) (hk : 0 < k) (hkn : k < n)
    (D : Finset ℕ) (hd : ∀ d ∈ D, d ∣ n-k ∧ ∃ j : ℕ, d ∣ M ^ j) :
    (D ∪ D.image (fun d => (n-k)/d)).card ≤ k+2 := by
  by_cases hb : k+2 < (n-k).divisors.card
  · have H := (obstruction hr ha h hn hk hkn hb).2.2.2.2.2.2
    have hsub : D ⊆ k.divisors := by
      intro d hd'
      exact Nat.mem_divisors.mpr ⟨H d (hd d hd').1 (hd d hd').2, hk.ne'⟩
    have hc := card_le_card hsub
    refine (card_union_le _ _).trans ?_
    apply (Nat.add_le_add hc (card_image_le.trans hc)).trans
    simpa [two_mul] using smallSide k hk
  · apply le_trans _ (le_of_not_gt hb)
    apply card_le_card
    intro d hd'
    apply Nat.mem_divisors.mpr
    refine ⟨?_, by omega⟩
    rcases mem_union.mp hd' with h1 | h2
    · exact (hd d h1).1
    · obtain ⟨b, hb', rfl⟩ := mem_image.mp h2
      exact Nat.div_dvd_of_dvd (hd b hb').1

/-- An arithmetic counterexample to the sufficiency of every such screen.
For *any* chosen set of primes (encoded by M), there are arbitrarily large
endpoints which pass the whole screen and yet fail at shift one. -/
theorem falsePositives (M B : ℕ) (hM : 3 ≤ M) :
    ∃ n : ℕ, B < n ∧ 24 < n ∧ 3 < (n-1).divisors.card ∧
      ∀ k : ℕ, 0 < k → k < n → ∀ D : Finset ℕ,
        (∀ d ∈ D, d ∣ n-k ∧ ∃ j : ℕ, d ∣ M ^ j) →
        (D ∪ D.image (fun d => (n-k)/d)).card ≤ k+2 := by
  let r := M+1
  let a := r*r*2^r + B + 26
  have ha : r*r*2^r ≤ a := by unfold a; omega
  have h2 : 2^a ≤ M^a := Nat.pow_le_pow_left (by omega) _
  have h3 : a < M^a := Nat.lt_two_pow_self.trans_le h2
  have h4 : M ≤ 2^(r-1) := by simpa [r] using (Nat.lt_two_pow_self (n := M)).le
  have h5 : B < M^a ∧ 24 < M^a := by unfold a at *; omega
  refine ⟨M^a, h5.1, h5.2, ?_, fun k hk hkn D hd =>
    smoothScreen (show 0 < r by unfold r; omega) ha dvd_rfl
      (Nat.pow_le_pow_left h4 a) hk hkn D hd⟩
  have hlarge : M^2 ≤ M^a := Nat.pow_le_pow_right (by omega) (by unfold a; omega)
  have hdvd : M-1 ∣ M^a-1 := by
    simpa using (Nat.sub_dvd_pow_sub_pow M (1 : ℕ) a)
  obtain ⟨b,hb⟩ := hdvd
  have hs : 1 < M-1 := by omega
  have hb' : M-1 < b := by
    by_contra! hle
    have hh := Nat.mul_le_mul_left (M-1) hle
    have hM' : M = M-1+1 := by omega
    nlinarith [Nat.sub_add_cancel (show 1 ≤ M^a by omega)]
  have hn : b < M^a-1 := by
    rw [hb]
    exact (lt_mul_of_one_lt_left (by omega) hs)
  have incl : ({1,M-1,b,M^a-1} : Finset ℕ) ⊆ (M^a-1).divisors := by
    intro d h
    refine Nat.mem_divisors.mpr ⟨?_, by omega⟩
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact one_dvd _
    · exact ⟨b,hb⟩
    · rw [hb]
      exact dvd_mul_left _ _
    · exact dvd_rfl
  have hc : ({1,M-1,b,M^a-1} : Finset ℕ).card = 4 := by
    simp [show 1 ≠ M-1 by omega, show 1 ≠ b by omega, show 1 ≠ M^a-1 by omega,
      hb'.ne, show M-1 ≠ M^a-1 by omega, hn.ne]
  exact lt_of_lt_of_le (by omega) (card_le_card incl)

end Erdos647Progress

#print axioms Erdos647Progress.obstruction
#print axioms Erdos647Progress.smoothScreen
#print axioms Erdos647Progress.falsePositives
