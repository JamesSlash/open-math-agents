/-
# Gallai's theorem, part 2: alternating chains and Claim 6.4.1

Claim 6.4.1 of Stiebitz–Storch–Toft (J. Comb. 7 (2016)), after Stehlík (JCTB 89 (2003)):
if `f1` is a `v`-extreme colouring and `f2` any colouring, no two singleton classes of `f1` are
connected by steps "same `f1`-colour or same `f2`-colour". The paper's shortest-path argument is
recast with shortest alternating chains `a₀ ~₂ b₀ ~₁ a₁ ~₂ b₁ ~₁ ⋯ ~₂ b_q`.
-/
import AlbertsonComb.Gallai1

open Finset

set_option linter.unusedSectionVars false

namespace AlbertsonComb

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

/-- An alternating chain: `f2 (a t) = f2 (b t)` and `f1 (b t) = f1 (a (t+1))`. -/
structure IsChain (f1 f2 : V → Fin k) (q : ℕ) (a b : ℕ → V) : Prop where
  h2 : ∀ t ≤ q, f2 (a t) = f2 (b t)
  h1 : ∀ t < q, f1 (b t) = f1 (a (t + 1))

/-- A chain between two distinct singleton classes of `f1`, ending away from `v`. -/
def Good (v : V) (f1 f2 : V → Fin k) (q : ℕ) (a b : ℕ → V) : Prop :=
  IsChain f1 f2 q a b ∧ Iso1 f1 (a 0) ∧ Iso1 f1 (b q) ∧ b q ≠ v ∧ a 0 ≠ b q

variable {v : V} {f1 f2 : V → Fin k} {q : ℕ} {a b : ℕ → V}

lemma good_jump1 (hg : Good v f1 f2 q a b) {t t' : ℕ} (htt : t + 1 < t') (ht' : t' ≤ q)
    (heq : f1 (b t) = f1 (a t')) : ∃ q' < q, ∃ a' b', Good v f1 f2 q' a' b' := by
  obtain ⟨hc, h0, hq, hv, hne⟩ := hg
  refine ⟨q - (t' - t - 1), by omega, fun i => if i ≤ t then a i else a (i + (t' - t - 1)),
    fun i => if i ≤ t then b i else b (i + (t' - t - 1)), ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro i hi; split_ifs
    · exact hc.h2 i (by omega)
    · exact hc.h2 _ (by omega)
  · intro i hi; split_ifs with h1 h2 h2
    · exact hc.h1 i (by omega)
    · rw [show i + 1 + (t' - t - 1) = t' by omega, show i = t by omega]; exact heq
    · omega
    · have := hc.h1 (i + (t' - t - 1)) (by omega)
      rwa [show i + (t' - t - 1) + 1 = i + 1 + (t' - t - 1) by omega] at this
  · have e1 : (if q - (t' - t - 1) ≤ t then b (q - (t' - t - 1))
        else b (q - (t' - t - 1) + (t' - t - 1))) = b q := by
      rw [if_neg (by omega), show q - (t' - t - 1) + (t' - t - 1) = q by omega]
    simp only [Nat.zero_le, if_true, e1]
    exact ⟨h0, hq, hv, hne⟩

lemma good_jump2 (hg : Good v f1 f2 q a b) {t t' : ℕ} (htt : t < t') (ht' : t' ≤ q)
    (heq : f2 (a t) = f2 (b t')) : ∃ q' < q, ∃ a' b', Good v f1 f2 q' a' b' := by
  obtain ⟨hc, h0, hq, hv, hne⟩ := hg
  refine ⟨q - (t' - t), by omega, fun i => if i ≤ t then a i else a (i + (t' - t)),
    fun i => if i < t then b i else b (i + (t' - t)), ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro i hi; split_ifs with h1 h2 h2
    · exact hc.h2 i (by omega)
    · rw [show i = t by omega, show t + (t' - t) = t' by omega]; exact heq
    · omega
    · exact hc.h2 _ (by omega)
  · intro i hi; split_ifs with h1 h2 h2
    · exact hc.h1 i (by omega)
    · omega
    · omega
    · have := hc.h1 (i + (t' - t)) (by omega)
      rwa [show i + (t' - t) + 1 = i + 1 + (t' - t) by omega] at this
  · have e1 : (if q - (t' - t) < t then b (q - (t' - t)) else b (q - (t' - t) + (t' - t))) =
        b q := by
      rw [if_neg (by omega), show q - (t' - t) + (t' - t) = q by omega]
    simp only [Nat.zero_le, if_true, e1]
    exact ⟨h0, hq, hv, hne⟩

lemma good_trunc (hg : Good v f1 f2 q a b) {t : ℕ} (ht : t < q) (hi : Iso1 f1 (b t))
    (hv : b t ≠ v) (hne : a 0 ≠ b t) : ∃ q' < q, ∃ a' b', Good v f1 f2 q' a' b' :=
  ⟨t, ht, a, b, ⟨⟨fun i hi' => hg.1.h2 i (by omega), fun i hi' => hg.1.h1 i (by omega)⟩,
    hg.2.1, hi, hv, hne⟩⟩

lemma good_drop (hg : Good v f1 f2 q a b) {t : ℕ} (ht0 : 0 < t) (ht : t ≤ q)
    (hi : Iso1 f1 (a t)) (hne : a t ≠ b q) : ∃ q' < q, ∃ a' b', Good v f1 f2 q' a' b' := by
  obtain ⟨hc, h0, hq, hv, -⟩ := hg
  refine ⟨q - t, by omega, fun i => a (i + t), fun i => b (i + t), ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro i hi'; exact hc.h2 _ (by omega)
  · intro i hi'
    have := hc.h1 (i + t) (by omega)
    rwa [show i + t + 1 = i + 1 + t by omega] at this
  · simp only [Nat.zero_add, show q - t + t = q by omega]
    exact ⟨hi, hq, hv, hne⟩

/-! ### Consequences of minimality -/

section Minimal

variable (hg : Good v f1 f2 q a b) (hmin : ∀ q' < q, ∀ a' b', ¬ Good v f1 f2 q' a' b')
include hg hmin

lemma M_inj {t t' : ℕ} (ht : t ≤ q) (ht' : t' ≤ q) (h : f1 (b t) = f1 (b t')) : t = t' := by
  by_contra hne
  wlog hlt : t < t' generalizing t t'
  · exact this ht' ht h.symm (Ne.symm hne) (by omega)
  rcases Nat.lt_or_ge t' q with hq | hq
  · obtain ⟨q', hq', a', b', hg'⟩ := good_jump1 hg (t := t) (t' := t' + 1) (by omega) (by omega)
      (h.trans (hg.1.h1 t' hq))
    exact hmin q' hq' a' b' hg'
  · have htq : t' = q := by omega
    subst htq
    have hbt : b t = b t' := hg.2.2.1 (b t) h
    obtain ⟨q', hq', a', b', hg'⟩ := good_trunc hg (t := t) hlt (hbt ▸ hg.2.2.1)
      (hbt ▸ hg.2.2.2.1) (hbt ▸ hg.2.2.2.2)
    exact hmin q' hq' a' b' hg'

lemma M_a0 {t : ℕ} (ht : t ≤ q) : f1 (b t) ≠ f1 (a 0) := by
  intro h
  have hbt : b t = a 0 := hg.2.1 (b t) h
  rcases Nat.lt_or_ge t q with hq | hq
  · have hat : a (t + 1) = a 0 := hg.2.1 _ ((hg.1.h1 t hq).symm.trans h)
    obtain ⟨q', hq', a', b', hg'⟩ := good_drop hg (t := t + 1) (by omega) (by omega)
      (hat ▸ hg.2.1) (hat ▸ hg.2.2.2.2)
    exact hmin q' hq' a' b' hg'
  · exact hg.2.2.2.2 (by rw [← hbt, show t = q by omega])

lemma M_ab {t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ q) : a t ≠ b t := by
  intro hab
  rcases Nat.lt_or_ge t q with hq | hq
  · have := hg.1.h1 (t - 1) (by omega)
    rw [show t - 1 + 1 = t by omega, hab] at this
    obtain ⟨q', hq', a', b', hg'⟩ := good_jump1 hg (t := t - 1) (t' := t + 1) (by omega)
      (by omega) (this.trans (hg.1.h1 t hq))
    exact hmin q' hq' a' b' hg'
  · have htq : t = q := by omega
    subst htq
    have := hg.1.h1 (t - 1) (by omega)
    rw [show t - 1 + 1 = t by omega, hab] at this
    have hb : b (t - 1) = b t := hg.2.2.1 _ this
    obtain ⟨q', hq', a', b', hg'⟩ := good_trunc hg (t := t - 1) (by omega) (hb ▸ hg.2.2.1)
      (hb ▸ hg.2.2.2.1) (hb ▸ hg.2.2.2.2)
    exact hmin q' hq' a' b' hg'

lemma M_ba {s t : ℕ} (hst : s < t) (ht : t ≤ q) : b s ≠ a t := by
  intro h
  obtain ⟨q', hq', a', b', hg'⟩ := good_jump2 hg (t := s) (t' := t) hst ht
    ((hg.1.h2 s (by omega)).trans (h ▸ hg.1.h2 t ht))
  exact hmin q' hq' a' b' hg'

lemma M_ba1 {s t : ℕ} (hst : s + 1 < t) (ht : t ≤ q) : f1 (b s) ≠ f1 (a t) := by
  intro h
  obtain ⟨q', hq', a', b', hg'⟩ := good_jump1 hg hst ht h
  exact hmin q' hq' a' b' hg'

lemma M_bv {t : ℕ} (ht : t ≤ q) (hv : Iso1 f1 v) : b t ≠ v := by
  intro hbv
  rcases Nat.lt_or_ge t q with hq | hq
  · have ha : a (t + 1) = v := hv _ ((hg.1.h1 t hq).symm.trans (by rw [hbv]))
    obtain ⟨q', hq', a', b', hg'⟩ := good_jump2 hg (t := t) (t' := t + 1) (by omega) (by omega)
      ((hg.1.h2 t (by omega)).trans (by rw [hbv, ← ha]; exact hg.1.h2 (t + 1) (by omega)))
    exact hmin q' hq' a' b' hg'
  · exact hg.2.2.2.1 (by rw [show q = t by omega]; exact hbv)

lemma M_av {t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ q) (hv : Iso1 f1 v) : a t ≠ v := by
  intro hav
  have hb : b (t - 1) = v := by
    have := hg.1.h1 (t - 1) (by omega)
    rw [show t - 1 + 1 = t by omega, hav] at this
    exact hv _ this
  obtain ⟨q', hq', a', b', hg'⟩ := good_jump2 hg (t := t - 1) (t' := t) (by omega) ht
    ((hg.1.h2 (t - 1) (by omega)).trans (by rw [hb, ← hav]; exact hg.1.h2 t ht))
  exact hmin q' hq' a' b' hg'

end Minimal

end AlbertsonComb
