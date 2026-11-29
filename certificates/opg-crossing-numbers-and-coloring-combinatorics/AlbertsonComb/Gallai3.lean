/-
# Gallai's theorem, part 3: the exchange argument of Claim 6.4.1

(Stiebitz–Storch–Toft, J. Comb. 7 (2016), proof of Claim 6.4.1; after Stehlík, JCTB 89 (2003).)
-/
import AlbertsonComb.Gallai2

open Finset

set_option linter.unusedSectionVars false

namespace AlbertsonComb

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

/-- `f1` is `v`-extreme: `v` is a singleton class and `|I(f1)|` is minimum subject to this. -/
def Extreme (f1 : G.Coloring (Fin k)) (v : V) : Prop :=
  Iso1 f1 v ∧ ∀ g : G.Coloring (Fin k), Iso1 g v → (isoSet f1).card ≤ (isoSet g).card

/-- The vertices `a t, b t` for `lo ≤ t ≤ q`. -/
def Yset (a b : ℕ → V) (lo q : ℕ) : Finset V :=
  (Ico lo (q + 1)).image a ∪ (Ico lo (q + 1)).image b

variable {v : V} {f1 f2 : V → Fin k} {q : ℕ} {a b : ℕ → V}

lemma mem_Yset {lo : ℕ} {x : V} :
    x ∈ Yset a b lo q ↔ ∃ t, lo ≤ t ∧ t ≤ q ∧ (a t = x ∨ b t = x) := by
  simp only [Yset, mem_union, mem_image, mem_Ico, Nat.lt_succ_iff]
  constructor
  · rintro (⟨t, ⟨h1, h2⟩, h⟩ | ⟨t, ⟨h1, h2⟩, h⟩)
    · exact ⟨t, h1, h2, Or.inl h⟩
    · exact ⟨t, h1, h2, Or.inr h⟩
  · rintro ⟨t, h1, h2, h | h⟩
    · exact Or.inl ⟨t, ⟨h1, h2⟩, h⟩
    · exact Or.inr ⟨t, ⟨h1, h2⟩, h⟩

lemma a_mem_Yset {lo t : ℕ} (h1 : lo ≤ t) (h2 : t ≤ q) : a t ∈ Yset a b lo q :=
  mem_Yset.mpr ⟨t, h1, h2, Or.inl rfl⟩

lemma b_mem_Yset {lo t : ℕ} (h1 : lo ≤ t) (h2 : t ≤ q) : b t ∈ Yset a b lo q :=
  mem_Yset.mpr ⟨t, h1, h2, Or.inr rfl⟩

/-- The `f1`-class of `b t` is exactly `{b t, a (t+1)}`. -/
def Tight (f1 : V → Fin k) (a b : ℕ → V) (t : ℕ) : Prop :=
  ∀ y, f1 y = f1 (b t) → y = b t ∨ y = a (t + 1)

lemma unused {lo : ℕ} (hq : Iso1 f1 (b q)) (ht : ∀ t, lo ≤ t → t < q → Tight f1 a b t)
    {t : ℕ} (h1 : lo ≤ t) (h2 : t ≤ q) {y : V} (hy : f1 y = f1 (b t)) : y ∈ Yset a b lo q := by
  rcases Nat.lt_or_ge t q with h | h
  · rcases ht t h1 h y hy with rfl | rfl
    · exact b_mem_Yset h1 h2
    · exact a_mem_Yset (by omega) (by omega)
  · have : t = q := by omega
    subst this
    rw [hq y hy]; exact b_mem_Yset h1 h2

lemma card_f2 (hc : IsChain f1 f2 q a b) (lo : ℕ) :
    ((Yset a b lo q).image f2).card ≤ q + 1 - lo := by
  calc _ ≤ ((Ico lo (q + 1)).image (fun t => f2 (a t))).card := by
        apply Finset.card_le_card
        intro c hc'
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc'
        obtain ⟨t, h1, h2, h | h⟩ := mem_Yset.mp hx
        · exact Finset.mem_image.mpr ⟨t, by simp; omega, by rw [h]⟩
        · exact Finset.mem_image.mpr ⟨t, by simp; omega, by rw [← h, hc.h2 t h2]⟩
    _ ≤ (Ico lo (q + 1)).card := Finset.card_image_le
    _ = q + 1 - lo := Nat.card_Ico _ _

lemma compl_card {Y : Finset V} {B : Finset (Fin k)} (hdisj : Disjoint (Yᶜ.image f1) B) :
    (Yᶜ.image f1).card + B.card ≤ k := by
  rw [← Finset.card_union_of_disjoint hdisj]
  simpa using Finset.card_le_univ (Yᶜ.image f1 ∪ B)

variable (hnc : ¬ G.Colorable (k - 1))
include hnc

/-- **No minimal good chain** (the exchange argument of Claim 6.4.1). -/
theorem no_min_good (f1 f2 : G.Coloring (Fin k)) (hext : Extreme f1 v)
    (hg : Good v f1 f2 q a b) (hmin : ∀ q' < q, ∀ a' b', ¬ Good v f1 f2 q' a' b') : False := by
  have hc := hg.1
  have hq := hg.2.2.1
  by_cases hall : ∀ t < q, Tight f1 a b t
  · -- all steps tight: the chain's vertex set can be recoloured with one colour fewer
    set Y := Yset a b 0 q
    set A := insert (f1 (a 0)) ((Ico 0 (q + 1)).image (fun t => f1 (b t)))
    have hA : A.card = q + 2 := by
      rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn, Nat.card_Ico]
      · omega
      · intro t ht t' ht' h
        simp only [coe_Ico, Set.mem_Ico] at ht ht'
        exact M_inj hg hmin (by omega) (by omega) h
      · simp only [mem_image, mem_Ico, not_exists, not_and]
        intro t ht h
        exact M_a0 hg hmin (by omega) h
    have hdisj : Disjoint (Yᶜ.image f1) A := by
      rw [Finset.disjoint_left]
      intro c h1 h2
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h1
      apply Finset.mem_compl.mp hy
      rcases Finset.mem_insert.mp h2 with h | h
      · rw [hg.2.1 y h]; exact a_mem_Yset le_rfl (Nat.zero_le _)
      · obtain ⟨t, ht, hyt⟩ := Finset.mem_image.mp h
        simp only [mem_Ico] at ht
        exact unused hq (fun t _ h => hall t h) (Nat.zero_le t) (by omega) hyt.symm
    have h1 := compl_card hdisj
    have h2 : (Y.image f2).card ≤ q + 1 - 0 := card_f2 hc 0
    have h3 := glue_card_ge hnc f2 f1 Y
    omega
  · push Not at hall
    obtain ⟨t0, ht0q, ht0⟩ := hall
    classical
    let P : ℕ → Prop := fun t => t < q ∧ ¬ Tight f1 a b t
    set s := Nat.findGreatest P q with hs_def
    have hs : P s := Nat.findGreatest_spec (P := P) (m := t0) (by omega) ⟨ht0q, ht0⟩
    have htight : ∀ t, s + 1 ≤ t → t < q → Tight f1 a b t := by
      intro t h1 h2
      by_contra hnt
      exact Nat.findGreatest_is_greatest (P := P) (n := q) (k := t) (by omega) (by omega)
        ⟨h2, hnt⟩
    obtain ⟨hsq, hns⟩ := hs
    set Y := Yset a b (s + 1) q
    set A := (Ico (s + 1) (q + 1)).image (fun t => f1 (b t))
    have hA : A.card = q - s := by
      rw [Finset.card_image_of_injOn, Nat.card_Ico]
      · omega
      · intro t ht t' ht' h
        simp only [coe_Ico, Set.mem_Ico] at ht ht'
        exact M_inj hg hmin (by omega) (by omega) h
    have hdisj : Disjoint (Yᶜ.image f1) A := by
      rw [Finset.disjoint_left]
      intro c h1 h2
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨t, ht, hyt⟩ := Finset.mem_image.mp h2
      simp only [mem_Ico] at ht
      exact Finset.mem_compl.mp hy (unused hq htight (by omega) (by omega) hyt.symm)
    have h1 := compl_card hdisj
    have h2 : (Y.image f2).card ≤ q + 1 - (s + 1) := card_f2 hc (s + 1)
    obtain ⟨ψ, hψ⟩ := glue_exists f2 f1 Y (by omega)
    -- (d) vertices of `Y` are not singletons of `ψ`
    have hd : ∀ x ∈ Y, ¬ Iso1 ψ x := by
      intro x hx hiso
      obtain ⟨t, ht1, ht2, hx'⟩ := mem_Yset.mp hx
      have hab := M_ab hg hmin (t := t) (by omega) ht2
      have hpair : ψ (a t) = ψ (b t) :=
        (hψ _ _).mpr (Or.inl ⟨a_mem_Yset ht1 ht2, b_mem_Yset ht1 ht2, hc.h2 t ht2⟩)
      rcases hx' with rfl | rfl
      · exact hab (hiso (b t) hpair.symm).symm
      · exact hab (hiso (a t) hpair)
    -- (e) singletons of `ψ` outside `Y` are singletons of `f1`
    have he : ∀ x ∉ Y, Iso1 ψ x → Iso1 f1 x := by
      intro x hxY hiso y hy
      by_cases hyY : y ∈ Y
      · exfalso
        obtain ⟨t, ht1, ht2, hy' | hy'⟩ := mem_Yset.mp hyY
        · subst hy'
          rcases Nat.lt_or_ge (s + 1) t with hlt | hge
          · have := hc.h1 (t - 1) (by omega)
            rw [show t - 1 + 1 = t by omega] at this
            exact hxY (unused hq htight (t := t - 1) (by omega) (by omega)
              (hy.symm.trans this.symm))
          · have hts : t = s + 1 := by omega
            subst hts
            simp only [Tight, not_forall, not_or] at hns
            obtain ⟨w, hw, hwb, hwa⟩ := hns
            have hbsY : b s ∉ Y := by
              intro hm
              obtain ⟨t', h1', h2', h'⟩ := mem_Yset.mp hm
              rcases h' with h' | h'
              · exact M_ba hg hmin (s := s) (t := t') (by omega) h2' h'.symm
              · have := M_inj hg hmin (t := t') (t' := s) h2' (by omega) (by rw [h'])
                omega
            have hwY : w ∉ Y := by
              intro hm
              obtain ⟨t', h1', h2', h'⟩ := mem_Yset.mp hm
              rcases h' with h' | h'
              · rcases Nat.lt_or_ge (s + 1) t' with hlt' | hge'
                · exact M_ba1 hg hmin hlt' h2' (by rw [h', hw])
                · exact hwa (by rw [← h', show t' = s + 1 by omega])
              · have := M_inj hg hmin (t := t') (t' := s) h2' (by omega) (by rw [h', hw])
                omega
            have hfx : f1 x = f1 (b s) := hy.symm.trans (hc.h1 s hsq).symm
            by_cases hbx : b s = x
            · have hwx : w ≠ x := fun h => hwb (h.trans hbx.symm)
              exact hwx (hiso w ((hψ w x).mpr (Or.inr ⟨hwY, hxY, hw.trans hfx.symm⟩)))
            · exact hbx (hiso (b s) ((hψ _ x).mpr (Or.inr ⟨hbsY, hxY, hfx.symm⟩)))
        · subst hy'
          exact hxY (unused hq htight ht1 ht2 hy.symm)
      · exact hiso y ((hψ y x).mpr (Or.inr ⟨hyY, hxY, hy⟩))
    -- (f) `v ∉ Y`
    have hvY : v ∉ Y := by
      intro hm
      obtain ⟨t, h1', h2', h' | h'⟩ := mem_Yset.mp hm
      · exact M_av hg hmin (t := t) (by omega) h2' hext.1 h'
      · exact M_bv hg hmin h2' hext.1 h'
    have hψv : Iso1 ψ v := by
      intro y hy
      rcases (hψ y v).mp hy with ⟨-, h, -⟩ | ⟨-, -, h⟩
      · exact absurd h hvY
      · exact hext.1 y h
    have hsub : isoSet ψ ⊆ (isoSet f1).erase (b q) := by
      intro x hx
      have hxi := mem_isoSet.mp hx
      have hxY : x ∉ Y := fun h => hd x h hxi
      refine Finset.mem_erase.mpr ⟨fun h => hxY (h ▸ b_mem_Yset (by omega) le_rfl), ?_⟩
      exact mem_isoSet.mpr (he x hxY hxi)
    have c1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (mem_isoSet.mpr hq)] at c1
    have c2 := hext.2 ψ hψv
    have c3 : 0 < (isoSet f1).card := Finset.card_pos.mpr ⟨_, mem_isoSet.mpr hq⟩
    omega

end AlbertsonComb
