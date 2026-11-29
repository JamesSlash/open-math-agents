/-
# Ranks of distinct reals and the rotation index
-/
import AlbertsonK.KRot
import AlbertsonK.KTrig

open Finset

noncomputable section

namespace AlbertsonK

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Rank of `g a` among all values of `g`. -/
def rnk (g : ι → ℝ) (a : ι) : ℕ := (univ.filter fun b => g b < g a).card

lemma rnk_lt {g : ι → ℝ} {a b : ι} (h : g a < g b) : rnk g a < rnk g b := by
  apply card_lt_card
  refine ⟨fun c hc => ?_, fun hs => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hc ⊢; exact hc.trans h
  · have : a ∈ univ.filter fun c => g c < g b := by simp [h]
    have := hs this; simp at this

lemma rnk_lt_iff {g : ι → ℝ} (hg : Function.Injective g) {a b : ι} :
    rnk g a < rnk g b ↔ g a < g b := by
  constructor
  · intro h
    rcases lt_trichotomy (g a) (g b) with h1 | h1 | h1
    · exact h1
    · rw [hg h1] at h; exact absurd h (lt_irrefl _)
    · exact absurd (rnk_lt h1) (lt_asymm h)
  · exact rnk_lt

lemma rnk_inj {g : ι → ℝ} (hg : Function.Injective g) : Function.Injective (rnk g) := by
  intro a b h
  by_contra hab
  rcases lt_or_gt_of_ne (hg.ne hab) with h1 | h1
  · exact absurd h (rnk_lt h1).ne
  · exact absurd h (rnk_lt h1).ne'

lemma rnk_lt_card (g : ι → ℝ) (a : ι) : rnk g a < Fintype.card ι := by
  apply card_lt_card
  refine ⟨subset_univ _, fun hs => ?_⟩
  have := hs (mem_univ a); simp at this

lemma cycN_rnk {g : ι → ℝ} (hg : Function.Injective g) (a b c : ι) :
    cycN (rnk g a) (rnk g b) (rnk g c) = cycR (g a) (g b) (g c) := by
  simp only [cycN, cycR, rnk_lt_iff hg]

/-- The rotation index exists for every injective angle assignment to five blacks. -/
theorem exists_rot {g : Fin 5 → ℝ} (hg : Function.Injective g) :
    ∃ r : Fin 24, ∀ t < 10, KTab.bit (KTab.ov r) t =
      cycR (g ⟨(trp t).1 % 5, Nat.mod_lt _ (by norm_num)⟩) (g ⟨(trp t).2.1 % 5, Nat.mod_lt _ (by norm_num)⟩)
        (g ⟨(trp t).2.2 % 5, Nat.mod_lt _ (by norm_num)⟩) := by
  set s : List ℕ := (List.finRange 5).map (rnk g)
  have hnd : s.Nodup := (List.nodup_finRange 5).map (rnk_inj hg)
  have hmem : ∀ a, a ∈ s ↔ a ∈ [0, 1, 2, 3, 4] := by
    intro a
    have hsub : s.toFinset ⊆ range 5 := fun x hx => by
      simp only [s, List.mem_toFinset, List.mem_map, List.mem_finRange, true_and] at hx
      obtain ⟨i, rfl⟩ := hx
      have := rnk_lt_card g i; simp at this; exact mem_range.2 this
    have hcard : s.toFinset.card = 5 := by
      rw [List.toFinset_card_of_nodup hnd]; simp [s]
    have heq : s.toFinset = range 5 := eq_of_subset_of_card_le hsub (by simp [hcard])
    have : a ∈ s ↔ a ∈ range 5 := by rw [← heq, List.mem_toFinset]
    rw [this, mem_range]
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hp : s ∈ List.permutations' [0, 1, 2, 3, 4] :=
    List.mem_permutations'.2 ((List.perm_ext_iff_of_nodup hnd (by decide)).2 hmem)
  obtain ⟨r, hr, hok⟩ := rot_table s hp
  refine ⟨⟨r, hr⟩, fun t ht => ?_⟩
  have := List.all_eq_true.1 hok t (List.mem_range.2 ht)
  rw [beq_iff_eq] at this
  rw [KTab.ov, this, ← cycN_rnk hg]
  have hg5 : ∀ k : ℕ, k < 5 → s.getD k 0 = rnk g ⟨k % 5, Nat.mod_lt _ (by norm_num)⟩ := by
    intro k hk
    interval_cases k <;> rfl
  have tl : ∀ t < 10, (trp t).1 < 5 ∧ (trp t).2.1 < 5 ∧ (trp t).2.2 < 5 := by decide
  obtain ⟨t1, t2, t3⟩ := tl t ht
  rw [hg5 _ t1, hg5 _ t2, hg5 _ t3]

end AlbertsonK

#print axioms AlbertsonK.exists_rot
