/-
# Kleitman I: the even case of `cr(K_{5,t}) ≥ Z(5,t)` from the odd case

Deleting one vertex of the `t`-side and averaging (`sum_spanning_le`, Sampling.lean):
`t · Z5(t-1) ≤ (t-2) · cr(K_{5,t})`, and for `t = 2k+2` this is `Z5(2k+2) ≤ cr(K_{5,2k+2})`.
(Standard; Kleitman 1970, Zarankiewicz.)
-/
import Albertson.Sampling

open Finset Classical OMA.AlbertsonFoundations.Sampling

set_option linter.unusedSectionVars false

noncomputable section

namespace AlbertsonK

variable {V : Type*} [Fintype V]

lemma bip_edge {A B : Finset V} {x : Sym2 V} (hx : x ∈ (bip A B).edgeSet) :
    ∃ a ∈ A, ∃ z ∈ B, x = s(a, z) := by
  induction x using Sym2.ind with
  | h u v =>
    rw [mem_bip_edgeSet] at hx
    rcases hx with ⟨-, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
    · exact ⟨u, hu, v, hv, rfl⟩
    · exact ⟨v, hv, u, hu, Sym2.eq_swap⟩

lemma bip_erase_edge {A B : Finset V} (hAB : Disjoint A B) {a z b : V} (ha : a ∈ A)
    (h : s(a, z) ∈ (bip A (B.erase b)).edgeSet) : z ≠ b := by
  rw [mem_bip_edgeSet] at h
  rcases h with ⟨-, ⟨-, hz⟩ | ⟨-, ha'⟩⟩
  · exact ne_of_mem_erase hz
  · exact absurd (mem_of_mem_erase ha') (disjoint_left.mp hAB ha)

/-- **Even from odd.** -/
theorem kleitman_of_odd
    (hodd : ∀ A B : Finset V, Disjoint A B → A.card = 5 → Odd B.card →
      (Z5 B.card : ℝ) ≤ CrossingNumber (bip A B)) :
    KleitmanHyp V := by
  intro A B hAB hA
  rcases Nat.even_or_odd B.card with hev | hod
  swap; · exact hodd A B hAB hA hod
  rcases (show B.card = 0 ∨ B.card = 2 ∨ ∃ k, 1 ≤ k ∧ B.card = 2 * k + 2 by
      obtain ⟨m, hm⟩ := hev
      rcases m with _ | _ | m
      · omega
      · omega
      · exact Or.inr (Or.inr ⟨m + 1, by omega, by omega⟩)) with h0 | h2 | ⟨k, hk1, hkB⟩
  · rw [h0]; simp [Z5]
  · rw [h2]; simp [Z5]
  have : Nonempty V := ⟨(card_pos.mp (by omega : 0 < A.card)).choose⟩
  have hsum := sum_spanning_le (bip A B) B (fun b => bip A (B.erase b))
    (fun b u v huv => by
      rw [bip_adj] at huv ⊢
      rcases huv with ⟨hne, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨hne, Or.inl ⟨h1, mem_of_mem_erase h2⟩⟩
      · exact ⟨hne, Or.inr ⟨h1, mem_of_mem_erase h2⟩⟩)
    (B.card - 2) (fun x y hx hy hxy => by
      obtain ⟨a, ha, z, hz, rfl⟩ := bip_edge hx
      obtain ⟨a', ha', z', hz', rfl⟩ := bip_edge hy
      have hzz : z ≠ z' := fun e => hxy z (Sym2.mem_mk_right _ _) (e ▸ Sym2.mem_mk_right _ _)
      have hsub : B.filter (fun b => s(a, z) ∈ (bip A (B.erase b)).edgeSet ∧
          s(a', z') ∈ (bip A (B.erase b)).edgeSet) ⊆ (B.erase z).erase z' := by
        intro b hb
        rw [mem_filter] at hb
        exact mem_erase.mpr ⟨(bip_erase_edge hAB ha' hb.2.2).symm,
          mem_erase.mpr ⟨(bip_erase_edge hAB ha hb.2.1).symm, hb.1⟩⟩
      refine (card_le_card hsub).trans ?_
      rw [card_erase_of_mem (mem_erase.mpr ⟨hzz.symm, hz'⟩), card_erase_of_mem hz]; omega)
  have hlow : ∀ b ∈ B, ((4 * k * k : ℕ) : ℝ) ≤ CrossingNumber (bip A (B.erase b)) := by
    intro b hb
    have hc : (B.erase b).card = 2 * k + 1 := by rw [card_erase_of_mem hb]; omega
    have := hodd A (B.erase b) (disjoint_of_subset_right (erase_subset _ _) hAB) hA
      ⟨k, hc⟩
    rw [hc] at this
    have e : Z5 (2 * k + 1) = 4 * k * k := by
      unfold Z5; rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 - 1) / 2 = k by omega]
    rwa [e] at this
  have h1 := sum_le_sum hlow
  rw [sum_const, nsmul_eq_mul] at h1
  have h2 := h1.trans hsum
  rw [hkB, show 2 * k + 2 - 2 = 2 * k by omega] at h2
  rw [hkB]
  have e : Z5 (2 * k + 2) = 4 * k * (k + 1) := by
    unfold Z5; rw [show (2 * k + 2) / 2 = k + 1 by omega, show (2 * k + 2 - 1) / 2 = k by omega]
    ring
  rw [e]
  push_cast at h2 ⊢
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  set X := (CrossingNumber (bip A B) : ℝ)
  nlinarith

end AlbertsonK

#print axioms AlbertsonK.kleitman_of_odd
