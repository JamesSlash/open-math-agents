/-
# Assembly, part B: passes, pass indices, candidate strands, and the cost bound
-/
import AlbertsonK.AsmA

open Finset AlbertsonComb

set_option linter.unusedSectionVars false

noncomputable section

namespace AlbertsonK

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : ℕ} (W : WeakImm G r)

/-- Routes passing internally through `w`. -/
def Pw (w : V) : Finset (Sym2 V) := (pairs W.br).filter (fun e => w ∈ AlbertsonComb.inner (W.route e))

lemma card_Pw (w : V) : #(Pw W w) = passes W.br W.route w := rfl

/-- Index of a passing route at `w`. -/
def idx (w : V) (e : Sym2 V) : ℕ := if h : e ∈ Pw W w then ((Pw W w).equivFin ⟨e, h⟩ : ℕ) else 0

lemma idx_lt {w : V} {e : Sym2 V} (he : e ∈ Pw W w) : idx W w e < #(Pw W w) := by
  rw [idx, dif_pos he]; exact Fin.is_lt _

lemma idx_inj {w : V} {e e' : Sym2 V} (he : e ∈ Pw W w) (he' : e' ∈ Pw W w)
    (h : idx W w e = idx W w e') : e = e' := by
  rw [idx, idx, dif_pos he, dif_pos he'] at h
  have := (Pw W w).equivFin.injective (Fin.ext h)
  exact congrArg Subtype.val this

/-- The route with index `i` at `w`. -/
def passAt (w : V) (i : ℕ) : Sym2 V :=
  if h : ∃ e ∈ Pw W w, idx W w e = i then h.choose else s(w, w)

lemma passAt_idx {w : V} {e : Sym2 V} (he : e ∈ Pw W w) : passAt W w (idx W w e) = e := by
  have h : ∃ e' ∈ Pw W w, idx W w e' = idx W w e := ⟨e, he, rfl⟩
  rw [passAt, dif_pos h]
  exact idx_inj W h.choose_spec.1 he h.choose_spec.2

lemma card_later (w : V) (i : ℕ) :
    #((Pw W w).filter (fun e => i < idx W w e)) ≤ #(Pw W w) - 1 - i := by
  have : #((Pw W w).filter (fun e => i < idx W w e)) ≤ #(Ioo i (#(Pw W w))) := by
    refine card_le_card_of_injOn (idx W w) (fun e he => ?_) (fun e he e' he' h => ?_)
    · simp only [coe_filter, Set.mem_setOf_eq] at he
      simp only [coe_Ioo, Set.mem_Ioo]
      exact ⟨he.2, idx_lt W he.1⟩
    · simp only [coe_filter, Set.mem_setOf_eq] at he he'
      exact idx_inj W he.1 he'.1 h
  rw [Nat.card_Ioo] at this; omega

/-- Ends of a route are the two points of its pair. -/
lemma ends_of_mem {e : Sym2 V} (he : e ∈ pairs W.br) {w : V} (hw : w ∈ e) :
    (W.route e).head? = some w ∨ (W.route e).getLast? = some w := by
  induction e using Sym2.ind with
  | h u v =>
  rw [mem_pairs_mk] at he
  rcases W.ends_ok u he.1 v he.2.1 he.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases Sym2.mem_iff.mp hw with rfl | rfl
  · exact Or.inl h1
  · exact Or.inr h2
  · exact Or.inr h2
  · exact Or.inl h1

lemma card_ends (w : V) :
    #((pairs W.br).filter (w ∈ ·)) ≤ if w ∈ W.br then r - 1 else 0 := by
  split_ifs with hw
  · have : #((pairs W.br).filter (w ∈ ·)) ≤ #(W.br.erase w) := by
      refine card_le_card_of_injOn (fun e => if h : w ∈ e then Sym2.Mem.other h else w)
        (fun e he => ?_) (fun e he e' he' h => ?_)
      · simp only [coe_filter, Set.mem_setOf_eq] at he
        simp only [dif_pos he.2, coe_erase, Set.mem_diff, mem_coe, Set.mem_singleton_iff]
        have hs := Sym2.other_spec he.2
        have hp := he.1
        rw [← hs, mem_pairs_mk] at hp
        exact ⟨hp.2.1, Ne.symm hp.2.2⟩
      · simp only [coe_filter, Set.mem_setOf_eq] at he he'
        simp only [dif_pos he.2, dif_pos he'.2] at h
        rw [← Sym2.other_spec he.2, ← Sym2.other_spec he'.2, h]
    rw [card_erase_of_mem hw, W.card_br] at this; exact this
  · rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
    intro e he hwe
    induction e using Sym2.ind with
    | h u v =>
    rw [mem_pairs_mk] at he
    rcases Sym2.mem_iff.mp hwe with rfl | rfl
    · exact hw he.1
    · exact hw he.2.1

/-- Candidate strands for pass `i` at `w`: (route, edge at `w`). -/
def cand (w : V) (i : ℕ) : Finset (Sym2 V × Sym2 V) :=
  ((pairs W.br).filter (fun e => w ∈ e ∨ (e ∈ Pw W w ∧ i < idx W w e))).biUnion
    (fun e => (edS (W.route e) w).image (fun g => (e, g)))

lemma mem_cand {w : V} {i : ℕ} {e g : Sym2 V} (he : e ∈ pairs W.br)
    (hc : w ∈ e ∨ (e ∈ Pw W w ∧ i < idx W w e)) (hg : g ∈ edS (W.route e) w) :
    (e, g) ∈ cand W w i := by
  simp only [cand, mem_biUnion, mem_filter, mem_image]
  exact ⟨e, ⟨he, hc⟩, g, hg, rfl⟩

lemma cand_card (w : V) (i : ℕ) :
    #(cand W w i) ≤ (if w ∈ W.br then r - 1 else 0) + 2 * (#(Pw W w) - 1 - i) := by
  refine (card_biUnion_le).trans ?_
  set A := (pairs W.br).filter (w ∈ ·)
  set B := (Pw W w).filter (fun e => i < idx W w e)
  have hsub : (pairs W.br).filter (fun e => w ∈ e ∨ (e ∈ Pw W w ∧ i < idx W w e)) ⊆ A ∪ B := by
    intro e he
    simp only [mem_filter] at he
    rcases he.2 with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨he.1, h⟩)
    · exact mem_union_right _ (mem_filter.mpr h)
  have hA : ∑ e ∈ A, #((edS (W.route e) w).image (fun g => (e, g))) ≤ #A := by
    rw [card_eq_sum_ones]
    refine sum_le_sum fun e he => card_image_le.trans ?_
    simp only [A, mem_filter] at he
    have hn := W.nodup e he.1
    rcases ends_of_mem W he.1 he.2 with h | h
    · exact (edS_card w hn).2.1 h
    · exact (edS_card w hn).2.2 h
  have hB : ∑ e ∈ B, #((edS (W.route e) w).image (fun g => (e, g))) ≤ 2 * #B := by
    rw [mul_comm, card_eq_sum_ones, sum_mul]
    refine sum_le_sum fun e he => card_image_le.trans ?_
    simp only [B, Pw, mem_filter] at he
    simpa using (edS_card w (W.nodup e he.1.1)).1
  calc _ ≤ ∑ e ∈ A ∪ B, #((edS (W.route e) w).image (fun g => (e, g))) :=
        sum_le_sum_of_subset hsub
    _ ≤ ∑ e ∈ A, #((edS (W.route e) w).image (fun g => (e, g))) +
        ∑ e ∈ B, #((edS (W.route e) w).image (fun g => (e, g))) := by
        rw [← sum_union_inter]; exact Nat.le_add_right _ _
    _ ≤ _ := add_le_add (hA.trans (card_ends W w))
        (hB.trans (Nat.mul_le_mul_left 2 (card_later W w i)))

lemma sum_reflect_choose (f : ℕ) : ∑ i ∈ range f, (f - 1 - i) = f.choose 2 := by
  rw [Nat.choose_two_right, ← Finset.sum_range_id]
  exact Finset.sum_range_reflect (fun i => i) f

/-- **The cost bound.** -/
theorem sum_le_cost (c : V → ℕ → ℕ) (hc : ∀ w, ∀ i < #(Pw W w), 2 * c w i ≤ #(cand W w i)) :
    ∑ w, ∑ i ∈ range (#(Pw W w)), c w i ≤ cost W.br W.route r := by
  have hw : ∀ w, ∑ i ∈ range (#(Pw W w)), c w i ≤
      #(Pw W w) * ((if w ∈ W.br then r - 1 else 0) / 2) + (#(Pw W w)).choose 2 := by
    intro w
    calc ∑ i ∈ range (#(Pw W w)), c w i
        ≤ ∑ i ∈ range (#(Pw W w)), ((if w ∈ W.br then r - 1 else 0) / 2 + (#(Pw W w) - 1 - i)) := by
          refine sum_le_sum fun i hi => ?_
          have h1 := hc w i (mem_range.mp hi)
          have h2 := cand_card W w i
          have : 2 * c w i ≤ 2 * ((if w ∈ W.br then r - 1 else 0) / 2 + (#(Pw W w) - 1 - i)) + 1 := by
            have := Nat.div_add_mod (if w ∈ W.br then r - 1 else 0) 2
            have := Nat.mod_lt (if w ∈ W.br then r - 1 else 0) (show 0 < 2 by norm_num)
            omega
          omega
      _ = _ := by rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, sum_reflect_choose]
  calc ∑ w, ∑ i ∈ range (#(Pw W w)), c w i
      ≤ ∑ w, (#(Pw W w) * ((if w ∈ W.br then r - 1 else 0) / 2) + (#(Pw W w)).choose 2) :=
        sum_le_sum fun w _ => hw w
    _ = ∑ w ∈ W.brᶜ, (#(Pw W w) * ((if w ∈ W.br then r - 1 else 0) / 2) + (#(Pw W w)).choose 2) +
        ∑ w ∈ W.br, (#(Pw W w) * ((if w ∈ W.br then r - 1 else 0) / 2) + (#(Pw W w)).choose 2) := by
        rw [add_comm, sum_add_sum_compl]
    _ ≤ _ := by
        unfold cost
        refine add_le_add (le_of_eq (sum_congr rfl fun w hw => ?_)) (sum_le_sum fun w hw => ?_)
        · rw [if_neg (mem_compl.mp hw)]; simp [card_Pw]
        · rw [if_pos hw, card_Pw]
          set f := passes W.br W.route w
          have h1 : (r - 1) / 2 ≤ (r - 3) / 2 + 1 := by omega
          have h2 : f * (f + 1) / 2 = f.choose 2 + f := by
            rw [Nat.choose_two_right]
            rcases f with _ | f
            · simp
            · rw [show (f + 1) * (f + 1 + 1) = (f + 1) * (f + 1 - 1) + 2 * (f + 1) by
                simp; ring, Nat.add_mul_div_left _ _ (by norm_num)]
          rw [h2]
          have := Nat.mul_le_mul_left f h1
          nlinarith

end AlbertsonK

#print axioms AlbertsonK.sum_le_cost
