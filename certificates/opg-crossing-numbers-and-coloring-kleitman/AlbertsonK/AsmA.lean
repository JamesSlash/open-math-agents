/-
# Assembly, part A: arc systems give drawings; witness counting; route list lemmas
-/
import AlbertsonK.Route
import AlbertsonK.Smooth

open Set Schoenflies OMA.S_opg_crossing_numbers_and_coloring AlbertsonComb

set_option linter.unusedSectionVars false

noncomputable section

namespace AlbertsonK

/-! ## Arc systems -/

section arcs
variable {W : Type*} [Fintype W] {K : SimpleGraph W} [Fintype K.edgeSet]

/-- Crossing pairs of an arc system. -/
def arcCr (A : K.edgeSet → Set Plane) (P : W → Plane) (src tgt : K.edgeSet → W) :
    Set (Sym2 K.edgeSet × Plane) :=
  {c | ¬ c.1.IsDiag ∧ ∀ e ∈ c.1, c.2 ∈ A e \ {P (src e), P (tgt e)}}

/-- An arc system with few crossing pairs gives an ordinary polygonal drawing with few crossings. -/
theorem drawing_of_arcs (P : W → Plane) (hP : Function.Injective P) (A : K.edgeSet → Set Plane)
    (src tgt : K.edgeSet → W) (hst : ∀ e, e.1 = s(src e, tgt e))
    (harc : ∀ e, IsArcBetween (A e) (P (src e)) (P (tgt e)))
    (hav : ∀ e k, P k ∈ A e → k = src e ∨ k = tgt e) (N : ℕ)
    (hN : (arcCr A P src tgt).encard ≤ N) :
    ∃ D' : OrdinaryPolygonalDrawing K, D'.crossingSet.card ≤ N := by
  choose f hf using harc
  have hfin : (arcCr A P src tgt).Finite := Set.finite_of_encard_le_coe hN
  have hint : ∀ e, f e '' Ioo 0 1 = A e \ {P (src e), P (tgt e)} := by
    intro e
    obtain ⟨-, hi, him, h0, h1⟩ := hf e
    have := openArc_eq_diff (f := f e) hi
    unfold openArc at this
    rw [this, him, h0, h1]
  let D : Drawing K :=
    { pos := fun k => ofP (P k)
      pos_inj := ofP_injective.comp hP
      arc := fun e => ofP ∘ f e
      arc_cont := fun e => continuous_ofP.comp_continuousOn (hf e).1
      arc_inj := fun e => ofP_injective.comp_injOn (hf e).2.1
      arc_ends := fun e => by
        simp only [Function.comp_apply, (hf e).2.2.2.1, (hf e).2.2.2.2, hst e, Sym2.map_mk]
      arc_avoids := fun e t ht => by
        rintro ⟨k, hk⟩
        have hm : f e t ∈ A e \ {P (src e), P (tgt e)} := by rw [← hint]; exact ⟨t, ht, rfl⟩
        have hk' : P k = f e t := ofP_injective hk
        rw [← hk'] at hm
        rcases hav e k hm.1 with rfl | rfl
        · exact hm.2 (Or.inl rfl)
        · exact hm.2 (Or.inr rfl)
      meet_finite := fun e e' hee => by
        refine ((hfin.image Prod.snd).image ofP).subset ?_
        rintro z ⟨⟨s, hs, rfl⟩, ⟨t, ht, hst'⟩⟩
        have h1 : f e s ∈ A e \ {P (src e), P (tgt e)} := by rw [← hint]; exact ⟨s, hs, rfl⟩
        have h2 : f e' t ∈ A e' \ {P (src e'), P (tgt e')} := by rw [← hint]; exact ⟨t, ht, rfl⟩
        rw [show f e' t = f e s from ofP_injective hst'] at h2
        refine ⟨f e s, ⟨(s(e, e'), f e s), ⟨fun h => hee (Sym2.mk_isDiag_iff.mp h), ?_⟩, rfl⟩, rfl⟩
        intro g hg
        rcases Sym2.mem_iff.mp hg with rfl | rfl
        · exact h1
        · exact h2 }
  obtain ⟨D', hD'⟩ := OMA.AlbertsonFoundations.exists_ordinary_le D
  refine ⟨D', ?_⟩
  have : crossingCount D ≤ N := by
    unfold crossingCount
    refine le_trans (Set.encard_le_encard ?_) ((Set.encard_image_le
      (fun c : Sym2 K.edgeSet × Plane => (c.1, ofP c.2)) _).trans hN)
    rintro ⟨p, z⟩ ⟨hd, hc⟩
    have : ∀ e ∈ p, z ∈ ofP '' (A e \ {P (src e), P (tgt e)}) := by
      intro e he
      have := hc e he
      simp only [arcInterior, D] at this
      rwa [image_comp, hint] at this
    induction p using Sym2.ind with
    | h e e' =>
    obtain ⟨y, hy, rfl⟩ := this e (Sym2.mem_mk_left _ _)
    obtain ⟨y', hy', hyy⟩ := this e' (Sym2.mem_mk_right _ _)
    rw [ofP_injective hyy] at hy'
    refine ⟨(s(e, e'), y), ⟨hd, fun g hg => ?_⟩, rfl⟩
    rcases Sym2.mem_iff.mp hg with rfl | rfl
    · exact hy
    · exact hy'
  exact_mod_cast hD'.trans this

end arcs

/-! ## Witness counting -/

theorem encard_le_of_witness {α β : Type*} (S : Set α) (T : Finset β) (rel : α → β → Prop)
    (hex : ∀ a ∈ S, ∃ b ∈ T, rel a b)
    (hinj : ∀ a ∈ S, ∀ a' ∈ S, ∀ b, rel a b → rel a' b → a = a') : S.encard ≤ T.card := by
  classical
  rcases S.eq_empty_or_nonempty with he | ⟨a0, ha0⟩
  · simp [he]
  obtain ⟨b0, -, -⟩ := hex a0 ha0
  have : Nonempty β := ⟨b0⟩
  choose! φ hφT hφr using hex
  have hi : InjOn φ S := fun a ha a' ha' h => hinj a ha a' ha' (φ a) (hφr a ha) (h ▸ hφr a' ha')
  rw [← hi.encard_image, ← Set.encard_coe_eq_coe_finsetCard]
  exact Set.encard_le_encard (by rintro _ ⟨a, ha, rfl⟩; exact hφT a ha)

lemma sym2_eq_of_mem {α : Type*} {p p' : Sym2 α} (hd : ¬ p'.IsDiag) (h : ∀ e ∈ p', e ∈ p) :
    p' = p := by
  induction p' using Sym2.ind with
  | h a b =>
  have hab : a ≠ b := fun e => hd (Sym2.mk_isDiag_iff.mpr e)
  exact ((Sym2.mem_and_mem_iff hab).mp ⟨h a (Sym2.mem_mk_left _ _), h b (Sym2.mem_mk_right _ _)⟩).symm

/-- Two non-diagonal pairs whose members map (injectively) into the same two values agree. -/
lemma sym2_of_two {α β : Type*} {φ : α → β} (hφ : Function.Injective φ) {p p' : Sym2 α}
    (hd : ¬ p.IsDiag) (hd' : ¬ p'.IsDiag) {A B : β} (hp : ∀ e ∈ p, φ e = A ∨ φ e = B)
    (hp' : ∀ e ∈ p', φ e = A ∨ φ e = B) : p' = p := by
  refine sym2_eq_of_mem hd' fun e he => ?_
  induction p using Sym2.ind with
  | h a b =>
  have hab : a ≠ b := fun e => hd (Sym2.mk_isDiag_iff.mpr e)
  have ha := hp a (Sym2.mem_mk_left _ _)
  have hb := hp b (Sym2.mem_mk_right _ _)
  have hne : φ a ≠ φ b := fun h => hab (hφ h)
  rcases hp' e he with h | h <;> rcases ha with ha | ha <;> rcases hb with hb | hb
  all_goals first
    | exact absurd (ha.trans hb.symm) hne
    | exact Sym2.mem_iff.mpr (Or.inl (hφ (h.trans ha.symm)))
    | exact Sym2.mem_iff.mpr (Or.inr (hφ (h.trans hb.symm)))

/-! ## Lists -/

section lists
variable {V : Type*} [DecidableEq V]

lemma ledges_mem : ∀ {l : List V} {g : Sym2 V} {v : V}, g ∈ ledges l → v ∈ g → v ∈ l
  | [], _, _, h, _ => by simp [ledges] at h
  | [_], _, _, h, _ => by simp [ledges] at h
  | a :: b :: rest, g, v, h, hv => by
    simp only [ledges, List.mem_cons] at h
    rcases h with rfl | h
    · rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp
    · exact List.mem_cons_of_mem _ (ledges_mem h hv)

lemma infix_pair_ledges : ∀ {l : List V} {a b : V}, [a, b] <:+: l → s(a, b) ∈ ledges l
  | [], _, _, h => by simpa using h.length_le
  | [_], _, _, h => by simpa using h.length_le
  | a' :: b' :: rest, a, b, h => by
    rcases List.infix_cons_iff.mp h with h | h
    · obtain ⟨t, ht⟩ := h
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
      obtain ⟨rfl, rfl, -⟩ := ht
      simp [ledges]
    · simp only [ledges, List.mem_cons]; exact Or.inr (infix_pair_ledges h)

lemma infix_triple {l : List V} {x w y : V} (h : [x, w, y] <:+: l) : [x, w] <:+: l ∧ [w, y] <:+: l :=
  ⟨(List.IsPrefix.isInfix ⟨[y], rfl⟩).trans h, (List.IsSuffix.isInfix ⟨[x], rfl⟩).trans h⟩

lemma mid_inner {l : List V} {x w y : V} (h : [x, w, y] <:+: l) : w ∈ AlbertsonComb.inner l := by
  obtain ⟨s, t, rfl⟩ := h
  unfold AlbertsonComb.inner
  rcases s with _ | ⟨a, s⟩
  · simp
  · simp only [List.cons_append, List.tail_cons, List.append_assoc]
    rw [show s ++ x :: w :: y :: ([] ++ t) = (s ++ [x]) ++ (w :: y :: t) by simp,
      List.dropLast_append_of_ne_nil (by simp)]
    simp

lemma triple_unique {l : List V} (hn : l.Nodup) {x w y x' y' : V} (h : [x, w, y] <:+: l)
    (h' : [x', w, y'] <:+: l) : x = x' ∧ y = y' := by
  obtain ⟨s, t, rfl⟩ := h
  obtain ⟨s', t', e⟩ := h'
  have key : ∀ (s : List V) (x y : V) (t : List V), (s ++ [x, w, y] ++ t).Nodup →
      (s ++ [x, w, y] ++ t).idxOf w = s.length + 1 := by
    intro s x y t hn
    have hws : w ∉ s := by
      intro hw; simp only [List.append_assoc] at hn
      exact (List.nodup_append.mp hn).2.2 w hw w (by simp) rfl
    have hwx : x ≠ w := by
      intro hxw; subst hxw
      simp only [List.append_assoc] at hn
      have := (List.nodup_append.mp hn).2.1
      simp at this
    rw [List.append_assoc, List.idxOf_append_of_notMem hws, List.cons_append,
      List.idxOf_cons_ne _ hwx]
    simp
  have h1 := key s x y t hn
  have h2 := key s' x' y' t' (e ▸ hn)
  rw [e] at h2
  have hl : s'.length = s.length := by omega
  rw [List.append_assoc, List.append_assoc] at e
  obtain ⟨-, e2⟩ := List.append_inj e hl
  simp only [List.cons_append, List.cons.injEq] at e2
  exact ⟨e2.1.symm, e2.2.2.1.symm⟩

/-- Edges of `l` at `w`. -/
def edS (l : List V) (w : V) : Finset (Sym2 V) := (ledges l).toFinset.filter (w ∈ ·)

lemma edS_card : ∀ {l : List V} (w : V), l.Nodup →
    (edS l w).card ≤ 2 ∧ (l.head? = some w → (edS l w).card ≤ 1) ∧
      (l.getLast? = some w → (edS l w).card ≤ 1)
  | [], w, _ => by simp [edS, ledges]
  | [_], w, _ => by simp [edS, ledges]
  | a :: b :: rest, w, hn => by
    have hsplit : edS (a :: b :: rest) w ⊆ (if w ∈ s(a, b) then {s(a, b)} else ∅) ∪ edS (b :: rest) w := by
      intro g hg
      simp only [edS, Finset.mem_filter, List.mem_toFinset, ledges, List.mem_cons] at hg
      rcases hg with ⟨rfl | hg, hw⟩
      · simp [hw]
      · exact Finset.mem_union_right _ (by simp [edS, hg, hw])
    have hc := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
    have ih := edS_card (l := b :: rest) w (List.nodup_cons.mp hn).2
    have hempty : w ∉ b :: rest → edS (b :: rest) w = ∅ := by
      intro hw; ext g
      simp only [edS, Finset.mem_filter, List.mem_toFinset, Finset.notMem_empty, iff_false, not_and]
      exact fun hg hwg => hw (ledges_mem hg hwg)
    have ha : a ∉ b :: rest := (List.nodup_cons.mp hn).1
    by_cases hwa : w = a
    · subst hwa
      rw [hempty ha] at hc
      have : (if w ∈ s(w, b) then ({s(w, b)} : Finset (Sym2 V)) else ∅).card ≤ 1 := by
        split_ifs <;> simp
      simp only [Finset.card_empty, add_zero] at hc
      exact ⟨by omega, fun _ => by omega, fun _ => by omega⟩
    by_cases hwb : w = b
    · subst hwb
      have h1 : (if w ∈ s(a, w) then ({s(a, w)} : Finset (Sym2 V)) else ∅).card ≤ 1 := by
        split_ifs <;> simp
      refine ⟨by have := ih.2.1 (by simp); omega, fun h => absurd (by simpa using h) (Ne.symm hwa), ?_⟩
      intro hl
      rcases rest with _ | ⟨c, rest⟩
      · simp only [edS, ledges, List.toFinset_cons, List.toFinset_nil, insert_empty_eq] at hc ⊢
        exact (Finset.card_filter_le _ _).trans (by simp)
      · exfalso
        have hb : w ∉ c :: rest := (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1
        apply hb
        have : (c :: rest).getLast? = some w := by simpa using hl
        exact List.mem_of_getLast? this
    · have h0 : (if w ∈ s(a, b) then ({s(a, b)} : Finset (Sym2 V)) else ∅) = ∅ := by
        rw [if_neg]; simp only [Sym2.mem_iff, not_or]; exact ⟨hwa, hwb⟩
      rw [h0, Finset.card_empty, zero_add] at hc
      refine ⟨hc.trans ih.1, fun h => absurd (by simpa using h : a = w).symm hwa,
        fun h => hc.trans (ih.2.2 (by simpa using h))⟩

end lists

end AlbertsonK

#print axioms AlbertsonK.drawing_of_arcs
#print axioms AlbertsonK.edS_card
#print axioms AlbertsonK.triple_unique
