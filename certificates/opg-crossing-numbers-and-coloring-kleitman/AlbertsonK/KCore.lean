/-
# From parity data `KP` to Kleitman's bound

`KP α` records the parity-level data of a good drawing of K_{5,n}; `KP.toKD` produces the
abstract data `KD α` (the core field via the finite check `coreOK_all`), hence `KP.bound`.
-/
import AlbertsonK.KCoreChk

open Finset AlbertsonK.KTab

namespace AlbertsonK

structure KP (α : Type*) where
  π : α → Fin 24
  γ : ℕ → α → ℕ
  γinj : ∀ i, Function.Injective (γ i)
  X : α → α → ℕ → ℕ
  Xsymm : ∀ u v q, X u v q = X v u q
  lawW : ∀ u v, u ≠ v → ∀ t < 10, (X u v (tq t).1 + X u v (tq t).2.1 + X u v (tq t).2.2) % 2 =
    if bit (ov (π u)) t = bit (ov (π v)) t then 1 else 0
  lawB : ∀ q < 10, ∀ u v w, u ≠ v → u ≠ w → v ≠ w →
    (X u v q + X u w q + X v w q) % 2 =
      if cycN (γ (bi q) u) (γ (bi q) v) (γ (bi q) w) = cycN (γ (bj q) u) (γ (bj q) v) (γ (bj q) w)
      then 1 else 0

lemma valid4 (w x y z : ℕ) (h1 : w ≠ x) (h2 : w ≠ y) (h3 : w ≠ z) (h4 : x ≠ y) (h5 : x ≠ z)
    (h6 : y ≠ z) : Vp.contains [cycN w x y, cycN w x z, cycN w y z, cycN x y z] = true := by
  rcases Nat.lt_or_gt_of_ne h1 with a | a <;> rcases Nat.lt_or_gt_of_ne h2 with b | b <;>
  rcases Nat.lt_or_gt_of_ne h3 with c | c <;> rcases Nat.lt_or_gt_of_ne h4 with d | d <;>
  rcases Nat.lt_or_gt_of_ne h5 with e | e <;> rcases Nat.lt_or_gt_of_ne h6 with f | f <;>
  first
  | omega
  | simp [cycN, Vp, a, b, c, d, e, f, lt_asymm a, lt_asymm b, lt_asymm c, lt_asymm d,
      lt_asymm e, lt_asymm f]

/-- Rank among six values. -/
def rk (h : ℕ → ℕ) (a : ℕ) : ℕ := ((range 6).filter (fun b => h b < h a)).card

lemma rk_mono (h : ℕ → ℕ) {a b : ℕ} (ha : a < 6) (hab : h a < h b) : rk h a < rk h b := by
  apply card_lt_card
  refine ⟨fun c hc => ?_, fun hsub => ?_⟩
  · simp only [mem_filter] at hc ⊢; exact ⟨hc.1, hc.2.trans hab⟩
  · have hm : a ∈ (range 6).filter (fun c => h c < h b) := by simp [ha, hab]
    have := hsub hm; simp at this

lemma rk_lt_iff (h : ℕ → ℕ) (hinj : ∀ a < 6, ∀ b < 6, h a = h b → a = b) {a b : ℕ}
    (ha : a < 6) (hb : b < 6) : h a < h b ↔ rk h a < rk h b := by
  refine ⟨rk_mono h ha, fun hlt => ?_⟩
  rcases lt_trichotomy (h a) (h b) with c | c | c
  · exact c
  · rw [hinj a ha b hb c] at hlt; exact absurd hlt (lt_irrefl _)
  · exact absurd hlt (not_lt.2 (rk_mono h hb c).le)

lemma rk_lt6 (h : ℕ → ℕ) {a : ℕ} (ha : a < 6) : rk h a < 6 := by
  have : ((range 6).filter (fun b => h b < h a)) ⊂ range 6 := by
    refine ⟨filter_subset _ _, fun hsub => ?_⟩
    have := hsub (mem_range.2 ha); simp at this
  have h := card_lt_card this; rw [card_range] at h; exact h

lemma cycN_rk (h : ℕ → ℕ) (hinj : ∀ a < 6, ∀ b < 6, h a = h b → a = b) {a b c : ℕ}
    (ha : a < 6) (hb : b < 6) (hc : c < 6) :
    cycN (h a) (h b) (h c) = cycN (rk h a) (rk h b) (rk h c) := by
  simp only [cycN, rk_lt_iff h hinj ha hb, rk_lt_iff h hinj hb hc, rk_lt_iff h hinj hc ha]

theorem rot6 : ∀ x < 6, ∀ y < 6, ∀ z < 6, ∀ t < 6,
    cycN x y z = cycN ((x + 6 - t) % 6) ((y + 6 - t) % 6) ((z + 6 - t) % 6) := by decide

set_option maxRecDepth 100000 in
theorem sig_mem_b : ((List.range 6).all fun v1 => (List.range 6).all fun v2 =>
    (List.range 6).all fun v3 => (List.range 6).all fun v4 => (List.range 6).all fun v5 =>
      !([0, v1, v2, v3, v4, v5].Nodup) || sig120.contains [0, v1, v2, v3, v4, v5]) = true := by
  decide +kernel

lemma sig_mem (v : ℕ → ℕ) (h0 : v 0 = 0) (hlt : ∀ a < 6, v a < 6)
    (hinj : ∀ a < 6, ∀ b < 6, v a = v b → a = b) :
    [v 0, v 1, v 2, v 3, v 4, v 5] ∈ sig120 := by
  have := sig_mem_b
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, List.contains_iff_mem] at this
  rcases this _ (hlt 1 (by omega)) _ (hlt 2 (by omega)) _ (hlt 3 (by omega)) _ (hlt 4 (by omega))
    _ (hlt 5 (by omega)) with h | h
  · exfalso; apply h
    rw [← h0]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true]
    simp only [not_or]
    repeat' constructor
    all_goals (intro hc; have := hinj _ (by omega) _ (by omega) hc; omega)
  · rw [h0]; exact h

namespace KP

variable {α : Type*} (P : KP α)

def y (u v : α) : ℕ := ∑ q ∈ range 10, P.X u v q

lemma law_pm {u v : α} (h : u ≠ v) : lawE (E (P.π u) (P.π v)) (pm (P.X u v)) = true :=
  lawE_pm _ _ _ (P.lawW u v h)

lemma ge {u v : α} (h : u ≠ v) : Dt (P.π u) (P.π v) ≤ P.y u v := by
  obtain ⟨h1, _, _⟩ := sols _ _ (E_mem _ _) (pm_lt _) (P.law_pm h)
  exact h1.trans (wt_le _)

lemma par {u v : α} (h : u ≠ v) : P.y u v % 2 = Dt (P.π u) (P.π v) % 2 := by
  obtain ⟨_, h2, _⟩ := sols _ _ (E_mem _ _) (pm_lt _) (P.law_pm h)
  rw [y, wt_par]; exact h2

lemma y_symm (u v : α) : P.y u v = P.y v u := by
  unfold y; exact sum_congr rfl fun q _ => P.Xsymm u v q

lemma pm_mem {u v : α} (h : u ≠ v) (b : ℕ) (hb : P.y u v ≤ ylim b) :
    pm (P.X u v) ∈ (solE (E (P.π u) (P.π v))).filter (fun p => decide (wt p ≤ ylim b)) := by
  obtain ⟨_, _, h3⟩ := sols _ _ (E_mem _ _) (pm_lt _) (P.law_pm h)
  have hw := (wt_le (P.X u v)).trans hb
  have hy2 : ylim b ≤ 2 := by unfold ylim; split_ifs <;> omega
  rw [List.mem_filter]; exact ⟨h3 (hw.trans hy2), by simpa using hw⟩

theorem WPl_prop : ∀ ab ∈ WPl, ab.1 < ab.2 ∧ ab.2 < 6 := by decide
theorem W4l_prop : ∀ S ∈ W4l, S.1 < S.2.1 ∧ S.2.1 < S.2.2.1 ∧ S.2.2.1 < S.2.2.2 ∧ S.2.2.2 < 6 := by
  decide
theorem pidx6_prop : ∀ a < 6, ∀ b < 6, a ≠ b → WPl.getD (pidx6 a b) (0, 0) = (min a b, max a b) := by
  decide
theorem pidx6_lt : ∀ a < 6, ∀ b < 6, a ≠ b → pidx6 a b < WPl.length := by decide

lemma bi_bj {q : ℕ} (hq : q < 4) : bi q = 0 ∧ bj q = q + 1 := by
  interval_cases q <;> decide

theorem xor_lem : ∀ x y : Bool, (x ^^ !(decide ((if x = y then 1 else 0) = 1))) = y := by decide

/-- **The K_{5,6} core is infeasible.** -/
theorem core (f : Fin 6 → α) (hf : Function.Injective f)
    (h2 : ∀ a b : Fin 6, a < 5 → b < 5 → a ≠ b → P.y (f a) (f b) = 2)
    (h1 : ∀ a : Fin 6, a < 5 → P.y (f a) (f 5) = 1) : False := by
  classical
  set ρ := P.π (f 5) with hρ
  set L := N1 ρ with hL
  have hdt : ∀ a : Fin 6, a < 5 → Dt ρ (P.π (f a)) = 1 := by
    intro a ha
    have hne : f a ≠ f 5 := fun h => by have := hf h; rw [this] at ha; exact absurd ha (by decide)
    have g1 := P.ge hne; have g2 := P.par hne; rw [h1 a ha, ← hρ] at g1 g2
    rw [Dt_symm]; omega
  have hinj5 : ∀ a b : Fin 6, a < 5 → b < 5 → P.π (f a) = P.π (f b) → a = b := by
    intro a b ha hb he
    by_contra hab
    have hne : f a ≠ f b := fun h => hab (hf h)
    have := P.ge hne; rw [he, Dt_self, h2 a b ha hb hab] at this; omega
  -- the five rotations are exactly `N1 ρ`
  have himg : ((univ.filter (· < (5 : Fin 6))).image (fun a => P.π (f a))) = L.toFinset := by
    apply eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hr
      rw [mem_filter] at ha
      rw [List.mem_toFinset]; exact mem_N1 (hdt a ha.2)
    · rw [List.toFinset_card_of_nodup (N1_nodup _), N1_len, card_image_of_injOn]
      · decide
      · intro a ha b hb he
        exact hinj5 a b (mem_filter.1 ha).2 (mem_filter.1 hb).2 he
  have hex : ∀ i < 5, ∃ b : Fin 6, b < 5 ∧ P.π (f b) = L.getD i 0 := by
    intro i hi
    have hmem : L.getD i 0 ∈ L.toFinset := by
      rw [List.mem_toFinset, List.getD_eq_getElem _ _ (by rw [hL, N1_len]; exact hi)]
      exact List.getElem_mem _
    rw [← himg] at hmem
    obtain ⟨b, hb, he⟩ := mem_image.1 hmem
    exact ⟨b, (mem_filter.1 hb).2, he⟩
  choose σ hσ5 hσ using hex
  let G : ℕ → α := fun a => if h : a < 5 then f (σ a h) else f 5
  have hG5 : G 5 = f 5 := by simp [G]
  have hGπ : ∀ a (h : a < 5), P.π (G a) = L.getD a 0 := by
    intro a h; simp only [G, dif_pos h]; exact hσ a h
  have hGinj : ∀ a < 6, ∀ b < 6, G a = G b → a = b := by
    have hnd := N1_nodup ρ
    intro a ha b hb he
    by_cases ha5 : a < 5 <;> by_cases hb5 : b < 5
    · have := congrArg P.π he
      rw [hGπ a ha5, hGπ b hb5, List.getD_eq_getElem _ _ (by rw [hL, N1_len]; exact ha5),
        List.getD_eq_getElem _ _ (by rw [hL, N1_len]; exact hb5)] at this
      exact (hnd.getElem_inj_iff).1 this
    · exfalso; simp only [G, dif_pos ha5, dif_neg hb5] at he
      have := hf he; have := hσ5 a ha5; rw [‹σ a ha5 = 5›] at this; exact absurd this (by decide)
    · exfalso; simp only [G, dif_neg ha5, dif_pos hb5] at he
      have := hf he; have := hσ5 b hb5; rw [← ‹(5 : Fin 6) = σ b hb5›] at this
      exact absurd this (by decide)
    · omega
  have hy : ∀ a < 6, ∀ b < 6, a < b → P.y (G a) (G b) ≤ ylim b := by
    intro a ha b hb hab
    by_cases hb5 : b < 5
    · have ha5 : a < 5 := by omega
      simp only [G, dif_pos ha5, dif_pos hb5]
      have hne : σ a ha5 ≠ σ b hb5 := fun h =>
        absurd (hGinj a ha b hb (by simp only [G, dif_pos ha5, dif_pos hb5, h])) (by omega)
      rw [h2 _ _ (hσ5 a ha5) (hσ5 b hb5) hne]; unfold ylim; rw [if_neg (by omega)]
    · have hb' : b = 5 := by omega
      subst hb'
      simp only [G, dif_pos (show a < 5 by omega), dif_neg (lt_irrefl 5)]
      rw [h1 _ (hσ5 a _)]; simp [ylim]
  set rs := L ++ [ρ] with hrs
  have hrsG : ∀ a < 6, rs.getD a 0 = P.π (G a) := by
    intro a ha
    by_cases ha5 : a < 5
    · rw [hGπ a ha5, hrs, List.getD_append _ _ _ _ (by rw [hL, N1_len]; exact ha5)]
    · have : a = 5 := by omega
      subst this
      rw [hG5, hrs, List.getD_append_right _ _ _ _ (by rw [hL, N1_len])]
      simp [hL, N1_len, hρ]
  -- the parity vectors
  set ps := WPl.map (fun ab => pm (P.X (G ab.1) (G ab.2))) with hps
  have hpsmem : ps ∈ (choiceL rs).sections := by
    rw [List.mem_sections, hps, choiceL, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
      List.forall₂_same]
    intro ab hab
    obtain ⟨h1', h2'⟩ := WPl_prop ab hab
    rw [hrsG _ (by omega), hrsG _ h2']
    exact P.pm_mem (fun h => by have := hGinj _ (by omega) _ h2' h; omega) _
      (hy _ (by omega) _ h2' h1')
  have hpsget : ∀ a < 6, ∀ b < 6, a ≠ b → ps.getD (pidx6 a b) 0 = pm (P.X (G a) (G b)) := by
    intro a ha b hb hab
    have hl := pidx6_lt a ha b hb hab
    rw [hps, List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map]
    have := pidx6_prop a ha b hb hab
    rw [List.getD_eq_getElem _ _ hl] at this
    rw [this]
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · simp [min_eq_left h.le, max_eq_right h.le]
    · simp only [min_eq_right h.le, max_eq_left h.le]
      congr 1; funext q; exact P.Xsymm _ _ q
  -- the cyclic order at black 0
  set h0 : ℕ → ℕ := fun a => P.γ 0 (G a) with hh0
  have h0inj : ∀ a < 6, ∀ b < 6, h0 a = h0 b → a = b :=
    fun a ha b hb he => hGinj a ha b hb (P.γinj 0 he)
  set v : ℕ → ℕ := fun a => (rk h0 a + 6 - rk h0 0) % 6 with hv
  have hrk6 : ∀ a < 6, rk h0 a < 6 := fun a ha => rk_lt6 h0 ha
  have hrkinj : ∀ a < 6, ∀ b < 6, rk h0 a = rk h0 b → a = b := by
    intro a ha b hb he
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun h => hne (h0inj a ha b hb h)) with c | c
    · have := (rk_lt_iff h0 h0inj ha hb).1 c; omega
    · have := (rk_lt_iff h0 h0inj hb ha).1 c; omega
  have hvinj : ∀ a < 6, ∀ b < 6, v a = v b → a = b := by
    intro a ha b hb he
    apply hrkinj a ha b hb
    have := hrk6 a ha; have := hrk6 b hb; have := hrk6 0 (by omega)
    simp only [hv] at he; omega
  set sl := [v 0, v 1, v 2, v 3, v 4, v 5] with hsl
  have hslmem : sl ∈ sig120 :=
    sig_mem v (by simp [hv]) (fun a _ => Nat.mod_lt _ (by omega)) hvinj
  have hslget : ∀ a < 6, sl.getD a 0 = v a := by
    intro a ha; interval_cases a <;> rfl
  have ho0 : ∀ a < 6, ∀ b < 6, ∀ c < 6, o0 sl a b c = cycN (h0 a) (h0 b) (h0 c) := by
    intro a ha b hb c hc
    rw [o0, hslget a ha, hslget b hb, hslget c hc, cycN_rk h0 h0inj ha hb hc]
    exact (rot6 _ (hrk6 a ha) _ (hrk6 b hb) _ (hrk6 c hc) _ (hrk6 0 (by omega))).symm
  -- each pattern is a cyclic order
  have hoj : ∀ q < 4, ∀ a < 6, ∀ b < 6, ∀ c < 6, a ≠ b → a ≠ c → b ≠ c →
      (o0 sl a b c ^^ cb ps q a b c) =
        cycN (P.γ (q + 1) (G a)) (P.γ (q + 1) (G b)) (P.γ (q + 1) (G c)) := by
    intro q hq a ha b hb c hc hab hac hbc
    obtain ⟨hbi, hbj⟩ := bi_bj hq
    have hlaw := P.lawB q (by omega) (G a) (G b) (G c)
      (fun h => hab (hGinj _ ha _ hb h)) (fun h => hac (hGinj _ ha _ hc h))
      (fun h => hbc (hGinj _ hb _ hc h))
    rw [hbi, hbj] at hlaw
    rw [cb, hpsget a ha b hb hab, hpsget a ha c hc hac, hpsget b hb c hc hbc,
      bit_pm _ (by omega), bit_pm _ (by omega), bit_pm _ (by omega), xor3, ho0 a ha b hb c hc]
    simp only [hlaw]
    exact xor_lem _ _
  have hpat : ∀ q < 4, ∀ S ∈ W4l, patOK sl ps q S = true := by
    intro q hq S hS
    obtain ⟨s1, s2, s3, s4⟩ := W4l_prop S hS
    simp only [patOK]
    rw [hoj q hq _ (by omega) _ (by omega) _ (by omega) (by omega) (by omega) (by omega),
      hoj q hq _ (by omega) _ (by omega) _ (by omega) (by omega) (by omega) (by omega),
      hoj q hq _ (by omega) _ (by omega) _ (by omega) (by omega) (by omega) (by omega),
      hoj q hq _ (by omega) _ (by omega) _ (by omega) (by omega) (by omega) (by omega)]
    have hd : ∀ a < 6, ∀ b < 6, a ≠ b → P.γ (q + 1) (G a) ≠ P.γ (q + 1) (G b) :=
      fun a ha b hb hab h => hab (hGinj a ha b hb (P.γinj _ h))
    apply valid4 <;> apply hd <;> omega
  -- contradiction with the finite check
  have hchk := coreOK_all
  simp only [F24, List.all_eq_true, List.mem_finRange, true_implies] at hchk
  have := hchk ρ
  simp only [coreOK, List.all_eq_true, List.any_eq_true, Bool.not_eq_true'] at this
  obtain ⟨q, hq, S, hS, hbad⟩ := this ps hpsmem sl hslmem
  have hq4 : q < 4 := by simp at hq; omega
  rw [hpat q hq4 S hS] at hbad
  exact absurd hbad (by decide)

/-- The abstract data of a parity-level drawing. -/
def toKD [DecidableEq α] : KD α where
  π := P.π
  y := P.y
  symm := P.y_symm
  ge := fun _ _ h => P.ge h
  par := fun _ _ h => P.par h
  core := P.core

/-- **Kleitman's bound from parity data.** -/
theorem bound [DecidableEq α] (A : Finset α) : 2 * Z5k A.card ≤ P.toKD.T A :=
  P.toKD.bound A

end KP

end AlbertsonK

#print axioms AlbertsonK.KP.bound
