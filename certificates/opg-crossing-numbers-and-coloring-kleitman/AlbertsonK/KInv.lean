/-
# Generic translations and the symmetry of translated crossing counts

`Gev P`: `P δ` holds for all small `δ` off finitely many lines.  Such properties are closed
under finite conjunction and `δ ↦ -δ`, and some `δ` satisfies them (`KGen.exists_good`).

**Invariance.**  For arcs `e, f` whose ends avoid each other, `PX δ e f ≡ PX (-δ) e f (mod 2)`.
Proof: close `e` and `f` by two-segment detours through generic far points `W`, `W'`; the
closed curves cross evenly, and every crossing count other than `PX` is stable under small
translations.
-/
import AlbertsonK.KK23

open Set Filter Topology Schoenflies

noncomputable section

namespace AlbertsonK

/-! ### Generic eventual properties -/

def Gev (P : Plane → Prop) : Prop :=
  ∃ L : List (Plane × Plane), (∀ x ∈ L, x.1 ≠ x.2) ∧ ∀ᶠ δ in 𝓝 (0 : Plane), GenL L δ → P δ

lemma Gev.mono {P Q : Plane → Prop} (h : Gev P) (hPQ : ∀ δ, P δ → Q δ) : Gev Q := by
  obtain ⟨L, hL, h⟩ := h
  exact ⟨L, hL, h.mono fun δ h' g => hPQ δ (h' g)⟩

lemma Gev.and {P Q : Plane → Prop} (h1 : Gev P) (h2 : Gev Q) : Gev (fun δ => P δ ∧ Q δ) := by
  obtain ⟨L1, hL1, h1⟩ := h1
  obtain ⟨L2, hL2, h2⟩ := h2
  refine ⟨L1 ++ L2, fun x hx => ?_, ?_⟩
  · rcases List.mem_append.1 hx with h | h
    · exact hL1 x h
    · exact hL2 x h
  · filter_upwards [h1, h2] with δ k1 k2 g
    exact ⟨k1 fun x hx => g x (List.mem_append_left _ hx),
      k2 fun x hx => g x (List.mem_append_right _ hx)⟩

lemma Gev.of_ev {P : Plane → Prop} (h : ∀ᶠ δ in 𝓝 (0 : Plane), P δ) : Gev P :=
  ⟨[], by simp, h.mono fun _ h _ => h⟩

lemma Gev.genL {L : List (Plane × Plane)} (hL : ∀ x ∈ L, x.1 ≠ x.2) : Gev (GenL L) :=
  ⟨L, hL, Eventually.of_forall fun _ h => h⟩

lemma Gev.exists {P : Plane → Prop} (h : Gev P) : ∃ δ, P δ := by
  obtain ⟨L, hL, h⟩ := h
  obtain ⟨δ, h1, h2⟩ := exists_good L hL h
  exact ⟨δ, h1 h2⟩

lemma Gev.list {α : Type*} (I : List α) {P : α → Plane → Prop} (h : ∀ i ∈ I, Gev (P i)) :
    Gev (fun δ => ∀ i ∈ I, P i δ) := by
  induction I with
  | nil => exact Gev.of_ev (Eventually.of_forall fun _ i hi => by simp at hi)
  | cons a I ih =>
    refine (Gev.and (h a (by simp)) (ih fun i hi => h i (by simp [hi]))).mono fun δ ⟨h1, h2⟩ i hi => ?_
    rcases List.mem_cons.1 hi with rfl | hi
    · exact h1
    · exact h2 i hi

lemma Gev.finset {α : Type*} (I : Finset α) {P : α → Plane → Prop} (h : ∀ i ∈ I, Gev (P i)) :
    Gev (fun δ => ∀ i ∈ I, P i δ) :=
  (Gev.list I.toList fun i hi => h i (Finset.mem_toList.1 hi)).mono fun δ h' i hi =>
    h' i (Finset.mem_toList.2 hi)

lemma o_neg3 (a b δ : Plane) : o (-a) (-b) δ = o a b (-δ) := by
  simp only [o, PiLp.neg_apply]; ring

lemma ev_neg {P : Plane → Prop} (h : ∀ᶠ δ in 𝓝 (0 : Plane), P δ) : ∀ᶠ δ in 𝓝 (0 : Plane), P (-δ) := by
  have : Tendsto (fun δ : Plane => -δ) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : Plane))
  exact this.eventually h

lemma Gev.neg {P : Plane → Prop} (h : Gev P) : Gev (fun δ => P (-δ)) := by
  obtain ⟨L, hL, h⟩ := h
  refine ⟨L.map fun x => (-x.1, -x.2), fun x hx => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact fun e => hL y hy (neg_inj.1 e)
  · filter_upwards [ev_neg h] with δ k g
    exact k fun x hx => by
      have := g _ (List.mem_map.2 ⟨x, hx, rfl⟩)
      rwa [o_neg3] at this

/-! ### Line lists for the nondegeneracy conditions -/

def ndL (S T : List (Plane × Plane)) : List (Plane × Plane) :=
  S.flatMap fun s => T.flatMap fun t =>
    [(s.1 - t.1, s.2 - t.1), (s.1 - t.2, s.2 - t.2), (s.1 - t.1, s.1 - t.2), (s.2 - t.1, s.2 - t.2)]

lemma ndL_nd {S T : List (Plane × Plane)} (hS : ∀ s ∈ S, s.1 ≠ s.2) (hT : ∀ t ∈ T, t.1 ≠ t.2) :
    ∀ x ∈ ndL S T, x.1 ≠ x.2 := by
  intro x hx
  simp only [ndL, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨s, hs, t, ht, hx⟩ := hx
  rcases hx with rfl | rfl | rfl | rfl <;> simp only [ne_eq, sub_left_inj, sub_right_inj]
  · exact hS s hs
  · exact hS s hs
  · exact fun e => hT t ht e
  · exact fun e => hT t ht e

lemma ND_of_GenL {S T : List (Plane × Plane)} {δ : Plane} (h : GenL (ndL S T) δ) :
    ND S (T.map (sh δ)) := by
  intro s hs t' ht'
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
  have g : ∀ x ∈ [(s.1 - t.1, s.2 - t.1), (s.1 - t.2, s.2 - t.2), (s.1 - t.1, s.1 - t.2),
      (s.2 - t.1, s.2 - t.2)], o x.1 x.2 δ ≠ 0 := fun x hx =>
    h x (by simp only [ndL, List.mem_flatMap]; exact ⟨s, hs, t, ht, hx⟩)
  have g1 := g _ (by simp : (s.1 - t.1, s.2 - t.1) ∈ _)
  have g2 := g _ (by simp : (s.1 - t.2, s.2 - t.2) ∈ _)
  have g3 := g _ (by simp : (s.1 - t.1, s.1 - t.2) ∈ _)
  have g4 := g _ (by simp : (s.2 - t.1, s.2 - t.2) ∈ _)
  simp only [sh]
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert g1 using 1; simp only [o, PiLp.add_apply, PiLp.sub_apply]; ring
  · convert g2 using 1; simp only [o, PiLp.add_apply, PiLp.sub_apply]; ring
  · convert g3 using 1; simp only [o, PiLp.add_apply, PiLp.sub_apply]; ring
  · convert g4 using 1; simp only [o, PiLp.add_apply, PiLp.sub_apply]; ring

def dirL (S : List (Plane × Plane)) : List (Plane × Plane) := S.map fun s => ((0 : Plane), s.2 - s.1)

lemma dirL_nd {S : List (Plane × Plane)} (hS : ∀ s ∈ S, s.1 ≠ s.2) : ∀ x ∈ dirL S, x.1 ≠ x.2 := by
  intro x hx
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
  exact fun e => hS s hs (sub_eq_zero.1 e.symm).symm

lemma cr2_of_GenL {S : List (Plane × Plane)} {δ : Plane} (h : GenL (dirL S) δ) :
    ∀ s ∈ S, cr2 (s.2 - s.1) δ ≠ 0 := fun s hs => by
  have := h _ (List.mem_map.2 ⟨s, hs, rfl⟩); rwa [o_zero_left] at this

/-! ### Stability -/

lemma o_mem_seg {a b z : Plane} (h : z ∈ segment ℝ a b) : o a b z = 0 := by
  rw [segment_eq_image] at h
  obtain ⟨l, -, rfl⟩ := h
  exact (o_line a b l a).2

lemma o_perm (x y w : Plane) : o x w y = - o x y w := by unfold o; ring

/-- A segment ending at a generic point is either disjoint from `s` or in general position. -/
lemma stab_cond {s1 s2 x W : Plane} (hx : x ∉ segment ℝ s1 s2) (hW1 : o s1 s2 W ≠ 0)
    (hW2 : o x W s1 ≠ 0) (hW3 : o x W s2 ≠ 0) :
    Disjoint (segment ℝ s1 s2) (segment ℝ x W) ∨
      (o s1 s2 x ≠ 0 ∧ o s1 s2 W ≠ 0 ∧ o x W s1 ≠ 0 ∧ o x W s2 ≠ 0) := by
  by_cases h : o s1 s2 x = 0
  · left
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have k1 := o_mem_seg hz1
    have hz2' := hz2
    rw [segment_eq_image] at hz2
    obtain ⟨l, hl, rfl⟩ := hz2
    rw [o_comb, h, mul_zero, zero_add] at k1
    rcases mul_eq_zero.1 k1 with k | k
    · subst k; apply hx; simpa using hz1
    · exact hW1 k
  · right; exact ⟨h, hW1, hW2, hW3⟩

/-- The stability condition for a pair of segments. -/
def SC (s t : Plane × Plane) : Prop :=
  Disjoint (segment ℝ s.1 s.2) (segment ℝ t.1 t.2) ∨
    (o s.1 s.2 t.1 ≠ 0 ∧ o s.1 s.2 t.2 ≠ 0 ∧ o t.1 t.2 s.1 ≠ 0 ∧ o t.1 t.2 s.2 ≠ 0)

lemma SC_symm {s t : Plane × Plane} (h : SC s t) : SC t s := by
  rcases h with h | ⟨h1, h2, h3, h4⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨h3, h4, h1, h2⟩

lemma ev_pair_inv {s t : Plane × Plane} (h : SC s t) :
    ∀ᶠ δ in 𝓝 (0 : Plane), xc s (sh δ t) = xc s (sh (-δ) t) := by
  rcases h with h | ⟨h1, h2, h3, h4⟩
  · filter_upwards [ev_disj h, ev_neg (ev_disj h)] with δ k1 k2
    rw [k1, k2]
  · filter_upwards [ev_stable h1 h2 h3 h4, ev_neg (ev_stable h1 h2 h3 h4)] with δ k1 k2
    rw [k1, k2]

lemma ev_IX_inv {S T : List (Plane × Plane)} (h : ∀ s ∈ S, ∀ t ∈ T, SC s t) :
    ∀ᶠ δ in 𝓝 (0 : Plane), IX S (T.map (sh δ)) = IX S (T.map (sh (-δ))) := by
  filter_upwards [ev_list S fun s hs => ev_list T fun t ht => ev_pair_inv (h s hs t ht)] with δ k
  unfold IX
  congr 1
  refine List.map_congr_left fun s hs => ?_
  rw [List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  simp only [Function.comp_apply, xn, k s hs t ht]

/-! ### Invariance -/

lemma sl_mem : ∀ {l : List Plane} {s : Plane × Plane}, s ∈ sl l → s.1 ∈ l ∧ s.2 ∈ l
  | [], s, h => by simp at h
  | [_], s, h => by simp at h
  | u :: v :: r, s, h => by
    rw [sl_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · obtain ⟨h1, h2⟩ := sl_mem h
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

lemma deg_path {l : List Plane} {a b : Plane} (ha : l.head? = some a) (hb : l.getLast? = some b)
    (p : Plane) : ((deg (sl l) p : ℕ) : ZMod 2) =
      ((if a = p then 1 else 0 : ℕ) : ZMod 2) + ((if b = p then 1 else 0 : ℕ) : ZMod 2) := by
  obtain ⟨u, rest, rfl⟩ : ∃ u rest, l = u :: rest := by
    cases l with
    | nil => simp at ha
    | cons u rest => exact ⟨u, rest, rfl⟩
  simp only [List.head?_cons, Option.some.injEq] at ha
  subst ha
  rw [deg_sl]
  rw [List.getLast?_eq_getLast (by simp), Option.some.injEq] at hb
  rw [hb]

lemma cyc_close {l : List Plane} {a b : Plane} (ha : l.head? = some a) (hb : l.getLast? = some b)
    (W : Plane) : Cyc (sl l ++ [(b, W), (a, W)]) := by
  intro p
  rw [deg_append, Nat.cast_add, deg_path ha hb p]
  simp only [deg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.cast_add]
  have k : ∀ x y z : ZMod 2, x + y + (y + z + (x + z + 0)) = 0 := by decide
  push_cast
  exact k _ _ _

theorem inv {e f : List Plane} {e0 el f0 fl : Plane} (he : ∀ s ∈ sl e, s.1 ≠ s.2)
    (hf : ∀ t ∈ sl f, t.1 ≠ t.2) (he0 : e.head? = some e0) (hel : e.getLast? = some el)
    (hf0 : f.head? = some f0) (hfl : f.getLast? = some fl)
    (h1 : e0 ∉ poly f) (h2 : el ∉ poly f) (h3 : f0 ∉ poly e) (h4 : fl ∉ poly e) :
    Gev (fun δ => ((PX δ e f : ℕ) : ZMod 2) = PX (-δ) e f) := by
  have mf : ∀ {v}, v ∈ f → v ∈ poly f := fun h => mem_poly_of_mem h
  have me : ∀ {v}, v ∈ e → v ∈ poly e := fun h => mem_poly_of_mem h
  have f0m : f0 ∈ f := List.mem_of_mem_head? hf0
  have flm : fl ∈ f := List.mem_of_mem_getLast? hfl
  have e0m : e0 ∈ e := List.mem_of_mem_head? he0
  have elm : el ∈ e := List.mem_of_mem_getLast? hel
  -- the far point `W`
  obtain ⟨W, hW⟩ := exists_gen (sl f ++ f.flatMap fun v => [(e0, v), (el, v)]) (by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hf x hx
    · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
      obtain ⟨v, hv, rfl | rfl⟩ := hx
      · exact fun h => h1 (by rw [show e0 = v from h]; exact mf hv)
      · exact fun h => h2 (by rw [show el = v from h]; exact mf hv))
  have hWf : ∀ t ∈ sl f, o t.1 t.2 W ≠ 0 := fun t ht => hW t (List.mem_append_left _ ht)
  have hWv : ∀ v ∈ f, o e0 v W ≠ 0 ∧ o el v W ≠ 0 := fun v hv =>
    ⟨hW (e0, v) (List.mem_append_right _ (List.mem_flatMap.2 ⟨v, hv, by simp⟩)),
     hW (el, v) (List.mem_append_right _ (List.mem_flatMap.2 ⟨v, hv, by simp⟩))⟩
  have We0 : e0 ≠ W := fun h => (hWv f0 f0m).1 (by rw [← h]; exact o_self1 _ _)
  have Wel : el ≠ W := fun h => (hWv f0 f0m).2 (by rw [← h]; exact o_self1 _ _)
  have Wf0 : f0 ≠ W := fun h => (hWv f0 f0m).1 (by rw [← h]; exact o_self2 _ _)
  have Wfl : fl ≠ W := fun h => (hWv fl flm).1 (by rw [← h]; exact o_self2 _ _)
  -- the far point `W'`
  obtain ⟨W', hW'⟩ := exists_gen (sl e ++ (e.flatMap fun v => [(f0, v), (fl, v)]) ++
      [(e0, W), (el, W), (f0, W), (fl, W)]) (by
    intro x hx
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (hx | ⟨v, hv, rfl | rfl⟩) | rfl | rfl | rfl | rfl
    · exact he x hx
    · exact fun h => h3 (by rw [show f0 = v from h]; exact me hv)
    · exact fun h => h4 (by rw [show fl = v from h]; exact me hv)
    · exact We0
    · exact Wel
    · exact Wf0
    · exact Wfl)
  have hW'e : ∀ s ∈ sl e, o s.1 s.2 W' ≠ 0 := fun s hs => hW' s (by simp [hs])
  have hW'v : ∀ v ∈ e, o f0 v W' ≠ 0 ∧ o fl v W' ≠ 0 := fun v hv =>
    ⟨hW' (f0, v) (by simp only [List.mem_append, List.mem_flatMap]; exact Or.inl (Or.inr ⟨v, hv, by simp⟩)),
     hW' (fl, v) (by simp only [List.mem_append, List.mem_flatMap]; exact Or.inl (Or.inr ⟨v, hv, by simp⟩))⟩
  have hW'W : o e0 W W' ≠ 0 ∧ o el W W' ≠ 0 ∧ o f0 W W' ≠ 0 ∧ o fl W W' ≠ 0 :=
    ⟨hW' (e0, W) (by simp), hW' (el, W) (by simp), hW' (f0, W) (by simp), hW' (fl, W) (by simp)⟩
  have Wf0' : f0 ≠ W' := fun h => (hW'v e0 e0m).1 (by rw [← h]; exact o_self1 _ _)
  have Wfl' : fl ≠ W' := fun h => (hW'v e0 e0m).2 (by rw [← h]; exact o_self1 _ _)
  -- the closed curves
  set U : List (Plane × Plane) := [(el, W), (e0, W)]
  set U' : List (Plane × Plane) := [(fl, W'), (f0, W')]
  set C := sl e ++ U
  set C' := sl f ++ U'
  have cC : Cyc C := cyc_close he0 hel W
  have cC' : Cyc C' := cyc_close hf0 hfl W'
  have nC : ∀ s ∈ C, s.1 ≠ s.2 := by
    intro s hs
    simp only [C, U, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with hs | rfl | rfl
    · exact he s hs
    · exact Wel
    · exact We0
  have nC' : ∀ s ∈ C', s.1 ≠ s.2 := by
    intro s hs
    simp only [C', U', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with hs | rfl | rfl
    · exact hf s hs
    · exact Wfl'
    · exact Wf0'
  -- stability conditions
  have sc1 : ∀ s ∈ sl e, ∀ t ∈ U', SC s t := by
    intro s hs t ht
    have m := sl_mem hs
    simp only [U', List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact stab_cond (fun h => h4 (seg_sub_poly e s hs h)) (hW'e s hs)
        (by rw [o_perm]; exact neg_ne_zero.2 (hW'v _ m.1).2)
        (by rw [o_perm]; exact neg_ne_zero.2 (hW'v _ m.2).2)
    · exact stab_cond (fun h => h3 (seg_sub_poly e s hs h)) (hW'e s hs)
        (by rw [o_perm]; exact neg_ne_zero.2 (hW'v _ m.1).1)
        (by rw [o_perm]; exact neg_ne_zero.2 (hW'v _ m.2).1)
  have sc2 : ∀ s ∈ U, ∀ t ∈ sl f, SC s t := by
    intro s hs t ht
    have m := sl_mem ht
    refine SC_symm ?_
    simp only [U, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact stab_cond (fun h => h2 (seg_sub_poly f t ht h)) (hWf t ht)
        (by rw [o_perm]; exact neg_ne_zero.2 (hWv _ m.1).2)
        (by rw [o_perm]; exact neg_ne_zero.2 (hWv _ m.2).2)
    · exact stab_cond (fun h => h1 (seg_sub_poly f t ht h)) (hWf t ht)
        (by rw [o_perm]; exact neg_ne_zero.2 (hWv _ m.1).1)
        (by rw [o_perm]; exact neg_ne_zero.2 (hWv _ m.2).1)
  have sc3 : ∀ s ∈ U, ∀ t ∈ U', SC s t := by
    have key : ∀ x y, x ∈ e → y ∈ f → o x y W ≠ 0 → o x W W' ≠ 0 → o y W W' ≠ 0 →
        o y x W' ≠ 0 → SC (x, W) (y, W') := by
      intro x y hx hy k1 k2 k3 k4
      refine stab_cond (fun h => k1 (by
          rw [segment_eq_image] at h
          obtain ⟨l, -, rfl⟩ := h
          simp only [o, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)) k2
        (by rw [o_perm]; exact neg_ne_zero.2 k4) (by rw [o_perm]; exact neg_ne_zero.2 k3)
    intro s hs t ht
    simp only [U, U', List.mem_cons, List.not_mem_nil, or_false] at hs ht
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · exact key _ _ elm flm (hWv _ flm).2 hW'W.2.1 hW'W.2.2.2 (hW'v _ elm).2
    · exact key _ _ elm f0m (hWv _ f0m).2 hW'W.2.1 hW'W.2.2.1 (hW'v _ elm).1
    · exact key _ _ e0m flm (hWv _ flm).1 hW'W.1 hW'W.2.2.2 (hW'v _ e0m).2
    · exact key _ _ e0m f0m (hWv _ f0m).1 hW'W.1 hW'W.2.2.1 (hW'v _ e0m).1
  -- assemble
  have G := (Gev.genL (ndL_nd nC nC')).and (Gev.genL (ndL_nd nC nC')).neg
  refine (G.and (Gev.of_ev ((ev_IX_inv sc1).and ((ev_IX_inv sc2).and (ev_IX_inv sc3))))).mono ?_
  rintro δ ⟨⟨g1, g2⟩, k1, k2, k3⟩
  have shn : ∀ S : List (Plane × Plane), ∀ s ∈ S.map (sh δ), s.1 ≠ s.2 → True := fun _ _ _ _ => trivial
  have nd' : ∀ d : Plane, ∀ s ∈ C'.map (sh d), s.1 ≠ s.2 := by
    intro d s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    exact fun h => nC' t ht (add_right_cancel h)
  have E1 := even_IX cC (Cyc_sh cC' δ) (ND_of_GenL g1) nC (nd' δ)
  have E2 := even_IX cC (Cyc_sh cC' (-δ)) (ND_of_GenL g2) nC (nd' (-δ))
  simp only [C, C', List.map_append, IX_append_left, IX_append_right, Nat.cast_add] at E1 E2
  rw [k1, k2, k3] at E1
  unfold PX
  linear_combination E1 - E2

end AlbertsonK

#print axioms AlbertsonK.inv
