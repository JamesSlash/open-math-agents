import OMAStatements.S_opg_crossing_numbers_and_coloring

/-!
# Regression theorems for the corrected crossing-number statement

Companion to the corrected `statements/opg-crossing-numbers-and-coloring.lean`.
Everything here is proved (no `sorry`), against the definitions of that file.
-/

namespace OMA.AlbertsonRegression

open Set OMA.S_opg_crossing_numbers_and_coloring

variable {V W : Type*}

/-! ## 1. Infinite overlaps are not drawings -/

/-- In a drawing, the interiors of two distinct edges never share infinitely many points. -/
theorem not_infinite_overlap {G : SimpleGraph V} (D : Drawing G) {e f : G.edgeSet}
    (h : e ≠ f) : ¬ (arcInterior (D.arc e) ∩ arcInterior (D.arc f)).Infinite :=
  not_infinite.2 (D.meet_finite e f h)

lemma openSegment_infinite {a b : ℝ × ℝ} (h : a ≠ b) : (openSegment ℝ a b).Infinite := by
  rw [openSegment_eq_image']
  refine (Set.Ioo_infinite (zero_lt_one' ℝ)).image ?_
  intro s _ t _ hst
  have h' : (s - t) • (b - a) = 0 := by
    rw [sub_smul]; exact sub_eq_zero.2 (add_left_cancel hst)
  rcases smul_eq_zero.1 h' with h1 | h1
  · exact sub_eq_zero.1 h1
  · exact absurd (sub_eq_zero.1 h1).symm h

/-- The loophole of the first version of the statement: two edges whose arcs overlap along
a segment (as in the "truncated tent" drawings of #47739) do not form a drawing. -/
theorem no_drawing_with_overlapping_arcs {G : SimpleGraph V} (D : Drawing G) {e f : G.edgeSet}
    (h : e ≠ f) {a b : ℝ × ℝ} (hab : a ≠ b)
    (hsub : openSegment ℝ a b ⊆ arcInterior (D.arc e) ∩ arcInterior (D.arc f)) : False :=
  not_infinite_overlap D h ((openSegment_infinite hab).mono hsub)

/-! ## 2. Every drawing of a finite graph has finitely many crossings -/

theorem crossings_finite [Finite V] {G : SimpleGraph V} (D : Drawing G) :
    (crossings D).Finite := by
  let S : Set (Sym2 G.edgeSet × (ℝ × ℝ)) :=
    ⋃ e : G.edgeSet, ⋃ f : G.edgeSet, ⋃ (_ : e ≠ f),
      (fun p => (s(e, f), p)) '' (arcInterior (D.arc e) ∩ arcInterior (D.arc f))
  have hS : S.Finite :=
    Set.finite_iUnion fun e => Set.finite_iUnion fun f => Set.finite_iUnion fun h =>
      (D.meet_finite e f h).image _
  refine hS.subset ?_
  rintro ⟨s, p⟩ ⟨hd, hp⟩
  induction s using Sym2.ind with
  | h e f =>
    have hef : e ≠ f := fun h => hd (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
    simp only [S, mem_iUnion, mem_image]
    exact ⟨e, f, hef, p, ⟨hp e (Sym2.mem_mk_left e f), hp f (Sym2.mem_mk_right e f)⟩, rfl⟩

theorem crossingCount_lt_top [Finite V] {G : SimpleGraph V} (D : Drawing G) :
    crossingCount D < ⊤ :=
  (crossings_finite D).encard_lt_top

/-! ## 3. Monotonicity: pulling a drawing back along an injective homomorphism -/

/-- The edge map of an injective graph homomorphism. -/
def edgeMap {H : SimpleGraph W} {G : SimpleGraph V} (φ : H →g G) (e : H.edgeSet) : G.edgeSet :=
  ⟨Sym2.map φ e.1, φ.map_mem_edgeSet e.2⟩

lemma edgeMap_injective {H : SimpleGraph W} {G : SimpleGraph V} (φ : H →g G)
    (hφ : Function.Injective φ) : Function.Injective (edgeMap φ) := by
  intro e f h
  apply Subtype.ext
  exact Sym2.map.injective hφ (congrArg Subtype.val h)

/-- The drawing of `H` obtained from a drawing of `G` along an injective homomorphism. -/
def pullbackDrawing {H : SimpleGraph W} {G : SimpleGraph V} (φ : H →g G)
    (hφ : Function.Injective φ) (D : Drawing G) : Drawing H where
  pos := D.pos ∘ φ
  pos_inj := D.pos_inj.comp hφ
  arc e := D.arc (edgeMap φ e)
  arc_cont e := D.arc_cont _
  arc_inj e := D.arc_inj _
  arc_ends e := by rw [D.arc_ends]; simp [edgeMap, Sym2.map_map]
  arc_avoids e t ht hv := D.arc_avoids _ t ht (range_comp_subset_range _ _ hv)
  meet_finite e f h := D.meet_finite _ _ (fun h' => h (edgeMap_injective φ hφ h'))

lemma crossingCount_pullback_le {H : SimpleGraph W} {G : SimpleGraph V} (φ : H →g G)
    (hφ : Function.Injective φ) (D : Drawing G) :
    crossingCount (pullbackDrawing φ hφ D) ≤ crossingCount D := by
  unfold crossingCount
  refine Set.encard_le_encard_of_injOn (f := fun c => (Sym2.map (edgeMap φ) c.1, c.2)) ?_ ?_
  · rintro ⟨s, p⟩ ⟨hd, hp⟩
    refine ⟨?_, ?_⟩
    · intro h'
      exact hd ((Sym2.isDiag_map (edgeMap_injective φ hφ)).1 h')
    · intro e he
      obtain ⟨e', he', rfl⟩ := Sym2.mem_map.1 he
      exact hp e' he'
  · rintro ⟨s, p⟩ _ ⟨s', p'⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Sym2.map.injective (edgeMap_injective φ hφ) h.1) h.2

/-- Crossing number is monotone along injective homomorphisms (copies of `H` in `G`). -/
theorem crossingNumber_le_of_injective_hom {H : SimpleGraph W} {G : SimpleGraph V}
    (φ : H →g G) (hφ : Function.Injective φ) : crossingNumber H ≤ crossingNumber G :=
  le_iInf fun D => (iInf_le _ (pullbackDrawing φ hφ D)).trans (crossingCount_pullback_le φ hφ D)

/-- Crossing number is monotone under subgraph inclusion. -/
theorem crossingNumber_mono {H G : SimpleGraph V} (h : H ≤ G) :
    crossingNumber H ≤ crossingNumber G :=
  crossingNumber_le_of_injective_hom ⟨id, fun hadj => h hadj⟩ Function.injective_id


/-- `cr K_t` is monotone in `t`. -/
theorem crossingNumber_complete_mono {t r : ℕ} (h : t ≤ r) :
    crossingNumber (⊤ : SimpleGraph (Fin t)) ≤ crossingNumber (⊤ : SimpleGraph (Fin r)) :=
  crossingNumber_le_of_injective_hom
    ⟨Fin.castLE h, fun {a b} hab => by simpa [Fin.ext_iff] using hab⟩ (Fin.castLE_injective h)

/-! ## 4. Straight-line drawings -/

/-- The cross product of two plane vectors. -/
def cross (x y : ℝ × ℝ) : ℝ := x.1 * y.2 - x.2 * y.1

/-- Orientation of the triple `(a, b, c)`: zero exactly when the three points are collinear. -/
def orient (a b c : ℝ × ℝ) : ℝ := cross (b - a) (c - a)

/-- The straight segment from `a` to `b`, parametrised on `[0, 1]`. -/
def seg (a b : ℝ × ℝ) (t : ℝ) : ℝ × ℝ := a + t • (b - a)

lemma arcInterior_seg (a b : ℝ × ℝ) : arcInterior (seg a b) = openSegment ℝ a b := by
  rw [openSegment_eq_image']; rfl

lemma orient_seg (a b : ℝ × ℝ) (t : ℝ) : orient a b (seg a b t) = 0 := by
  simp [orient, cross, seg]; ring

lemma orient_of_mem_openSegment {a b p : ℝ × ℝ} (hp : p ∈ openSegment ℝ a b) :
    orient a b p = 0 := by
  rw [openSegment_eq_image'] at hp
  obtain ⟨t, _, rfl⟩ := hp
  exact orient_seg a b t

lemma orient_of_mem_openSegment' (a b : ℝ × ℝ) {c d p : ℝ × ℝ} (hp : p ∈ openSegment ℝ c d) :
    ∃ s ∈ Ioo (0 : ℝ) 1, orient a b p = (1 - s) * orient a b c + s * orient a b d := by
  rw [openSegment_eq_image'] at hp
  obtain ⟨s, hs, rfl⟩ := hp
  exact ⟨s, hs, by simp [orient, cross]; ring⟩

lemma seg_injective {a b : ℝ × ℝ} (h : a ≠ b) : Function.Injective (seg a b) := by
  intro s t hst
  have h' : (s - t) • (b - a) = 0 := by
    rw [sub_smul]; exact sub_eq_zero.2 (add_left_cancel hst)
  rcases smul_eq_zero.1 h' with h1 | h1
  · exact sub_eq_zero.1 h1
  · exact absurd (sub_eq_zero.1 h1).symm h

/-- Two open segments on non-parallel lines meet in at most one point. -/
lemma inter_subsingleton {a b c d : ℝ × ℝ} (hK : cross (b - a) (d - c) ≠ 0) :
    (openSegment ℝ a b ∩ openSegment ℝ c d).Subsingleton := by
  rintro p ⟨hp1, hp2⟩ q ⟨hq1, hq2⟩
  rw [openSegment_eq_image'] at hp1 hp2 hq1 hq2
  obtain ⟨t, _, rfl⟩ := hp1
  obtain ⟨t', _, rfl⟩ := hq1
  obtain ⟨s, _, hs⟩ := hp2
  obtain ⟨s', _, hs'⟩ := hq2
  have h1 := congrArg Prod.fst hs
  have h2 := congrArg Prod.snd hs
  have h1' := congrArg Prod.fst hs'
  have h2' := congrArg Prod.snd hs'
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul] at h1 h2 h1' h2'
  have hss : (s - s') * cross (b - a) (d - c) = 0 := by
    simp only [cross, Prod.fst_sub, Prod.snd_sub]
    linear_combination (b.1 - a.1) * (h2 - h2') - (b.2 - a.2) * (h1 - h1')
  have : s = s' := sub_eq_zero.1 ((mul_eq_zero.1 hss).resolve_right hK)
  rw [← hs, ← hs', this]

/-- Two open segments on distinct parallel lines are disjoint. -/
lemma inter_empty_of_parallel {a b c d : ℝ × ℝ} (hK : cross (b - a) (d - c) = 0)
    (hc : orient a b c ≠ 0) : openSegment ℝ a b ∩ openSegment ℝ c d = ∅ := by
  ext p
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro hab hcd
  have h0 := orient_of_mem_openSegment hab
  obtain ⟨s, _, hs⟩ := orient_of_mem_openSegment' a b hcd
  have hd : orient a b d = orient a b c + cross (b - a) (d - c) := by
    simp only [orient, cross, Prod.fst_sub, Prod.snd_sub]; ring
  rw [hd, hK, add_zero, h0] at hs
  exact hc (by linarith)

/-- A separating certificate: the segment `cd` lies weakly on one side of the line `ab`
and is not contained in it. -/
def SepBy (a b c d : ℝ × ℝ) : Prop :=
  (0 ≤ orient a b c ∧ 0 ≤ orient a b d ∧ (0 < orient a b c ∨ 0 < orient a b d)) ∨
  (orient a b c ≤ 0 ∧ orient a b d ≤ 0 ∧ (orient a b c < 0 ∨ orient a b d < 0))

lemma inter_empty_of_sepBy {a b c d : ℝ × ℝ} (h : SepBy a b c d) :
    openSegment ℝ a b ∩ openSegment ℝ c d = ∅ := by
  ext p
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro hab hcd
  have h0 := orient_of_mem_openSegment hab
  obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := orient_of_mem_openSegment' a b hcd
  rw [h0] at hs
  have h1s : 0 < 1 - s := by linarith
  rcases h with ⟨hc, hd, hc' | hd'⟩ | ⟨hc, hd, hc' | hd'⟩
  · nlinarith [mul_pos h1s hc', mul_nonneg hs0.le hd]
  · nlinarith [mul_nonneg h1s.le hc, mul_pos hs0 hd']
  · nlinarith [mul_pos h1s (neg_pos.2 hc'), mul_nonneg hs0.le (neg_nonneg.2 hd)]
  · nlinarith [mul_nonneg h1s.le (neg_nonneg.2 hc), mul_pos hs0 (neg_pos.2 hd')]

/-- An ordered pair of endpoints of an unordered pair (chosen once and for all). -/
noncomputable def ends (e : Sym2 V) : V × V := Quot.out e

lemma mk_ends (e : Sym2 V) : s((ends e).1, (ends e).2) = e := Quot.out_eq e

lemma ends_ne {G : SimpleGraph V} (e : G.edgeSet) : (ends e.1).1 ≠ (ends e.1).2 := by
  have h := e.2
  rw [← mk_ends e.1, SimpleGraph.mem_edgeSet] at h
  exact G.ne_of_adj h

lemma openSegment_of_mk_eq {pos : V → ℝ × ℝ} {u v w x : V} (h : s(u, v) = s(w, x)) :
    openSegment ℝ (pos u) (pos v) = openSegment ℝ (pos w) (pos x) := by
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact openSegment_symm ℝ _ _

/-- No three vertices drawn on a line. -/
def NoThreeCollinear (pos : V → ℝ × ℝ) : Prop :=
  ∀ u v w, u ≠ v → w ≠ u → w ≠ v → orient (pos u) (pos v) (pos w) ≠ 0

/-- The straight-line drawing of `G` with vertices at `pos`, no three on a line. -/
noncomputable def straightDrawing (G : SimpleGraph V) (pos : V → ℝ × ℝ)
    (hinj : Function.Injective pos) (hcol : NoThreeCollinear pos) : Drawing G where
  pos := pos
  pos_inj := hinj
  arc e := seg (pos (ends e.1).1) (pos (ends e.1).2)
  arc_cont e := (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
  arc_inj e := (seg_injective (hinj.ne (ends_ne e))).injOn
  arc_ends e := by
    conv_rhs => rw [← mk_ends e.1]
    simp [seg]
  arc_avoids e t ht := by
    rintro ⟨w, hw⟩
    have huv := ends_ne e
    set u := (ends e.1).1
    set v := (ends e.1).2
    clear_value u v
    have hinj' := seg_injective (hinj.ne huv)
    by_cases hwu : w = u
    · subst hwu
      have : seg (pos w) (pos v) t = seg (pos w) (pos v) 0 := by rw [← hw]; simp [seg]
      exact ht.1.ne' (hinj' this)
    by_cases hwv : w = v
    · subst hwv
      have : seg (pos u) (pos w) t = seg (pos u) (pos w) 1 := by rw [← hw]; simp [seg]
      exact ht.2.ne (hinj' this)
    exact hcol u v w huv hwu hwv (by rw [hw]; exact orient_seg _ _ _)
  meet_finite e f hef := by
    simp only [arcInterior_seg]
    have huv := ends_ne e
    have hwx := ends_ne f
    have hne : s((ends e.1).1, (ends e.1).2) ≠ s((ends f.1).1, (ends f.1).2) := by
      rw [mk_ends, mk_ends]; exact fun h => hef (Subtype.ext h)
    set u := (ends e.1).1
    set v := (ends e.1).2
    set w := (ends f.1).1
    set x := (ends f.1).2
    clear_value u v w x
    by_cases hK : cross (pos v - pos u) (pos x - pos w) = 0
    · have key : (w ≠ u ∧ w ≠ v) ∨ (x ≠ u ∧ x ≠ v) := by
        by_contra hc
        push Not at hc
        apply hne
        rcases eq_or_ne w u with rfl | hwu
        · rcases eq_or_ne x w with rfl | hxw
          · exact absurd rfl hwx
          · rw [hc.2 hxw]
        · rw [hc.1 hwu]
          rcases eq_or_ne x u with rfl | hxu
          · exact Sym2.eq_swap
          · exact absurd ((hc.1 hwu).trans (hc.2 hxu).symm) hwx
      rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [inter_empty_of_parallel hK (hcol u v w huv h1 h2)]; exact finite_empty
      · rw [openSegment_symm ℝ (pos w) (pos x)]
        have hK' : cross (pos v - pos u) (pos w - pos x) = 0 := by
          simp only [cross, Prod.fst_sub, Prod.snd_sub] at hK ⊢; linarith
        rw [inter_empty_of_parallel hK' (hcol u v x huv h1 h2)]; exact finite_empty
    · exact (inter_subsingleton hK).finite

lemma mem_crossings_straight {G : SimpleGraph V} {pos : V → ℝ × ℝ}
    {hinj : Function.Injective pos} {hcol : NoThreeCollinear pos}
    {c : Sym2 G.edgeSet × (ℝ × ℝ)} (hc : c ∈ crossings (straightDrawing G pos hinj hcol)) :
    ∃ e f : G.edgeSet, c.1 = s(e, f) ∧ e ≠ f ∧
      c.2 ∈ openSegment ℝ (pos (ends e.1).1) (pos (ends e.1).2) ∧
      c.2 ∈ openSegment ℝ (pos (ends f.1).1) (pos (ends f.1).2) := by
  obtain ⟨hd, hp⟩ := hc
  obtain ⟨s, p⟩ := c
  induction s using Sym2.ind with
  | h e f =>
    have hef : e ≠ f := fun h => hd (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
    have he := hp e (Sym2.mem_mk_left e f)
    have hf := hp f (Sym2.mem_mk_right e f)
    simp only [straightDrawing, arcInterior_seg] at he hf
    exact ⟨e, f, rfl, hef, he, hf⟩

/-! ## 5. The crossing number of a finite graph is finite and attained -/

lemma parabola_noThreeCollinear (x : V → ℝ) (hx : Function.Injective x) :
    NoThreeCollinear (fun v => (x v, x v ^ 2)) := by
  intro u v w huv hwu hwv
  have : orient (x u, x u ^ 2) (x v, x v ^ 2) (x w, x w ^ 2) =
      (x v - x u) * (x w - x u) * (x w - x v) := by
    simp only [orient, cross, Prod.fst_sub, Prod.snd_sub]; ring
  rw [this]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 (hx.ne huv.symm)) (sub_ne_zero.2 (hx.ne hwu)))
    (sub_ne_zero.2 (hx.ne hwv))

/-- Every finite graph has a drawing (vertices on a parabola, straight edges). -/
theorem nonempty_drawing [Finite V] (G : SimpleGraph V) : Nonempty (Drawing G) := by
  cases nonempty_fintype V
  let x : V → ℝ := fun v => ((Fintype.equivFin V v : ℕ) : ℝ)
  have hx : Function.Injective x := fun u v h =>
    (Fintype.equivFin V).injective (Fin.val_injective (Nat.cast_injective h))
  have hinj : Function.Injective (fun v => (x v, x v ^ 2)) := fun u v h =>
    hx (congrArg Prod.fst h)
  exact ⟨straightDrawing G _ hinj (parabola_noThreeCollinear x hx)⟩

/-- The crossing number of a finite graph is finite. -/
theorem crossingNumber_lt_top [Finite V] (G : SimpleGraph V) : crossingNumber G < ⊤ := by
  obtain ⟨D⟩ := nonempty_drawing G
  exact (iInf_le _ D).trans_lt (crossingCount_lt_top D)

/-- The crossing number of a finite graph is attained by some drawing. -/
theorem crossingNumber_attained [Finite V] (G : SimpleGraph V) :
    ∃ D : Drawing G, crossingCount D = crossingNumber G := by
  have := nonempty_drawing G
  exact ciInf_mem (fun D : Drawing G => crossingCount D)

/-! ## 6. Integer certificates for concrete straight-line drawings -/

/-- Integer orientation. -/
def orientZ (a b c : ℤ × ℤ) : ℤ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Integer version of `SepBy`, as a boolean. -/
def sepZ (a b c d : ℤ × ℤ) : Bool :=
  (decide (0 ≤ orientZ a b c) && decide (0 ≤ orientZ a b d) &&
    (decide (0 < orientZ a b c) || decide (0 < orientZ a b d))) ||
  (decide (orientZ a b c ≤ 0) && decide (orientZ a b d ≤ 0) &&
    (decide (orientZ a b c < 0) || decide (orientZ a b d < 0)))

/-- An integer point as a real point. -/
def toR (p : ℤ × ℤ) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

lemma toR_injective : Function.Injective toR := by
  intro p q h
  simp only [toR, Prod.mk.injEq, Int.cast_inj] at h
  exact Prod.ext h.1 h.2

lemma orient_toR (a b c : ℤ × ℤ) : orient (toR a) (toR b) (toR c) = (orientZ a b c : ℝ) := by
  simp only [orient, cross, toR, orientZ, Prod.fst_sub, Prod.snd_sub]; push_cast; ring

lemma sepBy_of_sepZ {a b c d : ℤ × ℤ} (h : sepZ a b c d = true) :
    SepBy (toR a) (toR b) (toR c) (toR d) := by
  simp only [sepZ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  simp only [SepBy, orient_toR]
  exact_mod_cast h

lemma noThreeCollinear_of_int {n : ℕ} (P : Fin n → ℤ × ℤ)
    (h : ∀ u v w : Fin n, u ≠ v → w ≠ u → w ≠ v → orientZ (P u) (P v) (P w) ≠ 0) :
    NoThreeCollinear (toR ∘ P) := by
  intro u v w huv hwu hwv
  simp only [Function.comp, orient_toR]
  exact_mod_cast h u v w huv hwu hwv

/-! ## 7. `cr K₄ = 0` -/

/-- A plane straight-line drawing of `K₄`: a triangle and an interior point. -/
def P4 : Fin 4 → ℤ × ℤ := ![(0, 0), (4, 0), (0, 4), (1, 1)]

lemma P4_injective : Function.Injective P4 := by
  intro u v h; revert h; revert u v; decide

lemma P4_col : ∀ u v w : Fin 4, u ≠ v → w ≠ u → w ≠ v → orientZ (P4 u) (P4 v) (P4 w) ≠ 0 := by
  decide

lemma P4_sep : ∀ u v w x : Fin 4, u ≠ v → w ≠ x → s(u, v) ≠ s(w, x) →
    sepZ (P4 u) (P4 v) (P4 w) (P4 x) = true ∨ sepZ (P4 w) (P4 x) (P4 u) (P4 v) = true := by
  decide

/-- The straight-line drawing of `K₄` above. -/
noncomputable def D4 : Drawing (⊤ : SimpleGraph (Fin 4)) :=
  straightDrawing ⊤ (toR ∘ P4) (toR_injective.comp P4_injective)
    (noThreeCollinear_of_int P4 P4_col)

lemma crossings_D4 : crossings D4 = ∅ := by
  ext c
  simp only [mem_empty_iff_false, iff_false]
  intro hc
  obtain ⟨e, f, -, hef, he, hf⟩ := mem_crossings_straight hc
  have hne : s((ends e.1).1, (ends e.1).2) ≠ s((ends f.1).1, (ends f.1).2) := by
    rw [mk_ends, mk_ends]; exact fun h => hef (Subtype.ext h)
  rcases P4_sep _ _ _ _ (ends_ne e) (ends_ne f) hne with h | h
  · have hm := Set.mem_inter he hf
    simp only [Function.comp_apply] at hm
    rw [inter_empty_of_sepBy (sepBy_of_sepZ h)] at hm
    exact hm
  · have hm := Set.mem_inter hf he
    simp only [Function.comp_apply] at hm
    rw [inter_empty_of_sepBy (sepBy_of_sepZ h)] at hm
    exact hm

/-- **Regression:** the crossing number of `K₄` is `0`. -/
theorem crossingNumber_K4 : crossingNumber (⊤ : SimpleGraph (Fin 4)) = 0 :=
  le_antisymm ((iInf_le _ D4).trans (by rw [crossingCount, crossings_D4, encard_empty]))
    zero_le

/-! ## 8. `cr K₅ ≤ 1`, and `cr K₅ = 1` exactly when `K₅` has no crossing-free drawing -/

/-- A straight-line drawing of `K₅` with exactly one crossing (edges `04` and `13`). -/
def P5 : Fin 5 → ℤ × ℤ := ![(0, 0), (6, 0), (3, 6), (2, 2), (4, 2)]

lemma P5_injective : Function.Injective P5 := by
  intro u v h; revert h; revert u v; decide

lemma P5_col : ∀ u v w : Fin 5, u ≠ v → w ≠ u → w ≠ v → orientZ (P5 u) (P5 v) (P5 w) ≠ 0 := by
  decide

lemma P5_sep : ∀ u v w x : Fin 5, u ≠ v → w ≠ x → s(u, v) ≠ s(w, x) →
    sepZ (P5 u) (P5 v) (P5 w) (P5 x) = true ∨ sepZ (P5 w) (P5 x) (P5 u) (P5 v) = true ∨
      (s(u, v) = s(0, 4) ∧ s(w, x) = s(1, 3)) ∨ (s(u, v) = s(1, 3) ∧ s(w, x) = s(0, 4)) := by
  decide

/-- The straight-line drawing of `K₅` above. -/
noncomputable def D5 : Drawing (⊤ : SimpleGraph (Fin 5)) :=
  straightDrawing ⊤ (toR ∘ P5) (toR_injective.comp P5_injective)
    (noThreeCollinear_of_int P5 P5_col)

/-- The edge `04` of `K₅`. -/
def e04 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(0, 4), by simp⟩
/-- The edge `13` of `K₅`. -/
def e13 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(1, 3), by simp⟩

lemma crossing_D5 {c : Sym2 (⊤ : SimpleGraph (Fin 5)).edgeSet × (ℝ × ℝ)}
    (hc : c ∈ crossings D5) :
    c.1 = s(e04, e13) ∧ c.2 ∈ openSegment ℝ (toR (P5 0)) (toR (P5 4)) ∩
      openSegment ℝ (toR (P5 1)) (toR (P5 3)) := by
  obtain ⟨e, f, h1, hef, he, hf⟩ := mem_crossings_straight hc
  have hne : s((ends e.1).1, (ends e.1).2) ≠ s((ends f.1).1, (ends f.1).2) := by
    rw [mk_ends, mk_ends]; exact fun h => hef (Subtype.ext h)
  rcases P5_sep _ _ _ _ (ends_ne e) (ends_ne f) hne with h | h | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hm := Set.mem_inter he hf
    simp only [Function.comp_apply] at hm
    rw [inter_empty_of_sepBy (sepBy_of_sepZ h)] at hm
    exact absurd hm (Set.notMem_empty _)
  · have hm := Set.mem_inter hf he
    simp only [Function.comp_apply] at hm
    rw [inter_empty_of_sepBy (sepBy_of_sepZ h)] at hm
    exact absurd hm (Set.notMem_empty _)
  · have hE : e = e04 := Subtype.ext (by rw [← mk_ends e.1]; exact ha)
    have hF : f = e13 := Subtype.ext (by rw [← mk_ends f.1]; exact hb)
    refine ⟨by rw [h1, hE, hF], ?_, ?_⟩
    · have h' := openSegment_of_mk_eq (pos := toR ∘ P5) ha
      simp only [Function.comp_apply] at h' he
      rw [← h']; exact he
    · have h' := openSegment_of_mk_eq (pos := toR ∘ P5) hb
      simp only [Function.comp_apply] at h' hf
      rw [← h']; exact hf
  · have hE : e = e13 := Subtype.ext (by rw [← mk_ends e.1]; exact ha)
    have hF : f = e04 := Subtype.ext (by rw [← mk_ends f.1]; exact hb)
    refine ⟨by rw [h1, hE, hF, Sym2.eq_swap], ?_, ?_⟩
    · have h' := openSegment_of_mk_eq (pos := toR ∘ P5) hb
      simp only [Function.comp_apply] at h' hf
      rw [← h']; exact hf
    · have h' := openSegment_of_mk_eq (pos := toR ∘ P5) ha
      simp only [Function.comp_apply] at h' he
      rw [← h']; exact he

lemma crossingCount_D5_le : crossingCount D5 ≤ 1 := by
  unfold crossingCount
  rw [Set.encard_le_one_iff]
  intro c c' hc hc'
  obtain ⟨h1, h2⟩ := crossing_D5 hc
  obtain ⟨h1', h2'⟩ := crossing_D5 hc'
  have hK : cross (toR (P5 4) - toR (P5 0)) (toR (P5 3) - toR (P5 1)) ≠ 0 := by
    simp [cross, toR, P5]; norm_num
  exact Prod.ext (h1.trans h1'.symm) (inter_subsingleton hK h2 h2')

/-- **Regression:** `cr K₅ ≤ 1`. -/
theorem crossingNumber_K5_le_one : crossingNumber (⊤ : SimpleGraph (Fin 5)) ≤ 1 :=
  (iInf_le _ D5).trans crossingCount_D5_le

/-- **Regression (reduced):** `cr K₅ = 1` if and only if `K₅` has no crossing-free drawing.
The right-hand side is the topological non-planarity of `K₅`, which needs the Jordan curve
theorem (not in Mathlib). -/
theorem crossingNumber_K5_eq_one_iff :
    crossingNumber (⊤ : SimpleGraph (Fin 5)) = 1 ↔
      ∀ D : Drawing (⊤ : SimpleGraph (Fin 5)), crossingCount D ≠ 0 := by
  constructor
  · intro h D hD
    have : crossingNumber (⊤ : SimpleGraph (Fin 5)) ≤ 0 := hD ▸ iInf_le _ D
    rw [h] at this
    exact absurd this (by norm_num)
  · intro h
    obtain ⟨D, hD⟩ := crossingNumber_attained (⊤ : SimpleGraph (Fin 5))
    refine le_antisymm crossingNumber_K5_le_one ?_
    rw [← hD]
    exact Order.one_le_iff_ne_zero.2 (h D)

end OMA.AlbertsonRegression

#print axioms OMA.AlbertsonRegression.not_infinite_overlap
#print axioms OMA.AlbertsonRegression.no_drawing_with_overlapping_arcs
#print axioms OMA.AlbertsonRegression.crossings_finite
#print axioms OMA.AlbertsonRegression.crossingCount_lt_top
#print axioms OMA.AlbertsonRegression.crossingNumber_le_of_injective_hom
#print axioms OMA.AlbertsonRegression.crossingNumber_mono
#print axioms OMA.AlbertsonRegression.crossingNumber_complete_mono
#print axioms OMA.AlbertsonRegression.nonempty_drawing
#print axioms OMA.AlbertsonRegression.crossingNumber_lt_top
#print axioms OMA.AlbertsonRegression.crossingNumber_attained
#print axioms OMA.AlbertsonRegression.crossingNumber_K4
#print axioms OMA.AlbertsonRegression.crossingNumber_K5_le_one
#print axioms OMA.AlbertsonRegression.crossingNumber_K5_eq_one_iff
