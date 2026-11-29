import OMAStatements.S_opg_crossing_numbers_and_coloring

/-!
# Regression theorems for the corrected crossing-number statement

Companion to the corrected `statements/opg-crossing-numbers-and-coloring.lean`.
Everything here is proved (no `sorry`), against the definitions of that file.
Section 9 proves `cr K₅ ≥ 1` (hence `cr K₅ = 1`) without the Jordan curve theorem.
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
The right-hand side is the topological non-planarity of `K₅`, proved in section 9
(`K5NonPlanar.crossingCount_K5_ne_zero`). -/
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

/-!
## 9. `cr K₅ ≥ 1`: every drawing of `K₅` (arbitrary continuous arcs) has a crossing

The proof is against the definitions of the corrected statement (imported above).
It does not use the Jordan curve theorem.

1. *Winding numbers* (Part 1).  For a loop `γ : [0,1] → ℂ` and `x ∉ range γ`, `W γ x` is the
   change of a continuous logarithm of `γ - x`.  Such a logarithm exists by path lifting for
   the covering map `Complex.exp : ℂ → ℂ \ {0}`, and it is unique up to an additive constant
   (`IsCoveringMap.eq_of_comp_eq`).  `W γ` is locally constant off the loop, so it is
   constant on every preconnected set that avoids the loop.
2. *Straightening at vertex `0`* (Part 4).  Choose `ρ > 0` such that the closed disc of
   radius `ρ` around `v = pos 0` misses the six edges not at `0`.  Follow the arc of each edge
   `0j` from `j` up to the first point `h_j` on the circle, then replace the rest by the radius
   `[h_j, v]`.
3. *Corner computation* (Part 2).  Take the loop `v → h_j → j → k → h_k → v` (triangle `0jk`)
   and the points `p = v + (h_l - v)/4`, `q = v + (h_m - v)/4` on two other radii.
   `W γ p - W γ q` is computed with explicit branches of `log` on the three pieces.  It equals
   `Φ(j,k,l,m) = (ψ(l,k) - ψ(m,k)) - (ψ(l,j) - ψ(m,j))`, where `ψ(x,y) = log (-(d_x / d_y))` and
   `d_x = h_x - v`.
4. *Connectivity* (Part 3).  `p` and `q` are joined by the modified edges `0l`, `lm`, `0m`,
   which avoid the triangle, so `Φ(j,k,l,m) = 0`.
5. *Contradiction* (Part 3).  Sum the relations for `(j,k,l,m) = (1,3,2,4), (1,2,3,4),
   (1,4,2,3)` and use `ψ(y,x) = -ψ(x,y)`: this gives `ψ(2,4) - ψ(2,1) + ψ(4,1) = 0`.  But the
   exponential of the left side is `-1`.

The proof uses neither `arc_inj` nor `meet_finite`, so it also covers non-simple arcs.
-/

/-! Part 1: winding numbers of loops in `ℂ` via the exponential covering map. -/

namespace K5NonPlanar

open Set Complex Topology Filter

/-- `Λ` is a continuous logarithm of `f` along the unit interval. -/
def IsLogLift (f Λ : unitInterval → ℂ) : Prop :=
  Continuous Λ ∧ ∀ t, exp (Λ t) = f t

lemma exists_logLift {f : unitInterval → ℂ} (hf : Continuous f) (h0 : ∀ t, f t ≠ 0) :
    ∃ Λ, IsLogLift f Λ := by
  let γ : C(unitInterval, {z : ℂ // z ≠ 0}) := ⟨fun t => ⟨f t, h0 t⟩, hf.subtype_mk _⟩
  obtain ⟨Γ, hΓ, -⟩ := Complex.isCoveringMap_exp.exists_path_lifts γ (log (f 0))
    (Subtype.ext (exp_log (h0 0)).symm)
  exact ⟨Γ, Γ.continuous, fun t => congrArg Subtype.val (congrFun hΓ t)⟩

lemma IsLogLift.change_eq {f Λ₁ Λ₂ : unitInterval → ℂ} (h₁ : IsLogLift f Λ₁)
    (h₂ : IsLogLift f Λ₂) : Λ₁ 1 - Λ₁ 0 = Λ₂ 1 - Λ₂ 0 := by
  have hc : exp (Λ₁ 0 - Λ₂ 0) = 1 := by
    rw [exp_sub, h₁.2, ← h₂.2]; exact div_self (exp_ne_zero _)
  have key : Λ₁ = fun t => Λ₂ t + (Λ₁ 0 - Λ₂ 0) := by
    refine Complex.isCoveringMap_exp.eq_of_comp_eq h₁.1 (h₂.1.add continuous_const) ?_ 0
      (by ring)
    funext t
    apply Subtype.ext
    simp only [Function.comp_apply]
    rw [exp_add, hc, mul_one, h₁.2, h₂.2]
  rw [key]; ring

open Classical in
/-- The total change of a continuous logarithm of `f` along `[0,1]` (junk `0` if none). -/
noncomputable def wind (f : unitInterval → ℂ) : ℂ :=
  if h : ∃ Λ, IsLogLift f Λ then h.choose 1 - h.choose 0 else 0

lemma wind_eq {f Λ : unitInterval → ℂ} (h : IsLogLift f Λ) : wind f = Λ 1 - Λ 0 := by
  have hex : ∃ Λ, IsLogLift f Λ := ⟨Λ, h⟩
  rw [wind, dif_pos hex]
  exact hex.choose_spec.change_eq h

lemma wind_div {f g : unitInterval → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ t, f t ≠ 0) (hg0 : ∀ t, g t ≠ 0) :
    wind (fun t => f t / g t) = wind f - wind g := by
  obtain ⟨Λf, hΛf⟩ := exists_logLift hf hf0
  obtain ⟨Λg, hΛg⟩ := exists_logLift hg hg0
  have h : IsLogLift (fun t => f t / g t) (fun t => Λf t - Λg t) :=
    ⟨hΛf.1.sub hΛg.1, fun t => by rw [exp_sub, hΛf.2, hΛg.2]⟩
  rw [wind_eq h, wind_eq hΛf, wind_eq hΛg]; ring

/-- (2πi times) the winding number of the loop `γ` around `x`. -/
noncomputable def W (γ : unitInterval → ℂ) (x : ℂ) : ℂ := wind (fun t => γ t - x)

lemma re_pos_of_norm_sub_one_lt {z : ℂ} (h : ‖z - 1‖ < 1) : 0 < z.re := by
  have h1 := Complex.abs_re_le_norm (z - 1)
  rw [sub_re, one_re] at h1
  have := (abs_lt.1 (h1.trans_lt h)).1
  linarith

lemma W_eventually_eq {γ : unitInterval → ℂ} (hγ : Continuous γ) (hcl : γ 0 = γ 1) {x₀ : ℂ}
    (hx₀ : x₀ ∉ range γ) : ∀ᶠ x in 𝓝 x₀, W γ x = W γ x₀ := by
  have hne : ∀ t, γ t - x₀ ≠ 0 := fun t h => hx₀ ⟨t, sub_eq_zero.1 h⟩
  obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (hγ.sub continuous_const).norm.continuousOn
  have hr : 0 < ‖γ t₀ - x₀‖ := norm_pos_iff.2 (hne t₀)
  have hmin : ∀ t, ‖γ t₀ - x₀‖ ≤ ‖γ t - x₀‖ := fun t => ht₀ (mem_univ t)
  obtain ⟨Λ, hΛ⟩ := exists_logLift (f := fun t => γ t - x₀) (hγ.sub continuous_const) hne
  filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx
  set g : unitInterval → ℂ := fun t => (γ t - x) / (γ t - x₀) with hg_def
  have hg : ∀ t, g t ∈ slitPlane := by
    intro t
    have e1 : g t - 1 = (x₀ - x) / (γ t - x₀) := by
      simp only [g]; field_simp [hne t]; ring
    have h1 : ‖g t - 1‖ < 1 := by
      rw [e1, norm_div, div_lt_one (norm_pos_iff.2 (hne t))]
      calc ‖x₀ - x‖ = dist x x₀ := by rw [dist_eq_norm, norm_sub_rev]
        _ < ‖γ t₀ - x₀‖ := hx
        _ ≤ ‖γ t - x₀‖ := hmin t
    exact mem_slitPlane_iff.2 (Or.inl (re_pos_of_norm_sub_one_lt h1))
  have hgc : Continuous g := (hγ.sub continuous_const).div (hγ.sub continuous_const) hne
  have hlift : IsLogLift (fun t => γ t - x) (fun t => Λ t + log (g t)) := by
    refine ⟨hΛ.1.add (hgc.clog hg), fun t => ?_⟩
    rw [exp_add, hΛ.2, exp_log (slitPlane_ne_zero (hg t))]
    simp only [g]; field_simp [hne t]
  rw [W, W, wind_eq hlift, wind_eq hΛ]
  have : g 1 = g 0 := by simp only [g, hcl]
  rw [this]; ring

lemma W_eq_of_isPreconnected {γ : unitInterval → ℂ} (hγ : Continuous γ) (hcl : γ 0 = γ 1)
    {S : Set ℂ} (hS : IsPreconnected S) (hSγ : ∀ x ∈ S, x ∉ range γ) {x y : ℂ}
    (hx : x ∈ S) (hy : y ∈ S) : W γ x = W γ y := by
  have := isPreconnected_iff_preconnectedSpace.1 hS
  have hlc : IsLocallyConstant (fun z : S => W γ z) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    exact (continuous_subtype_val.tendsto z).eventually (W_eventually_eq hγ hcl (hSγ z z.2))
  exact hlc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

/-! Part 2: the winding computation at a straight corner. -/

lemma sub_mem_slitPlane {s δ : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ) {w : ℂ} (hw : ‖w‖ = 1)
    (hw1 : w ≠ 1) : (s : ℂ) - δ * w ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases him : w.im = 0
  · left
    have h2 : w.re * w.re = 1 := by
      have := Complex.sq_norm w
      rw [hw, Complex.normSq_apply, him] at this
      linarith
    rcases mul_self_eq_one_iff.1 h2 with h | h
    · exact absurd (Complex.ext (by simp [h]) (by simp [him])) hw1
    · simp [h]; linarith
  · right
    simp [him, hδ.ne']

lemma log_div_of_re_pos {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    log (x / y) = log x - log y := by
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx
  have hy0 : y ≠ 0 := fun h => by simp [h] at hy
  have h1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hx))
  have h2 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hy))
  have e : x / y = exp (log x - log y) := by rw [exp_sub, exp_log hx0, exp_log hy0]
  rw [e, log_exp] <;> simp only [sub_im, log_im] <;> linarith [Real.pi_pos]

lemma one_sub_re_pos {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {w : ℂ} (hw : ‖w‖ = 1) :
    0 < ((1 : ℂ) - δ * w).re := by
  have := (abs_le.1 ((Complex.abs_re_le_norm w).trans hw.le)).2
  simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  nlinarith

/-- The segment from `v` to `v + a`. -/
def segOut (v a : ℂ) : Path v (v + a) where
  toFun t := v + ((t : ℝ) : ℂ) * a
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- An explicit logarithm of `(s a - δ c) / (s a - δ d)` along `s ∈ [0, 1]`. -/
noncomputable def radLift (a c d : ℂ) (δ s : ℝ) : ℂ :=
  log ((s : ℂ) - δ * (c / a)) - log ((s : ℂ) - δ * (d / a))

section radial
variable {a c d : ℂ} {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (ha : ‖a‖ = ρ) (hc : ‖c‖ = ρ)
  (hd : ‖d‖ = ρ) (hca : c ≠ a) (hda : d ≠ a)
include hρ hδ ha hc hd hca hda

omit hc hd hca hda in
lemma radLift_slit {x : ℂ} (hx : ‖x‖ = ρ) (hxa : x ≠ a) {s : ℝ} (hs : 0 ≤ s) :
    (s : ℂ) - δ * (x / a) ∈ slitPlane := by
  have ha0 : a ≠ 0 := by intro h; rw [h, norm_zero] at ha; linarith
  refine sub_mem_slitPlane hs hδ ?_ ?_
  · rw [norm_div, hx, ha, div_self hρ.ne']
  · rwa [Ne, div_eq_one_iff_eq ha0]

lemma continuous_radLift : Continuous fun t : unitInterval => radLift a c d δ t := by
  unfold radLift
  refine Continuous.sub ?_ ?_
  · exact ((continuous_ofReal.comp continuous_subtype_val).sub continuous_const).clog
      (fun t => radLift_slit hρ hδ ha hc hca t.2.1)
  · exact ((continuous_ofReal.comp continuous_subtype_val).sub continuous_const).clog
      (fun t => radLift_slit hρ hδ ha hd hda t.2.1)

lemma radLift_exp {s : ℝ} (hs : 0 ≤ s) :
    exp (radLift a c d δ s) = ((s : ℂ) * a - δ * c) / ((s : ℂ) * a - δ * d) := by
  have ha0 : a ≠ 0 := by intro h; rw [h, norm_zero] at ha; linarith
  have h1 := radLift_slit hρ hδ ha hc hca hs
  have h2 := radLift_slit hρ hδ ha hd hda hs
  rw [radLift, exp_sub, exp_log (slitPlane_ne_zero h1), exp_log (slitPlane_ne_zero h2)]
  have e1 : (s : ℂ) - δ * (c / a) = ((s : ℂ) * a - δ * c) / a := by field_simp
  have e2 : (s : ℂ) - δ * (d / a) = ((s : ℂ) * a - δ * d) / a := by field_simp
  rw [e1, e2, div_div_div_cancel_right₀ ha0]

omit hca hda in
lemma radLift_zero : radLift a c d δ 0 = log (-(c / a)) - log (-(d / a)) := by
  have ha0 : a ≠ 0 := by intro h; rw [h, norm_zero] at ha; linarith
  have hc0 : c ≠ 0 := by intro h; rw [h, norm_zero] at hc; linarith
  have hd0 : d ≠ 0 := by intro h; rw [h, norm_zero] at hd; linarith
  have e : ∀ x : ℂ, ((0 : ℝ) : ℂ) - δ * x = (δ : ℂ) * (-x) := fun x => by push_cast; ring
  rw [radLift, e, e, log_ofReal_mul hδ (neg_ne_zero.2 (div_ne_zero hc0 ha0)),
    log_ofReal_mul hδ (neg_ne_zero.2 (div_ne_zero hd0 ha0))]
  ring

omit hca hda in
lemma radLift_one (hδ1 : δ < 1) :
    radLift a c d δ 1 = log ((a - δ * c) / (a - δ * d)) := by
  have ha0 : a ≠ 0 := by intro h; rw [h, norm_zero] at ha; linarith
  have hu : ∀ {x : ℂ}, ‖x‖ = ρ → ‖x / a‖ = 1 := fun hx => by
    rw [norm_div, hx, ha, div_self hρ.ne']
  have e : (a - δ * c) / (a - δ * d) = (1 - δ * (c / a)) / (1 - δ * (d / a)) := by
    rw [mul_div_assoc', mul_div_assoc', one_sub_div ha0, one_sub_div ha0,
      div_div_div_cancel_right₀ ha0]
  rw [e, log_div_of_re_pos (one_sub_re_pos hδ.le hδ1 (hu hc)) (one_sub_re_pos hδ.le hδ1 (hu hd)),
    radLift]
  push_cast; rfl

/-- The lift along a radial segment, as a path in `ℂ`. -/
noncomputable def radPath : Path (radLift a c d δ 0) (radLift a c d δ 1) where
  toFun t := radLift a c d δ t
  continuous_toFun := continuous_radLift hρ hδ ha hc hd hca hda
  source' := by simp
  target' := by simp

lemma radPath_exp (s : unitInterval) :
    exp (radPath hρ hδ ha hc hd hca hda s) = ((s : ℂ) * a - δ * c) / ((s : ℂ) * a - δ * d) :=
  radLift_exp hρ hδ ha hc hd hca hda s.2.1

end radial

theorem corner_wind (v a b c d : ℂ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (hδ3 : δ < 1 / 3)
    (ha : ‖a‖ = ρ) (hb : ‖b‖ = ρ) (hc : ‖c‖ = ρ) (hd : ‖d‖ = ρ)
    (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b)
    (β : Path (v + a) (v + b)) (hβ : ∀ t, ρ ≤ ‖β t - v‖) :
    wind (fun t => ((segOut v a).trans (β.trans (segOut v b).symm) t - (v + δ * c)) /
        ((segOut v a).trans (β.trans (segOut v b).symm) t - (v + δ * d))) =
      (log (-(c / b)) - log (-(d / b))) - (log (-(c / a)) - log (-(d / a))) := by
  set γ := (segOut v a).trans (β.trans (segOut v b).symm) with hγ
  set p := v + (δ : ℂ) * c with hp
  set q := v + (δ : ℂ) * d with hq
  let R : ℂ → ℂ := fun z => (z - p) / (z - q)
  show wind (fun t => R (γ t)) = _
  have hδ1 : δ < 1 := by linarith
  -- far estimate
  have hfar : ∀ z, ρ ≤ ‖z - v‖ → z - q ≠ 0 ∧ 0 < (R z).re := by
    intro z hz
    have hdq : ‖(δ : ℂ) * d‖ = δ * ρ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le, hd]
    have hdc : ‖(δ : ℂ) * (d - c)‖ ≤ 2 * δ * ρ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      have := norm_sub_le d c
      rw [hd, hc] at this; nlinarith
    have hzq : (1 - δ) * ρ ≤ ‖z - q‖ := by
      have e : z - q = (z - v) - (δ : ℂ) * d := by rw [hq]; ring
      rw [e]
      have := norm_sub_norm_le (z - v) ((δ : ℂ) * d)
      rw [hdq] at this; nlinarith
    have hzq0 : z - q ≠ 0 := by
      intro h; rw [h, norm_zero] at hzq; nlinarith
    refine ⟨hzq0, re_pos_of_norm_sub_one_lt ?_⟩
    have e : R z - 1 = ((δ : ℂ) * (d - c)) / (z - q) := by
      simp only [R]; field_simp; rw [hp, hq]; ring
    rw [e, norm_div, div_lt_one (norm_pos_iff.2 hzq0)]
    nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - 3 * δ) hρ]
  -- the three lifts
  let L1 := radPath hρ hδ ha hc hd hca hda
  let L3 := radPath hρ hδ hb hc hd hcb hdb
  have hβc : Continuous fun t => R (β t) :=
    (β.continuous.sub continuous_const).div (β.continuous.sub continuous_const)
      (fun t => (hfar _ (hβ t)).1)
  let L2 : Path (log (R (v + a))) (log (R (v + b))) :=
    { toFun := fun t => log (R (β t))
      continuous_toFun := hβc.clog (fun t => mem_slitPlane_iff.2 (Or.inl (hfar _ (hβ t)).2))
      source' := by simp only [Path.source]
      target' := by simp only [Path.target] }
  have eRa : R (v + a) = (a - δ * c) / (a - δ * d) := by
    simp only [R, hp, hq]; congr 1 <;> ring
  have eRb : R (v + b) = (b - δ * c) / (b - δ * d) := by
    simp only [R, hp, hq]; congr 1 <;> ring
  have j1 : radLift a c d δ 1 = log (R (v + a)) := by
    rw [eRa]; exact radLift_one hρ hδ ha hc hd hδ1
  have j2 : radLift b c d δ 1 = log (R (v + b)) := by
    rw [eRb]; exact radLift_one hρ hδ hb hc hd hδ1
  let Λ := L1.trans ((L2.cast j1 j2).trans L3.symm)
  have hL1 : ∀ s : unitInterval, exp (L1 s) = R (segOut v a s) := by
    intro s
    rw [radPath_exp]
    simp only [R, segOut, Path.coe_mk_mk, hp, hq]; congr 1 <;> ring
  have hL3 : ∀ s : unitInterval, exp (L3 s) = R (segOut v b s) := by
    intro s
    rw [radPath_exp]
    simp only [R, segOut, Path.coe_mk_mk, hp, hq]; congr 1 <;> ring
  have hL2 : ∀ s, exp (L2 s) = R (β s) := fun s =>
    exp_log (slitPlane_ne_zero (mem_slitPlane_iff.2 (Or.inl (hfar _ (hβ s)).2)))
  have hΛ : IsLogLift (fun t => R (γ t)) Λ := by
    refine ⟨Λ.continuous, fun t => ?_⟩
    simp only [Λ, γ, Path.trans_apply, Path.cast_coe, Path.symm_apply, Function.comp_apply]
    split_ifs
    · exact hL1 _
    · exact hL2 _
    · exact hL3 _
  rw [wind_eq hΛ, Path.target, Path.source, radLift_zero hρ hδ ha hc hd,
    radLift_zero hρ hδ hb hc hd]


/-! Part 3: a straight corner with two separated directions forces a relation. -/

lemma mem_range_segOut {v x z : ℂ} (h : z ∈ range (segOut v x)) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ z = v + s * x := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t, t.2.1, t.2.2, rfl⟩

lemma mem_segment_ray {v x y z : ℂ} {δ : ℝ} (hδ1 : δ ≤ 1) (hy : v + x = y)
    (h : z ∈ segment ℝ (v + δ * x) y) : ∃ s : ℝ, δ ≤ s ∧ s ≤ 1 ∧ z = v + s * x := by
  subst hy
  rw [segment_eq_image'] at h
  obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := h
  refine ⟨δ + θ * (1 - δ), by nlinarith, by nlinarith, ?_⟩
  simp only [Complex.real_smul]; push_cast; ring

lemma ray_norm {v x z : ℂ} {ρ s : ℝ} (hx : ‖x‖ = ρ) (hs0 : 0 ≤ s) (hz : z = v + s * x) :
    ‖z - v‖ = s * ρ := by
  rw [hz, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0, hx]

lemma ray_ray {v x y z : ℂ} {ρ s t : ℝ} (hρ : 0 < ρ) (hx : ‖x‖ = ρ) (hy : ‖y‖ = ρ) (hs : 0 < s)
    (ht : 0 ≤ t) (hzs : z = v + s * x) (hzt : z = v + t * y) : x = y := by
  have h1 := ray_norm hx hs.le hzs
  have h2 := ray_norm hy ht hzt
  have hst : s = t := mul_right_cancel₀ hρ.ne' (h1.symm.trans h2)
  subst hst
  have : (s : ℂ) * x = s * y := by linear_combination hzs.symm.trans hzt
  exact mul_left_cancel₀ (by exact_mod_cast hs.ne') this

theorem config_relation (v : ℂ) {ρ : ℝ} (hρ : 0 < ρ) {wj wk wl wm hj hk hl hm : ℂ}
    (Oj : Path wj hj) (Ok : Path wk hk) (Ol : Path wl hl) (Om : Path wm hm)
    (Fjk : Path wj wk) (Flm : Path wl wm)
    (hhj : ‖hj - v‖ = ρ) (hhk : ‖hk - v‖ = ρ) (hhl : ‖hl - v‖ = ρ) (hhm : ‖hm - v‖ = ρ)
    (hOj : ∀ t, ρ ≤ ‖Oj t - v‖) (hOk : ∀ t, ρ ≤ ‖Ok t - v‖)
    (hOl : ∀ t, ρ ≤ ‖Ol t - v‖) (hOm : ∀ t, ρ ≤ ‖Om t - v‖)
    (hFjk : ∀ t, ρ < ‖Fjk t - v‖) (hFlm : ∀ t, ρ < ‖Flm t - v‖)
    (dlj : Disjoint (range Ol) (range Oj)) (dlk : Disjoint (range Ol) (range Ok))
    (dmj : Disjoint (range Om) (range Oj)) (dmk : Disjoint (range Om) (range Ok))
    (dlF : Disjoint (range Ol) (range Fjk)) (dmF : Disjoint (range Om) (range Fjk))
    (djF : Disjoint (range Oj) (range Flm)) (dkF : Disjoint (range Ok) (range Flm))
    (dFF : Disjoint (range Fjk) (range Flm)) :
    (log (-((hl - v) / (hk - v))) - log (-((hm - v) / (hk - v)))) -
      (log (-((hl - v) / (hj - v))) - log (-((hm - v) / (hj - v)))) = 0 := by
  have ea : v + (hj - v) = hj := by ring
  have eb : v + (hk - v) = hk := by ring
  have mj : hj ∈ range Oj := ⟨1, Oj.target⟩
  have mk : hk ∈ range Ok := ⟨1, Ok.target⟩
  have ml : hl ∈ range Ol := ⟨1, Ol.target⟩
  have mm : hm ∈ range Om := ⟨1, Om.target⟩
  have hca : hl - v ≠ hj - v := fun h => dlj.ne_of_mem ml mj (sub_left_inj.1 h)
  have hcb : hl - v ≠ hk - v := fun h => dlk.ne_of_mem ml mk (sub_left_inj.1 h)
  have hda : hm - v ≠ hj - v := fun h => dmj.ne_of_mem mm mj (sub_left_inj.1 h)
  have hdb : hm - v ≠ hk - v := fun h => dmk.ne_of_mem mm mk (sub_left_inj.1 h)
  let β : Path (v + (hj - v)) (v + (hk - v)) := (Oj.symm.trans (Fjk.trans Ok)).cast ea eb
  have hβr : ∀ t, β t ∈ range Oj ∨ β t ∈ range Fjk ∨ β t ∈ range Ok := by
    intro t
    have : β t ∈ range (Oj.symm.trans (Fjk.trans Ok)) := ⟨t, rfl⟩
    rw [Path.trans_range, Path.trans_range, Path.symm_range] at this
    rcases this with h | h | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]
  have hβ : ∀ t, ρ ≤ ‖β t - v‖ := by
    intro t
    rcases hβr t with ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [← hs]; exact hOj s
    · rw [← hs]; exact (hFjk s).le
    · rw [← hs]; exact hOk s
  have hcw := corner_wind v (hj - v) (hk - v) (hl - v) (hm - v) (δ := 1 / 4) hρ (by norm_num)
    (by norm_num) hhj hhk hhl hhm hca hcb hda hdb β hβ
  set γ := (segOut v (hj - v)).trans (β.trans (segOut v (hk - v)).symm) with hγ
  have hγr : ∀ z ∈ range γ, z ∈ range (segOut v (hj - v)) ∨ z ∈ range Oj ∨ z ∈ range Fjk ∨
      z ∈ range Ok ∨ z ∈ range (segOut v (hk - v)) := by
    intro z hz
    rw [hγ, Path.trans_range, Path.trans_range, Path.symm_range] at hz
    rcases hz with h | ⟨t, rfl⟩ | h
    · exact Or.inl h
    · rcases hβr t with h | h | h
      exacts [Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr (Or.inl h)))]
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  -- points far from `v` that avoid the far part of `γ` avoid `γ`
  have K2 : ∀ z, ρ ≤ ‖z - v‖ → z ∉ range Oj → z ∉ range Fjk → z ∉ range Ok → z ∉ range γ := by
    intro z hz h1 h2 h3 hzγ
    rcases hγr z hzγ with h | h | h | h | h
    · obtain ⟨s, hs0, hs1, rfl⟩ := mem_range_segOut h
      rw [ray_norm hhj hs0 rfl] at hz
      have : s = 1 := by nlinarith
      subst this
      apply h1; convert mj using 1; push_cast; ring
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · obtain ⟨s, hs0, hs1, rfl⟩ := mem_range_segOut h
      rw [ray_norm hhk hs0 rfl] at hz
      have : s = 1 := by nlinarith
      subst this
      apply h3; convert mk using 1; push_cast; ring
  -- points on another spoke near `v` avoid `γ`
  have K1 : ∀ (x : ℂ) (s : ℝ) (z : ℂ), ‖x‖ = ρ → 1 / 4 ≤ s → s ≤ 1 → z = v + s * x →
      v + x ∉ range Oj → v + x ∉ range Ok → x ≠ hj - v → x ≠ hk - v → z ∉ range γ := by
    intro x s z hx hs0 hs1 hz h1 h2 h3 h4 hzγ
    have hsp : 0 < s := lt_of_lt_of_le (by norm_num) hs0
    have hzn := ray_norm hx hsp.le hz
    rcases hγr z hzγ with h | ⟨u, hu⟩ | ⟨u, hu⟩ | ⟨u, hu⟩ | h
    · obtain ⟨t, ht0, -, hzt⟩ := mem_range_segOut h
      exact h3 (ray_ray hρ hx hhj hsp ht0 hz hzt)
    · have := hOj u; rw [hu, hzn] at this
      have : s = 1 := by nlinarith
      subst this
      exact h1 ⟨u, by rw [hu, hz]; push_cast; ring⟩
    · have := hFjk u; rw [hu, hzn] at this; nlinarith
    · have := hOk u; rw [hu, hzn] at this
      have : s = 1 := by nlinarith
      subst this
      exact h2 ⟨u, by rw [hu, hz]; push_cast; ring⟩
    · obtain ⟨t, ht0, -, hzt⟩ := mem_range_segOut h
      exact h4 (ray_ray hρ hx hhk hsp ht0 hz hzt)
  set p := v + (((1 : ℝ) / 4 : ℝ) : ℂ) * (hl - v) with hp
  set q := v + (((1 : ℝ) / 4 : ℝ) : ℂ) * (hm - v) with hq
  set S := (((segment ℝ p hl ∪ range Ol) ∪ range Flm) ∪ range Om) ∪ segment ℝ q hm with hS_def
  have hS : IsPreconnected S := by
    have A1 : IsPreconnected (segment ℝ p hl ∪ range Ol) :=
      IsPreconnected.union hl (right_mem_segment ℝ p hl) ml (convex_segment p hl).isPreconnected
        (isPreconnected_range Ol.continuous)
    have A2 : IsPreconnected ((segment ℝ p hl ∪ range Ol) ∪ range Flm) :=
      IsPreconnected.union wl (Or.inr ⟨0, Ol.source⟩) ⟨0, Flm.source⟩ A1
        (isPreconnected_range Flm.continuous)
    have A3 : IsPreconnected (((segment ℝ p hl ∪ range Ol) ∪ range Flm) ∪ range Om) :=
      IsPreconnected.union wm (Or.inr ⟨1, Flm.target⟩) ⟨0, Om.source⟩ A2
        (isPreconnected_range Om.continuous)
    exact IsPreconnected.union hm (Or.inr mm) (right_mem_segment ℝ q hm) A3
      (convex_segment q hm).isPreconnected
  have hS_disj : ∀ z ∈ S, z ∉ range γ := by
    intro z hz
    rcases hz with (((hz | ⟨u, rfl⟩) | ⟨u, rfl⟩) | ⟨u, rfl⟩) | hz
    · obtain ⟨s, hs0, hs1, hzs⟩ := mem_segment_ray (by norm_num)
        (show v + (hl - v) = hl by ring) hz
      refine K1 (hl - v) s z hhl hs0 hs1 hzs ?_ ?_ hca hcb
      · rw [show v + (hl - v) = hl by ring]; exact Set.disjoint_left.1 dlj ml
      · rw [show v + (hl - v) = hl by ring]; exact Set.disjoint_left.1 dlk ml
    · exact K2 _ (hOl u) (Set.disjoint_left.1 dlj ⟨u, rfl⟩) (Set.disjoint_left.1 dlF ⟨u, rfl⟩)
        (Set.disjoint_left.1 dlk ⟨u, rfl⟩)
    · exact K2 _ (hFlm u).le (Set.disjoint_right.1 djF ⟨u, rfl⟩)
        (Set.disjoint_right.1 dFF ⟨u, rfl⟩) (Set.disjoint_right.1 dkF ⟨u, rfl⟩)
    · exact K2 _ (hOm u) (Set.disjoint_left.1 dmj ⟨u, rfl⟩) (Set.disjoint_left.1 dmF ⟨u, rfl⟩)
        (Set.disjoint_left.1 dmk ⟨u, rfl⟩)
    · obtain ⟨s, hs0, hs1, hzs⟩ := mem_segment_ray (by norm_num)
        (show v + (hm - v) = hm by ring) hz
      refine K1 (hm - v) s z hhm hs0 hs1 hzs ?_ ?_ hda hdb
      · rw [show v + (hm - v) = hm by ring]; exact Set.disjoint_left.1 dmj mm
      · rw [show v + (hm - v) = hm by ring]; exact Set.disjoint_left.1 dmk mm
  have hpS : p ∈ S := Or.inl (Or.inl (Or.inl (Or.inl (left_mem_segment ℝ p hl))))
  have hqS : q ∈ S := Or.inr (left_mem_segment ℝ q hm)
  have hWeq : W γ p = W γ q :=
    W_eq_of_isPreconnected γ.continuous (by rw [γ.source, γ.target]) hS hS_disj hpS hqS
  have hne : ∀ x ∈ S, ∀ t, γ t - x ≠ 0 := fun x hx t h => hS_disj x hx ⟨t, sub_eq_zero.1 h⟩
  have key : wind (fun t => (γ t - p) / (γ t - q)) = 0 := by
    rw [wind_div (f := fun t => γ t - p) (g := fun t => γ t - q)
      (γ.continuous.sub continuous_const) (γ.continuous.sub continuous_const)
      (hne p hpS) (hne q hqS)]
    exact sub_eq_zero.2 hWeq
  rw [← hcw]
  convert key using 4

lemma log_neg_div_antisymm {x y : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hx : ‖x‖ = ρ) (hy : ‖y‖ = ρ)
    (hxy : x ≠ y) : log (-(y / x)) = -log (-(x / y)) := by
  have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hx; linarith
  have hy0 : y ≠ 0 := by intro h; rw [h, norm_zero] at hy; linarith
  have e : -(y / x) = (-(x / y))⁻¹ := by field_simp
  rw [e, log_inv]
  intro hπ
  rw [arg_eq_pi_iff] at hπ
  obtain ⟨hre, him⟩ := hπ
  have hn : ‖x / y‖ = 1 := by rw [norm_div, hx, hy, div_self hρ.ne']
  have h1 : (x / y).im = 0 := by simpa using him
  have h2 : 0 < (x / y).re := by simp only [neg_re] at hre; linarith
  have h3 : (x / y).re * (x / y).re = 1 := by
    have := Complex.sq_norm (x / y); rw [hn, normSq_apply, h1] at this; linarith
  have h4 : (x / y).re = 1 := by
    rcases mul_self_eq_one_iff.1 h3 with h | h
    · exact h
    · linarith
  have : x / y = 1 := Complex.ext (by simp [h4]) (by simp [h1])
  exact hxy ((div_eq_one_iff_eq hy0).1 this)

theorem final_contradiction {d1 d2 d3 d4 : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (h1 : ‖d1‖ = ρ)
    (h2 : ‖d2‖ = ρ) (h3 : ‖d3‖ = ρ) (h4 : ‖d4‖ = ρ) (d23 : d2 ≠ d3) (d24 : d2 ≠ d4)
    (d34 : d3 ≠ d4)
    (c1 : (log (-(d2 / d3)) - log (-(d4 / d3))) - (log (-(d2 / d1)) - log (-(d4 / d1))) = 0)
    (c2 : (log (-(d3 / d2)) - log (-(d4 / d2))) - (log (-(d3 / d1)) - log (-(d4 / d1))) = 0)
    (c3 : (log (-(d2 / d4)) - log (-(d3 / d4))) - (log (-(d2 / d1)) - log (-(d3 / d1))) = 0) :
    False := by
  have n1 : d1 ≠ 0 := by intro h; rw [h, norm_zero] at h1; linarith
  have n2 : d2 ≠ 0 := by intro h; rw [h, norm_zero] at h2; linarith
  have n4 : d4 ≠ 0 := by intro h; rw [h, norm_zero] at h4; linarith
  have a1 := log_neg_div_antisymm hρ h2 h3 d23
  have a2 := log_neg_div_antisymm hρ h3 h4 d34
  have a3 := log_neg_div_antisymm hρ h2 h4 d24
  have hX : log (-(d2 / d4)) - log (-(d2 / d1)) + log (-(d4 / d1)) = 0 := by
    linear_combination (c1 + c2 + c3 - a1 + a2 + a3) / 2
  have hexp : exp (log (-(d2 / d4)) - log (-(d2 / d1)) + log (-(d4 / d1))) = -1 := by
    rw [exp_add, exp_sub, exp_log (neg_ne_zero.2 (div_ne_zero n2 n4)),
      exp_log (neg_ne_zero.2 (div_ne_zero n2 n1)), exp_log (neg_ne_zero.2 (div_ne_zero n4 n1))]
    field_simp
  rw [hX, exp_zero] at hexp
  norm_num at hexp


/-! Part 4: from a crossing-free drawing of K₅ to three corner configurations. -/

lemma exists_hit {a v : ℂ} (Q : Path a v) {ρ : ℝ} (hρ : 0 < ρ) (ha : ρ < ‖a - v‖) :
    ∃ τ : ℝ, τ ∈ Icc (0 : ℝ) 1 ∧ ‖Q.extend τ - v‖ = ρ ∧
      ∀ s ∈ Icc (0 : ℝ) τ, ρ ≤ ‖Q.extend s - v‖ := by
  have hc : Continuous fun s => ‖Q.extend s - v‖ := (Q.continuous_extend.sub continuous_const).norm
  set T := Icc (0 : ℝ) 1 ∩ {s | ‖Q.extend s - v‖ ≤ ρ} with hT
  have hTc : IsClosed T := isClosed_Icc.inter (isClosed_le hc continuous_const)
  have h1 : (1 : ℝ) ∈ T := ⟨⟨zero_le_one, le_rfl⟩, by simp [hρ.le]⟩
  have hbdd : BddBelow T := ⟨0, fun s hs => hs.1.1⟩
  have hτT : sInf T ∈ T := hTc.csInf_mem ⟨1, h1⟩ hbdd
  have hlow : ∀ s, 0 ≤ s → s < sInf T → ρ < ‖Q.extend s - v‖ := by
    intro s hs0 hsτ
    by_contra h
    exact absurd (csInf_le hbdd ⟨⟨hs0, (hsτ.trans_le hτT.1.2).le⟩, not_lt.1 h⟩) (not_le.2 hsτ)
  have hτpos : 0 < sInf T := by
    rcases eq_or_lt_of_le hτT.1.1 with h | h
    · exfalso
      have := hτT.2
      rw [← h] at this
      change ‖Q.extend 0 - v‖ ≤ ρ at this
      rw [Q.extend_zero] at this
      linarith
    · exact h
  have hge : ρ ≤ ‖Q.extend (sInf T) - v‖ := by
    have hcl : IsClosed {s : ℝ | ρ ≤ ‖Q.extend s - v‖} := isClosed_le continuous_const hc
    have hsub : Ico 0 (sInf T) ⊆ {s : ℝ | ρ ≤ ‖Q.extend s - v‖} :=
      fun s hs => (hlow s hs.1 hs.2).le
    have := hcl.closure_subset_iff.2 hsub
    rw [closure_Ico hτpos.ne] at this
    exact this ⟨hτpos.le, le_rfl⟩
  refine ⟨sInf T, hτT.1, le_antisymm hτT.2 hge, fun s hs => ?_⟩
  rcases eq_or_lt_of_le hs.2 with h | h
  · rw [h]; exact hge
  · exact (hlow s hs.1 h).le

/-- The initial part of `Q` up to parameter `τ`. -/
noncomputable def outerPath {a v : ℂ} (Q : Path a v) (τ : ℝ) : Path a (Q.extend τ) where
  toFun t := Q.extend (τ * t)
  continuous_toFun := Q.continuous_extend.comp (continuous_const.mul continuous_subtype_val)
  source' := by simp
  target' := by simp

lemma outerPath_mem {a v : ℂ} (Q : Path a v) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (t : unitInterval) : ∃ s : unitInterval, (s : ℝ) ≤ τ ∧ outerPath Q τ t = Q s :=
  ⟨⟨τ * t, mul_nonneg hτ.1 t.2.1, mul_le_one₀ hτ.2 t.2.1 t.2.2⟩,
    mul_le_of_le_one_right hτ.1 t.2.2, Path.extend_apply Q _⟩

open OMA.S_opg_crossing_numbers_and_coloring

/-- The plane `ℝ × ℝ` as `ℂ`. -/
noncomputable def toC (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * I

lemma continuous_toC : Continuous toC := by unfold toC; fun_prop

lemma toC_injective : Function.Injective toC := by
  intro p q h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [toC] at h1 h2
  exact Prod.ext h1 h2

/-- The edge `{x, y}` of `K₅`. -/
def edge (x y : Fin 5) (h : x ≠ y) : (⊤ : SimpleGraph (Fin 5)).edgeSet :=
  ⟨s(x, y), by simpa using h⟩

lemma mem_edge {x y a : Fin 5} {h : x ≠ y} : a ∈ (edge x y h).1 ↔ a = x ∨ a = y :=
  Sym2.mem_iff

section drawing
variable (D : Drawing (⊤ : SimpleGraph (Fin 5)))

/-- The image in `ℂ` of the arc of an edge. -/
def Img (e : (⊤ : SimpleGraph (Fin 5)).edgeSet) : Set ℂ :=
  (fun t => toC (D.arc e t)) '' Icc 0 1

lemma isCompact_Img (e : (⊤ : SimpleGraph (Fin 5)).edgeSet) : IsCompact (Img D e) :=
  isCompact_Icc.image_of_continuousOn (continuous_toC.comp_continuousOn (D.arc_cont e))

lemma arc_end_mem (e : (⊤ : SimpleGraph (Fin 5)).edgeSet) {t : ℝ} (ht : t = 0 ∨ t = 1) :
    ∃ a ∈ e.1, D.arc e t = D.pos a := by
  have hm : D.arc e t ∈ s(D.arc e 0, D.arc e 1) := by rcases ht with rfl | rfl <;> simp
  rw [D.arc_ends e, Sym2.mem_map] at hm
  obtain ⟨a, ha, h⟩ := hm
  exact ⟨a, ha, h.symm⟩

lemma Icc_dichotomy {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : u ∈ Ioo (0 : ℝ) 1 ∨ (u = 0 ∨ u = 1) := by
  rcases eq_or_lt_of_le hu.1 with h | h
  · exact Or.inr (Or.inl h.symm)
  rcases eq_or_lt_of_le hu.2 with h' | h'
  · exact Or.inr (Or.inr h')
  · exact Or.inl ⟨h, h'⟩

lemma mem_of_pos_mem_Img {e : (⊤ : SimpleGraph (Fin 5)).edgeSet} {a : Fin 5}
    (h : toC (D.pos a) ∈ Img D e) : a ∈ e.1 := by
  obtain ⟨t, ht, he⟩ := h
  have he' : D.arc e t = D.pos a := toC_injective he
  rcases Icc_dichotomy ht with hint | hend
  · exact absurd ⟨a, he'.symm⟩ (D.arc_avoids e t hint)
  · obtain ⟨b, hb, hb'⟩ := arc_end_mem D e hend
    rw [he'] at hb'
    rwa [D.pos_inj hb']

lemma Img_inter (hD : crossings D = ∅) {e f : (⊤ : SimpleGraph (Fin 5)).edgeSet} (hef : e ≠ f)
    {z : ℂ} (hze : z ∈ Img D e) (hzf : z ∈ Img D f) :
    ∃ a, a ∈ e.1 ∧ a ∈ f.1 ∧ z = toC (D.pos a) := by
  obtain ⟨t, ht, rfl⟩ := hze
  obtain ⟨s, hs, hst⟩ := hzf
  have hst' : D.arc f s = D.arc e t := toC_injective hst
  rcases Icc_dichotomy ht with hti | hte <;> rcases Icc_dichotomy hs with hsi | hse
  · exfalso
    have hc : (s(e, f), D.arc e t) ∈ crossings D := by
      refine ⟨by simpa using hef, fun g hg => ?_⟩
      rcases Sym2.mem_iff.1 hg with rfl | rfl
      · exact ⟨t, hti, rfl⟩
      · exact ⟨s, hsi, hst'⟩
    rw [hD] at hc; exact hc
  · exfalso
    obtain ⟨b, -, hb⟩ := arc_end_mem D f hse
    exact D.arc_avoids e t hti ⟨b, by rw [← hb, hst']⟩
  · exfalso
    obtain ⟨b, -, hb⟩ := arc_end_mem D e hte
    exact D.arc_avoids f s hsi ⟨b, by rw [← hb, hst']⟩
  · obtain ⟨a, ha, hae⟩ := arc_end_mem D e hte
    obtain ⟨b, hb, hbf⟩ := arc_end_mem D f hse
    have hab : a = b := D.pos_inj (by rw [← hae, ← hbf, hst'])
    subst hab
    exact ⟨a, ha, hb, by simp only [hae]⟩

lemma joinedIn_Img (e : (⊤ : SimpleGraph (Fin 5)).edgeSet) {x y : Fin 5} (he : e.1 = s(x, y)) :
    JoinedIn (Img D e) (toC (D.pos x)) (toC (D.pos y)) := by
  have base : JoinedIn (Img D e) (toC (D.arc e 0)) (toC (D.arc e 1)) :=
    JoinedIn.ofLine (continuous_toC.comp_continuousOn (D.arc_cont e)) rfl rfl subset_rfl
  have h := D.arc_ends e
  rw [he, Sym2.map_mk, Sym2.eq_iff] at h
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rwa [h0, h1] at base
  · rw [h0, h1] at base; exact base.symm

open Classical in
/-- A path from vertex `x` to vertex `y` inside the arc of the edge `{x, y}`. -/
noncomputable def P (x y : Fin 5) : Path (toC (D.pos x)) (toC (D.pos y)) :=
  if h : x ≠ y then (joinedIn_Img D (edge x y h) rfl).somePath
  else (segOut (toC (D.pos x)) (toC (D.pos y) - toC (D.pos x))).cast rfl (by ring)

lemma P_mem {x y : Fin 5} (h : x ≠ y) (t : unitInterval) : P D x y t ∈ Img D (edge x y h) := by
  unfold P
  rw [dif_pos h]
  exact JoinedIn.somePath_mem _ t

lemma pos_mem_Img_left {x y : Fin 5} (h : x ≠ y) : toC (D.pos x) ∈ Img D (edge x y h) :=
  (joinedIn_Img D (edge x y h) rfl).source_mem

lemma Img_disjoint (hD : crossings D = ∅) {x y z w : Fin 5} (hxy : x ≠ y) (hzw : z ≠ w)
    (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) :
    Disjoint (Img D (edge x y hxy)) (Img D (edge z w hzw)) := by
  rw [Set.disjoint_left]
  intro p hp hq
  have hne : edge x y hxy ≠ edge z w hzw := by
    intro h
    have := congrArg Subtype.val h
    simp only [edge, Sym2.eq_iff] at this
    tauto
  obtain ⟨a, ha1, ha2, -⟩ := Img_inter D hD hne hp hq
  rw [mem_edge] at ha1 ha2
  rcases ha1 with rfl | rfl <;> rcases ha2 with h | h <;> tauto

lemma Img_star (hD : crossings D = ∅) {x y z : Fin 5} (hyx : y ≠ x) (hzx : z ≠ x) (hyz : y ≠ z)
    {p : ℂ} (hp : p ∈ Img D (edge y x hyx)) (hq : p ∈ Img D (edge z x hzx)) :
    p = toC (D.pos x) := by
  have hne : edge y x hyx ≠ edge z x hzx := by
    intro h
    have := congrArg Subtype.val h
    simp only [edge, Sym2.eq_iff] at this
    tauto
  obtain ⟨a, ha1, ha2, rfl⟩ := Img_inter D hD hne hp hq
  rw [mem_edge] at ha1 ha2
  rcases ha1 with rfl | rfl
  · rcases ha2 with h | h
    · exact absurd h hyz
    · rw [h]
  · rfl

end drawing

/-- **Non-planarity of K₅**: every drawing of `K₅` has a crossing. -/
theorem crossingCount_K5_ne_zero (D : Drawing (⊤ : SimpleGraph (Fin 5))) :
    crossingCount D ≠ 0 := by
  intro h0
  have hD : crossings D = ∅ := Set.encard_eq_zero.1 h0
  set v := toC (D.pos 0) with hv
  -- a radius `ρ` such that the closed disc around `v` misses every edge not at `0`
  obtain ⟨ρ, hρ, hfar⟩ : ∃ ρ > 0, ∀ x y (hxy : x ≠ y), x ≠ 0 → y ≠ 0 →
      ∀ z ∈ Img D (edge x y hxy), ρ < ‖z - v‖ := by
    set K := ⋃ e : {e : (⊤ : SimpleGraph (Fin 5)).edgeSet // (0 : Fin 5) ∉ e.1}, Img D e.1
    have hK : IsClosed K := isClosed_iUnion_of_finite (fun e => (isCompact_Img D e.1).isClosed)
    have hvK : v ∉ K := by
      intro hm
      obtain ⟨e, he⟩ := Set.mem_iUnion.1 hm
      exact e.2 (mem_of_pos_mem_Img D he)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hK.isOpen_compl v hvK
    refine ⟨ε / 2, by linarith, fun x y hxy hx0 hy0 z hz => ?_⟩
    by_contra hle
    replace hle := not_lt.1 hle
    have hzK : z ∈ K := Set.mem_iUnion.2 ⟨⟨edge x y hxy, by
      rw [mem_edge]; rintro (h | h)
      · exact hx0 h.symm
      · exact hy0 h.symm⟩, hz⟩
    exact hball (by rw [Metric.mem_ball, dist_eq_norm]; linarith) hzK
  -- the first point where the arc from `j` to `0` reaches the circle of radius `ρ`
  have hpos_far : ∀ j : Fin 5, j ≠ 0 → ρ < ‖toC (D.pos j) - v‖ := by
    intro j hj
    obtain ⟨k, hk0, hkj⟩ : ∃ k : Fin 5, k ≠ 0 ∧ k ≠ j := by
      by_cases h1 : j = 1
      · exact ⟨2, by decide, by rw [h1]; decide⟩
      · exact ⟨1, by decide, Ne.symm h1⟩
    exact hfar j k (Ne.symm hkj) hj hk0 _ (pos_mem_Img_left D (Ne.symm hkj))
  have hτ : ∀ j : Fin 5, ∃ τ : ℝ, τ ∈ Icc (0 : ℝ) 1 ∧ (j ≠ 0 →
      ‖(P D j 0).extend τ - v‖ = ρ ∧ ∀ s ∈ Icc (0 : ℝ) τ, ρ ≤ ‖(P D j 0).extend s - v‖) := by
    intro j
    by_cases hj : j = 0
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, fun h => absurd hj h⟩
    · obtain ⟨τ, h1, h2, h3⟩ := exists_hit (P D j 0) hρ (hpos_far j hj)
      exact ⟨τ, h1, fun _ => ⟨h2, h3⟩⟩
  choose τ hτI hτ using hτ
  set O : ∀ j : Fin 5, Path (toC (D.pos j)) ((P D j 0).extend (τ j)) :=
    fun j => outerPath (P D j 0) (τ j) with hO
  set H : Fin 5 → ℂ := fun j => (P D j 0).extend (τ j) with hH
  have hO_mem : ∀ j (hj : j ≠ 0) t, O j t ∈ Img D (edge j 0 hj) ∧ ρ ≤ ‖O j t - v‖ := by
    intro j hj t
    obtain ⟨s, hsτ, hs⟩ := outerPath_mem (P D j 0) (hτI j) t
    have h2 := (hτ j hj).2 s ⟨s.2.1, hsτ⟩
    rw [Path.extend_extends'] at h2
    exact ⟨by rw [hO]; simp only; rw [hs]; exact P_mem D hj s,
      by rw [hO]; simp only; rw [hs]; exact h2⟩
  have dOO : ∀ j l (hj : j ≠ 0) (hl : l ≠ 0), l ≠ j → Disjoint (range (O l)) (range (O j)) := by
    intro j l hj hl hlj
    rw [Set.disjoint_left]
    rintro p ⟨t, rfl⟩ ⟨s, hs⟩
    have e := Img_star D hD hl hj hlj (hO_mem l hl t).1 (hs ▸ (hO_mem j hj s).1)
    have := (hO_mem l hl t).2
    rw [e, ← hv, sub_self, norm_zero] at this
    linarith
  have dOF : ∀ l j k (hl : l ≠ 0) (hjk : j ≠ k), j ≠ 0 → k ≠ 0 → l ≠ j → l ≠ k →
      Disjoint (range (O l)) (range (P D j k)) := by
    intro l j k hl hjk hj hk hlj hlk
    rw [Set.disjoint_left]
    rintro p ⟨t, rfl⟩ ⟨s, hs⟩
    exact Set.disjoint_left.1 (Img_disjoint D hD hl hjk hlj hlk (Ne.symm hj) (Ne.symm hk))
      (hO_mem l hl t).1 (hs ▸ P_mem D hjk s)
  have cfg : ∀ j k l m : Fin 5, j ≠ 0 → k ≠ 0 → l ≠ 0 → m ≠ 0 → j ≠ k → j ≠ l → j ≠ m →
      k ≠ l → k ≠ m → l ≠ m →
      (log (-((H l - v) / (H k - v))) - log (-((H m - v) / (H k - v)))) -
        (log (-((H l - v) / (H j - v))) - log (-((H m - v) / (H j - v)))) = 0 := by
    intro j k l m hj hk hl hm hjk hjl hjm hkl hkm hlm
    refine config_relation v hρ (O j) (O k) (O l) (O m) (P D j k) (P D l m)
      (hτ j hj).1 (hτ k hk).1 (hτ l hl).1 (hτ m hm).1
      (fun t => (hO_mem j hj t).2) (fun t => (hO_mem k hk t).2)
      (fun t => (hO_mem l hl t).2) (fun t => (hO_mem m hm t).2)
      (fun t => hfar j k hjk hj hk _ (P_mem D hjk t))
      (fun t => hfar l m hlm hl hm _ (P_mem D hlm t))
      (dOO j l hj hl (Ne.symm hjl)) (dOO k l hk hl (Ne.symm hkl))
      (dOO j m hj hm (Ne.symm hjm)) (dOO k m hk hm (Ne.symm hkm))
      (dOF l j k hl hjk hj hk (Ne.symm hjl) (Ne.symm hkl))
      (dOF m j k hm hjk hj hk (Ne.symm hjm) (Ne.symm hkm))
      (dOF j l m hj hlm hl hm hjl hjm) (dOF k l m hk hlm hl hm hkl hkm) ?_
    rw [Set.disjoint_left]
    rintro p ⟨t, rfl⟩ ⟨s, hs⟩
    exact Set.disjoint_left.1 (Img_disjoint D hD hjk hlm hjl hjm hkl hkm)
      (P_mem D hjk t) (hs ▸ P_mem D hlm s)
  have hHne : ∀ j l : Fin 5, j ≠ 0 → l ≠ 0 → j ≠ l → H j - v ≠ H l - v := by
    intro j l hj hl hjl h
    exact (dOO l j hl hj hjl).ne_of_mem ⟨1, (O j).target⟩ ⟨1, (O l).target⟩ (sub_left_inj.1 h)
  exact final_contradiction hρ (hτ 1 (by decide)).1 (hτ 2 (by decide)).1 (hτ 3 (by decide)).1
    (hτ 4 (by decide)).1 (hHne 2 3 (by decide) (by decide) (by decide))
    (hHne 2 4 (by decide) (by decide) (by decide)) (hHne 3 4 (by decide) (by decide) (by decide))
    (cfg 1 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide))
    (cfg 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide))
    (cfg 1 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide))

/-- The crossing number of `K₅` is at least `1`. -/
theorem one_le_crossingNumber_K5 : 1 ≤ crossingNumber (⊤ : SimpleGraph (Fin 5)) :=
  le_iInf fun D => Order.one_le_iff_ne_zero.2 (crossingCount_K5_ne_zero D)

end K5NonPlanar

namespace OMA.AlbertsonRegression

open OMA.S_opg_crossing_numbers_and_coloring

/-- **Regression:** `cr K₅ = 1`. -/
theorem crossingNumber_K5 : crossingNumber (⊤ : SimpleGraph (Fin 5)) = 1 :=
  crossingNumber_K5_eq_one_iff.2 K5NonPlanar.crossingCount_K5_ne_zero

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
#print axioms K5NonPlanar.crossingCount_K5_ne_zero
#print axioms K5NonPlanar.one_le_crossingNumber_K5
#print axioms OMA.AlbertsonRegression.crossingNumber_K5
