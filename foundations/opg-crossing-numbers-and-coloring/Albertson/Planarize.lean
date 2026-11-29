import Albertson.PlanarBridge

/-!
# Planarization of a drawing

The crossing points of a drawing `D` (finitely many) together with the vertex points form a
finite set `special D`.  Cutting every arc at the parameters where it meets `special D` gives
a plane multigraph `planarGraph D` in the sense of `schoenflies-lean`, whose edges are the
pieces of the arcs (`isDrawing_planar`).  Begué's polygonal redrawing lemma then gives a
polygonal plane drawing of it (`exists_polygonal_planarization`).
-/

namespace OMA.AlbertsonFoundations

open Set OMA.S_opg_crossing_numbers_and_coloring Schoenflies
open scoped Graph

variable {V : Type*} {G : SimpleGraph V}

/-! ## Strictly sorted lists -/

section Sorted

variable {l : List ℝ} (hl : l.SortedLT)
include hl

lemma sortedLT_lt {i j : ℕ} (hij : i < j) (hj : j < l.length) :
    l[i] < l[j] := by
  have := hl.strictMono_get (a := ⟨i, by omega⟩) (b := ⟨j, hj⟩) hij
  simpa using this

lemma sortedLT_le {i j : ℕ} (hij : i ≤ j) (hj : j < l.length) :
    l[i] ≤ l[j] := by
  rcases eq_or_lt_of_le hij with rfl | h
  · exact le_rfl
  · exact (sortedLT_lt hl h hj).le

/-- An element of a strictly sorted list lying between two consecutive entries is one of them. -/
lemma sortedLT_mem_consec {i : ℕ} (hi : i + 1 < l.length) {x : ℝ} (hx : x ∈ l)
    (h1 : l[i] ≤ x) (h2 : x ≤ l[i + 1]) : x = l[i] ∨ x = l[i + 1] := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  rcases lt_trichotomy k i with h | rfl | h
  · exact absurd h1 (not_le.mpr (sortedLT_lt hl h (by omega)))
  · left; rfl
  · rcases lt_trichotomy k (i + 1) with h' | rfl | h'
    · omega
    · right; rfl
    · exact absurd h2 (not_le.mpr (sortedLT_lt hl h' hk))

/-- Two distinct consecutive intervals of a strictly sorted list meet only at entries. -/
lemma sortedLT_inter_consec {i j : ℕ} (hi : i + 1 < l.length) (hj : j + 1 < l.length)
    (hij : i ≠ j) {x : ℝ} (hxi : x ∈ Icc l[i] l[i + 1]) (hxj : x ∈ Icc l[j] l[j + 1]) :
    x ∈ l := by
  rcases lt_or_gt_of_ne hij with h | h
  · have : l[i + 1] ≤ l[j] := sortedLT_le hl (by omega) (by omega)
    have hx : x = l[i + 1] := le_antisymm hxi.2 (this.trans hxj.1)
    rw [hx]; exact List.getElem_mem _
  · have : l[j + 1] ≤ l[i] := sortedLT_le hl (by omega) (by omega)
    have hx : x = l[j + 1] := le_antisymm hxj.2 (this.trans hxi.1)
    rw [hx]; exact List.getElem_mem _

end Sorted

/-! ## Special points and cut parameters -/

/-- The arc of an edge, in `Plane`. -/
noncomputable def γ (D : Drawing G) (e : G.edgeSet) (t : ℝ) : Plane := toPlane (D.arc e t)

lemma γ_injOn (D : Drawing G) (e : G.edgeSet) : InjOn (γ D e) (Icc 0 1) :=
  toPlane_injective.comp_injOn (D.arc_inj e)

lemma γ_continuousOn (D : Drawing G) (e : G.edgeSet) : ContinuousOn (γ D e) (Icc 0 1) :=
  continuous_toPlane.comp_continuousOn (D.arc_cont e)

/-- Crossing points: points on the interiors of two distinct arcs. -/
def crossPts (D : Drawing G) : Set Plane :=
  {p | ∃ e f : G.edgeSet, e ≠ f ∧ (∃ s ∈ Ioo (0 : ℝ) 1, γ D e s = p) ∧
    ∃ t ∈ Ioo (0 : ℝ) 1, γ D f t = p}

/-- Vertex points and crossing points. -/
def special (D : Drawing G) : Set Plane := range (vpt D) ∪ crossPts D

lemma crossPts_finite [Finite G.edgeSet] (D : Drawing G) : (crossPts D).Finite := by
  have : crossPts D ⊆ ⋃ e : G.edgeSet, ⋃ f : G.edgeSet, ⋃ (_ : e ≠ f),
      toPlane '' (arcInterior (D.arc e) ∩ arcInterior (D.arc f)) := by
    rintro p ⟨e, f, hef, ⟨s, hs, rfl⟩, t, ht, hft⟩
    simp only [mem_iUnion]
    exact ⟨e, f, hef, D.arc e s, ⟨⟨s, hs, rfl⟩, t, ht, toPlane_injective hft⟩, rfl⟩
  refine Set.Finite.subset ?_ this
  exact Set.finite_iUnion fun e => Set.finite_iUnion fun f => Set.finite_iUnion fun h =>
    (D.meet_finite e f h).image _

lemma special_finite [Finite V] [Finite G.edgeSet] (D : Drawing G) : (special D).Finite :=
  (Set.finite_range _).union (crossPts_finite D)

lemma γ_end_mem_range (D : Drawing G) (e : G.edgeSet) {t : ℝ} (ht : t = 0 ∨ t = 1) :
    γ D e t ∈ range (vpt D) := by
  have hends := D.arc_ends e
  have hm : D.arc e t ∈ Sym2.map D.pos e.1 := by
    rcases ht with rfl | rfl
    · exact hends ▸ Sym2.mem_mk_left _ _
    · exact hends ▸ Sym2.mem_mk_right _ _
  obtain ⟨u, -, hpu⟩ := Sym2.mem_map.mp hm
  exact ⟨u, by simp [vpt, γ, hpu]⟩

/-- The cut parameters of an edge. -/
def params (D : Drawing G) (e : G.edgeSet) : Set ℝ := Icc 0 1 ∩ γ D e ⁻¹' special D

lemma params_finite [Finite V] [Finite G.edgeSet] (D : Drawing G) (e : G.edgeSet) :
    (params D e).Finite := by
  refine Set.Finite.of_finite_image ((special_finite D).subset ?_)
    ((γ_injOn D e).mono inter_subset_left)
  rintro _ ⟨t, ht, rfl⟩
  exact ht.2

variable [Finite V] [Finite G.edgeSet]

/-- The cut parameters of an edge, in increasing order. -/
noncomputable def ts (D : Drawing G) (e : G.edgeSet) : List ℝ :=
  (params_finite D e).toFinset.sort

lemma ts_sorted (D : Drawing G) (e : G.edgeSet) : (ts D e).SortedLT := Finset.sortedLT_sort _

lemma mem_ts (D : Drawing G) (e : G.edgeSet) {t : ℝ} : t ∈ ts D e ↔ t ∈ params D e := by
  simp [ts]

lemma zero_mem_ts (D : Drawing G) (e : G.edgeSet) : (0 : ℝ) ∈ ts D e :=
  (mem_ts D e).mpr ⟨⟨le_rfl, zero_le_one⟩, Or.inl (γ_end_mem_range D e (Or.inl rfl))⟩

lemma one_mem_ts (D : Drawing G) (e : G.edgeSet) : (1 : ℝ) ∈ ts D e :=
  (mem_ts D e).mpr ⟨⟨zero_le_one, le_rfl⟩, Or.inl (γ_end_mem_range D e (Or.inr rfl))⟩

lemma ts_mem_Icc (D : Drawing G) (e : G.edgeSet) {i : ℕ} (hi : i < (ts D e).length) :
    (ts D e)[i] ∈ Icc (0 : ℝ) 1 :=
  ((mem_ts D e).mp (List.getElem_mem hi)).1

lemma ts_special (D : Drawing G) (e : G.edgeSet) {i : ℕ} (hi : i < (ts D e).length) :
    γ D e (ts D e)[i] ∈ special D :=
  ((mem_ts D e).mp (List.getElem_mem hi)).2

/-- The piece of the arc of `e` between the `i`-th and `(i+1)`-st cut parameters. -/
noncomputable def piece (D : Drawing G) (p : G.edgeSet × ℕ) (s : ℝ) : Plane :=
  if h : p.2 + 1 < (ts D p.1).length then
    γ D p.1 ((ts D p.1)[p.2] + s * ((ts D p.1)[p.2 + 1] - (ts D p.1)[p.2]))
  else 0

/-- Parameters of the piece, rescaled. -/
lemma piece_image (D : Drawing G) {e : G.edgeSet} {i : ℕ} (hi : i + 1 < (ts D e).length) :
    piece D (e, i) '' unitInterval = γ D e '' Icc (ts D e)[i] (ts D e)[i + 1] := by
  have hlt : (ts D e)[i] < (ts D e)[i + 1] := sortedLT_lt (ts_sorted D e) (by omega) hi
  ext p
  simp only [mem_image, piece, dif_pos hi]
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · nlinarith [hs.1, hs.2]
    · nlinarith [hs.1, hs.2]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(t - (ts D e)[i]) / ((ts D e)[i + 1] - (ts D e)[i]), ⟨?_, ?_⟩, ?_⟩
    · exact div_nonneg (by linarith [ht.1]) (by linarith)
    · rw [div_le_one (by linarith)]; linarith [ht.2]
    · have hΔ : (ts D e)[i + 1] - (ts D e)[i] ≠ 0 := by linarith
      congr 1
      rw [div_mul_cancel₀ _ hΔ]
      ring

/-- The planarization: vertices are the special points, edges the pieces. -/
noncomputable def planarGraph (D : Drawing G) : Graph Plane (G.edgeSet × ℕ) where
  vertexSet := special D
  IsLink p x y := ∃ h : p.2 + 1 < (ts D p.1).length,
    s(x, y) = s(γ D p.1 (ts D p.1)[p.2], γ D p.1 (ts D p.1)[p.2 + 1])
  edgeSet := {p | p.2 + 1 < (ts D p.1).length}
  isLink_symm := by
    intro p _
    exact ⟨fun x y ⟨h, hxy⟩ => ⟨h, Sym2.eq_swap.trans hxy⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro p x y v w ⟨h, hxy⟩ ⟨h', hvw⟩
    have := hxy.trans hvw.symm
    rcases Sym2.eq_iff.mp this with ⟨h1, -⟩ | ⟨h1, -⟩
    · left; exact h1
    · right; exact h1
  edge_mem_iff_exists_isLink := by
    intro p
    exact ⟨fun h => ⟨_, _, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
  left_mem_of_isLink := by
    rintro p x y ⟨h, hxy⟩
    have hx : x ∈ s(γ D p.1 (ts D p.1)[p.2], γ D p.1 (ts D p.1)[p.2 + 1]) :=
      hxy ▸ Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact ts_special D _ _
    · exact ts_special D _ _

instance planarGraph_finite (D : Drawing G) : (planarGraph D).Finite where
  finite_vertexSet := special_finite D
  finite_edgeSet := by
    have : E(planarGraph D) ⊆ ⋃ e : G.edgeSet, (fun i => (e, i)) '' Iio (ts D e).length := by
      rintro ⟨e, i⟩ h
      change i + 1 < (ts D e).length at h
      simp only [mem_iUnion, mem_image, mem_Iio, Prod.mk.injEq]
      exact ⟨e, i, by omega, rfl, rfl⟩
    exact (Set.finite_iUnion fun e => (Set.finite_Iio _).image _).subset this

/-- A point of a piece that is special is one of the two ends of the piece. -/
lemma special_on_piece (D : Drawing G) {e : G.edgeSet} {i : ℕ} (hi : i + 1 < (ts D e).length)
    {t : ℝ} (ht : t ∈ Icc (ts D e)[i] (ts D e)[i + 1]) (hs : γ D e t ∈ special D) :
    t = (ts D e)[i] ∨ t = (ts D e)[i + 1] := by
  have h0 := ts_mem_Icc D e (i := i) (by omega)
  have h1 := ts_mem_Icc D e hi
  have hmem : t ∈ ts D e :=
    (mem_ts D e).mpr ⟨⟨h0.1.trans ht.1, ht.2.trans h1.2⟩, hs⟩
  exact sortedLT_mem_consec (ts_sorted D e) hi hmem ht.1 ht.2

lemma inc_of_special (D : Drawing G) {e : G.edgeSet} {i : ℕ} (hi : i + 1 < (ts D e).length)
    {t : ℝ} (ht : t ∈ Icc (ts D e)[i] (ts D e)[i + 1]) (hs : γ D e t ∈ special D) :
    (planarGraph D).Inc (e, i) (γ D e t) := by
  rcases special_on_piece D hi ht hs with rfl | rfl
  · exact ⟨_, hi, rfl⟩
  · exact ⟨_, hi, Sym2.eq_swap⟩

lemma Icc_ts_subset (D : Drawing G) {e : G.edgeSet} {i : ℕ} (hi : i + 1 < (ts D e).length) :
    Icc (ts D e)[i] (ts D e)[i + 1] ⊆ Icc 0 1 := by
  have h0 := ts_mem_Icc D e (i := i) (by omega)
  have h1 := ts_mem_Icc D e hi
  exact Icc_subset_Icc h0.1 h1.2

/-- **The planarization is a plane graph.** -/
theorem isDrawing_planar (D : Drawing G) : Graph.IsDrawing (planarGraph D) (piece D) where
  edge_param := by
    rintro ⟨e, i⟩ hi
    change i + 1 < (ts D e).length at hi
    have hlt : (ts D e)[i] < (ts D e)[i + 1] := sortedLT_lt (ts_sorted D e) (by omega) hi
    have hmaps : MapsTo (fun s : ℝ => (ts D e)[i] + s * ((ts D e)[i + 1] - (ts D e)[i]))
        unitInterval (Icc 0 1) := by
      intro s hs
      apply Icc_ts_subset D hi
      exact ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
    have heq : EqOn (piece D (e, i))
        (γ D e ∘ fun s : ℝ => (ts D e)[i] + s * ((ts D e)[i + 1] - (ts D e)[i]))
        unitInterval := by
      intro s _
      simp [piece, dif_pos hi]
    refine ⟨?_, ?_, hi, ?_⟩
    · refine ContinuousOn.congr ?_ heq
      exact (γ_continuousOn D e).comp (by fun_prop) hmaps
    · refine InjOn.congr ?_ heq.symm
      refine (γ_injOn D e).comp ?_ hmaps
      intro s _ s' _ h
      have hne : (ts D e)[i + 1] - (ts D e)[i] ≠ 0 := by linarith
      simp only at h
      exact mul_right_cancel₀ hne (by linarith)
    · simp [piece, dif_pos hi]
  vertex_mem_edgeArc := by
    rintro ⟨e, i⟩ x y v ⟨hi, hxy⟩ hv hve
    dsimp only at hi hxy
    simp only [Graph.edgeArc] at hve
    rw [piece_image D hi] at hve
    obtain ⟨t, ht, rfl⟩ := hve
    have hx := hxy
    rcases special_on_piece D hi ht hv with rfl | rfl
    · have : γ D e (ts D e)[i] ∈ s(x, y) := hxy ▸ Sym2.mem_mk_left _ _
      rcases Sym2.mem_iff.mp this with h | h
      · left; exact h
      · right; exact h
    · have : γ D e (ts D e)[i + 1] ∈ s(x, y) := hxy ▸ Sym2.mem_mk_right _ _
      rcases Sym2.mem_iff.mp this with h | h
      · left; exact h
      · right; exact h
  edge_inter := by
    rintro ⟨e, i⟩ ⟨f, j⟩ hi hj hne p hpe hpf
    change i + 1 < (ts D e).length at hi
    change j + 1 < (ts D f).length at hj
    simp only [Graph.edgeArc] at hpe hpf
    rw [piece_image D hi] at hpe
    rw [piece_image D hj] at hpf
    obtain ⟨t, ht, rfl⟩ := hpe
    obtain ⟨s, hs, hst⟩ := hpf
    have htI := Icc_ts_subset D hi ht
    have hsI := Icc_ts_subset D hj hs
    -- the point is special
    have hspec : γ D e t ∈ special D := by
      by_cases hef : e = f
      · subst hef
        have hts : s = t := γ_injOn D e hsI htI hst
        subst hts
        have hij : i ≠ j := fun h => hne (by rw [h])
        have hmem := sortedLT_inter_consec (ts_sorted D e) hi hj hij ht hs
        exact ((mem_ts D e).mp hmem).2
      · rcases arc_end_cases D e htI with htO | ⟨u, -, hu⟩
        · rcases arc_end_cases D f hsI with hsO | ⟨u, -, hu⟩
          · exact Or.inr ⟨e, f, hef, ⟨t, htO, rfl⟩, s, hsO, hst⟩
          · exact Or.inl ⟨u, by rw [← hst]; simp [vpt, γ, hu]⟩
        · exact Or.inl ⟨u, by simp [vpt, γ, hu]⟩
    refine ⟨hspec, inc_of_special D hi ht hspec, ?_⟩
    rw [← hst] at hspec ⊢
    exact inc_of_special D hj hs hspec

/-- **Polygonal planarization.** -/
theorem exists_polygonal_planarization (D : Drawing G) :
    ∃ redrawing : G.edgeSet × ℕ → ℝ → Plane,
      Graph.IsDrawing (planarGraph D) redrawing ∧
        ∀ p ∈ E(planarGraph D), IsPolygonal (Graph.edgeArc redrawing p) :=
  Graph.polygonal_redrawing _ _ (isDrawing_planar D)

end OMA.AlbertsonFoundations
