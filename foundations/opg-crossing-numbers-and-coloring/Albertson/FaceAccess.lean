import Albertson.Chord
import Albertson.OrbitCharge
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Segment-to-face lemma

In a plane drawing, the head of every dart is reachable from the dart's left face by a straight
segment (`access_head`), and so is its tail (`access_tail`). The proof takes a point `y` in the
clockwise sector at the vertex, chosen off the finitely many lines through the incident germs
(lines have measure zero). The open segment from the vertex to `y` stays in the local disk and
misses every germ, so it avoids the drawing and lies in the face that contains the sector.

Combined with planarization (`PieceTrack.PState.img`, `vp_real`), an edge-maximal good drawing
has the following property: any two real vertices on a common face of its planarization are
equal or adjacent (`face_real_adj`).
-/

set_option linter.unusedSectionVars false

universe u

open Classical Finset MeasureTheory
noncomputable section

namespace OMA.AlbertsonFoundations.FaceAccess

abbrev P2 := EuclideanSpace ℝ (Fin 2)

lemma comp_sub {K F C : Set P2} (hF : ComplementComponent K F) (hC : IsConnected C)
    (hCK : C ⊆ Kᶜ) (hm : (C ∩ F).Nonempty) : C ⊆ F := by
  obtain ⟨z, hzC, hzF⟩ := hm
  have hU : IsConnected (F ∪ C) := IsConnected.union ⟨z, hzF, hzC⟩ hF.2.2.1 hC
  exact fun p hp => hF.2.2.2 (F ∪ C) (hF.1.mono Set.subset_union_left)
    (Set.union_subset hF.2.1 hCK) hU Set.subset_union_left (Or.inr hp)

lemma span_ne_top (d : P2) : (ℝ ∙ d) ≠ ⊤ := by
  intro h
  have h1 := finrank_span_finset_le_card (R := ℝ) ({d} : Finset P2)
  rw [coe_singleton, Set.finrank, h, finrank_top, finrank_euclideanSpace_fin, card_singleton] at h1
  omega

/-- A nonempty open set is not covered by finitely many lines through a point. -/
lemma exists_off_lines {ι : Type*} [Finite ι] {S : Set P2} (hS : IsOpen S) (hne : S.Nonempty)
    (p : P2) (dir : ι → P2) : ∃ y ∈ S, ∀ i, y - p ∉ (ℝ ∙ dir i) := by
  by_contra h
  simp only [not_exists, not_and, not_forall, not_not] at h
  have hsub : S ⊆ ⋃ i, (fun y => y + (-p)) ⁻¹' ((ℝ ∙ dir i) : Set P2) := by
    intro y hy
    obtain ⟨i, hi⟩ := h y hy
    exact Set.mem_iUnion.mpr ⟨i, by simpa [sub_eq_add_neg] using hi⟩
  have h0 : volume (⋃ i, (fun y => y + (-p)) ⁻¹' ((ℝ ∙ dir i) : Set P2)) = 0 := by
    apply measure_iUnion_null
    intro i
    rw [measure_preimage_add_right]
    exact Measure.addHaar_submodule volume _ (span_ne_top _)
  have hpos := hS.measure_pos volume hne
  exact hpos.ne' (measure_mono_null hsub h0)


section Plane

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
  (D : OrdinaryPolygonalDrawing G) (A : PlaneFaceData G D)

lemma openSegment_avoids (c y : P2) (hyc : y ≠ c) {r : ℝ} (hr : 0 < r)
    (hy : y ∈ Metric.ball c r) {ι : Type*} (germ : ι → Set P2) (dir : ι → P2)
    (hball : Metric.ball c r ∩ OrdinaryDrawingImage G D = {c} ∪ ⋃ i, germ i)
    (hgerm : ∀ i, ∃ s : ℝ, 0 < s ∧ germ i = openSegment ℝ c (c + s • dir i))
    (hoff : ∀ i, y - c ∉ (ℝ ∙ dir i)) :
    openSegment ℝ c y ⊆ (OrdinaryDrawingImage G D)ᶜ := by
  intro z hz hzi
  have hzb : z ∈ Metric.ball c r :=
    (convex_ball c r).openSegment_subset (Metric.mem_ball_self hr) hy hz
  have hz' : z ∈ Metric.ball c r ∩ OrdinaryDrawingImage G D := ⟨hzb, hzi⟩
  rw [hball] at hz'
  rcases hz' with hzc | hzg
  · rw [Set.mem_singleton_iff] at hzc
    subst hzc
    exact hyc (left_mem_openSegment_iff.mp hz).symm
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hzg
    obtain ⟨s, -, hs⟩ := hgerm i
    rw [hs, openSegment_eq_image'] at hi
    rw [openSegment_eq_image'] at hz
    obtain ⟨a, ⟨ha0, -⟩, rfl⟩ := hz
    obtain ⟨b, -, hb⟩ := hi
    apply hoff i
    rw [Submodule.mem_span_singleton]
    refine ⟨a⁻¹ * (b * s), ?_⟩
    have : a • (y - c) = (b * s) • dir i := by
      have := congrArg (fun q => q - c) hb
      simp only [add_sub_cancel_left] at this
      rw [← this, mul_smul]
    rw [mul_smul, ← this, smul_smul, inv_mul_cancel₀ ha0.ne', one_smul]

/-- **Segment-to-face lemma (head).** The head of a dart is reachable by a straight segment from
the dart's left face. -/
theorem access_head (d : G.Dart) :
    Chord.Access D (A.faceSet (A.leftFace d)) d.toProd.2 := by
  obtain ⟨S, hSo, hSc, hSball, hScomp, ⟨y0, ⟨hy0S, hy0strip⟩, -⟩, -, -⟩ :=
    A.successor_clockwise_sector d
  have hF := A.face_component (A.leftFace d)
  have hSF : S ⊆ A.faceSet (A.leftFace d) :=
    comp_sub hF hSc hScomp ⟨y0, hy0S, A.leftFace_contains d hy0strip⟩
  obtain ⟨y, hyS, hoff⟩ := exists_off_lines hSo ⟨y0, hy0S⟩ (D.vertexPlacement d.toProd.2)
    (A.germDirection d.toProd.2)
  have hyc : y ≠ D.vertexPlacement d.toProd.2 := fun h =>
    hScomp hyS (h ▸ Chord.vertex_mem_image D _)
  refine ⟨y, hSF hyS, ?_⟩
  have hseg := openSegment_avoids D _ y hyc (A.localDiskRadius_pos _) (hSball hyS)
    _ (A.germDirection d.toProd.2) (A.localDisk_meets_drawing_only_incident_germs _)
    (fun e => by
      obtain ⟨s, hs, -, h⟩ := A.radialGerm_eq_openSegment _ e
      exact ⟨s, hs, h⟩) hoff
  have hB : IsConnected (insert y (openSegment ℝ (D.vertexPlacement d.toProd.2) y)) := by
    refine IsConnected.subset_closure (s := openSegment ℝ (D.vertexPlacement d.toProd.2) y)
      ⟨?_, (convex_openSegment _ _).isPreconnected⟩ (Set.subset_insert _ _) ?_
    · rw [openSegment_eq_image']
      exact ⟨_, ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, rfl⟩⟩
    · rw [closure_openSegment]
      exact Set.insert_subset (right_mem_segment ℝ _ _) (openSegment_subset_segment ℝ _ _)
  have hBF := comp_sub hF hB (Set.insert_subset (hScomp hyS) hseg) ⟨y, Set.mem_insert _ _, hSF hyS⟩
  exact fun z hz => hBF (Set.mem_insert_of_mem _ hz)

/-- **Segment-to-face lemma (tail).** -/
theorem access_tail (hD : D.crossingSet.card = 0) (d : G.Dart) :
    Chord.Access D (A.faceSet (A.leftFace d)) d.toProd.1 := by
  have h := access_head D A (A.successor.symm d)
  have ht : (A.successor.symm d).toProd.2 = d.toProd.1 := by
    rw [← A.successor_tail, Equiv.apply_symm_apply]
  have hf : A.leftFace (A.successor.symm d) = A.leftFace d := by
    have := (DartSuccessorPreservesFace G D hD A).1 (A.successor.symm d)
    rw [Equiv.apply_symm_apply] at this; exact this.symm
  rwa [ht, hf] at h

end Plane


/-- **Edge-maximality on planarization faces.** If `D` is edge-maximal, then two real vertices
that are tails of darts on a common face of a plane planarization of `D` are equal or adjacent
in `G`. -/
theorem face_real_adj {V : Type u} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {D : OrdinaryPolygonalDrawing G} (S : PieceTrack.PState G D)
    (hS : S.DH.crossingSet.card = 0) (A : PlaneFaceData S.H S.DH) (hmax : Chord.EdgeMaximal D)
    {d₁ d₂ : S.H.Dart} (hf : A.leftFace d₁ = A.leftFace d₂) {u v : V}
    (hu : d₁.toProd.1 = S.ι u) (hv : d₂.toProd.1 = S.ι v) : u = v ∨ G.Adj u v := by
  by_contra h
  simp only [not_or] at h
  have hF : DrawingFaceComponent G D (A.faceSet (A.leftFace d₁)) := by
    have := A.face_component (A.leftFace d₁)
    unfold DrawingFaceComponent at this ⊢
    rwa [S.img] at this
  have acc : ∀ (d : S.H.Dart) (w : V), d.toProd.1 = S.ι w → A.leftFace d = A.leftFace d₁ →
      Chord.Access D (A.faceSet (A.leftFace d₁)) w := by
    intro d w hw hd
    obtain ⟨y, hy, hseg⟩ := access_tail S.DH A hS d
    rw [hw, S.vp_real, hd] at hseg
    rw [hd] at hy
    exact ⟨y, hy, hseg⟩
  exact hmax _ hF u v h.1 h.2 (acc d₁ u hu rfl) (acc d₂ v hv hf.symm)

end OMA.AlbertsonFoundations.FaceAccess

#print axioms OMA.AlbertsonFoundations.FaceAccess.face_real_adj
