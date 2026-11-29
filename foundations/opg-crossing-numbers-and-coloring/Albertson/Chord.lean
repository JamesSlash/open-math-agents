import Albertson.PieceTrack
import Tablet.OpenConnectedComponentPolygonallyConnected
import Tablet.OrdinaryDrawingImageCompact
import Tablet.PolygonalPathConcat
import Tablet.PolygonalPathExtendSegment
import Tablet.PolygonalPathSegment
import Tablet.PolygonalPathToPolygonalArc

/-!
# Face-chord insertion (edge-maximal drawings)

If two non-adjacent vertices `u, v` are both *accessible* from a face `F` of a drawing (there is
a straight segment from the vertex into `F`), an uncrossed edge `uv` can be drawn inside `F`.
This keeps the drawing good and k-planar and does not change the crossings. Iterating gives an
edge-maximal good k-planar drawing of a supergraph on the same vertex set.
-/

set_option linter.unusedSectionVars false

open Classical Finset
noncomputable section

namespace OMA.AlbertsonFoundations.Chord

open KPlanar PlanarizeGood

abbrev P2 := EuclideanSpace ℝ (Fin 2)

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
  (D : OrdinaryPolygonalDrawing G)

/-- `u` is accessible from the face `F` by a straight segment. -/
def Access (F : Set P2) (u : V) : Prop :=
  ∃ y ∈ F, openSegment ℝ (D.vertexPlacement u) y ⊆ F

lemma face_disjoint {F : Set P2} (hF : DrawingFaceComponent G D F) :
    Disjoint F (OrdinaryDrawingImage G D) :=
  Set.disjoint_left.mpr fun _ hp hi => hF.2.1 hp hi

lemma vertex_mem_image (w : V) : D.vertexPlacement w ∈ OrdinaryDrawingImage G D :=
  Or.inl ⟨w, rfl⟩

lemma carrier_sub_image (e : G.edgeFinset) : (D.edgeArc e).carrier ⊆ OrdinaryDrawingImage G D :=
  fun _ hp => Or.inr (Set.mem_iUnion.mpr ⟨e, hp⟩)

lemma seg_sub {F : Set P2} {p y : P2} (hy : y ∈ F) (hs : openSegment ℝ p y ⊆ F) :
    segment ℝ p y ⊆ F ∪ {p} := by
  rw [← insert_endpoints_openSegment]
  rintro z (rfl | rfl | hz)
  · exact Or.inr rfl
  · exact Or.inl hy
  · exact Or.inl (hs hz)

/-- The chord arc. -/
lemma chord_arc {F : Set P2} (hF : DrawingFaceComponent G D F) {u v : V} (huv : u ≠ v)
    (hu : Access D F u) (hv : Access D F v) :
    ∃ Γ : PolygonalArc, Γ.source = D.vertexPlacement u ∧ Γ.target = D.vertexPlacement v ∧
      Γ.relativeInterior ⊆ F := by
  obtain ⟨yu, hyu, hsu⟩ := hu
  obtain ⟨yv, hyv, hsv⟩ := hv
  set pu := D.vertexPlacement u
  set pv := D.vertexPlacement v
  let S : Set P2 := F ∪ {pu, pv}
  have hFS : F ⊆ S := Set.subset_union_left
  have hpoly := OpenConnectedComponentPolygonallyConnected (OrdinaryDrawingImage G D)ᶜ F
    (OrdinaryDrawingImageCompact G D).isClosed.isOpen_compl (by rw [compl_compl]; exact hF)
  obtain ⟨γ, hγs, hγt, hγc⟩ := hpoly hyu hyv
  obtain ⟨σ, hσs, hσt, hσc⟩ := PolygonalPathSegment pu yu
  have hσS : σ.carrier ⊆ S := by
    rw [hσc]; intro z hz
    rcases seg_sub hyu hsu hz with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  obtain ⟨ζ, hζs, hζt, hζc⟩ := PolygonalPathConcat S σ γ (by rw [hσt, hγs]) hσS (hγc.trans hFS)
  have hseg : segment ℝ ζ.target pv ⊆ S := by
    rw [hζt, hγt, segment_symm]; intro z hz
    rcases seg_sub hyv hsv hz with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  obtain ⟨η, hηs, hηt, hηc⟩ := PolygonalPathExtendSegment S ζ pv hζc hseg
  have hne : η.source ≠ η.target := by
    rw [hηs, hζs, hσs, hηt]
    exact fun h => huv (D.vertexPlacement_injective h)
  obtain ⟨Γ, hΓs, hΓt, hΓc, -⟩ := PolygonalPathToPolygonalArc η hne
  have hs : Γ.source = pu := by rw [hΓs, hηs, hζs, hσs]
  have ht : Γ.target = pv := by rw [hΓt, hηt]
  refine ⟨Γ, hs, ht, fun z hz => ?_⟩
  rw [Γ.relativeInterior_eq] at hz
  obtain ⟨hzc, hzn⟩ := hz
  rcases hηc (hΓc hzc) with h | h
  · exact h
  · rw [hs, ht] at hzn; exact (hzn h).elim


section Insert

variable {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v)

include huv in
/-- Edges of `G ⊔ edge u v`. -/
lemma edgeFinset_sup : (G ⊔ SimpleGraph.edge u v).edgeFinset = insert s(u, v) G.edgeFinset := by
  ext e
  simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_sup, SimpleGraph.edgeSet_edge_of_ne huv,
    Set.mem_union, Set.mem_singleton_iff, mem_insert]
  tauto

include huv hnadj in
lemma card_sup : (G ⊔ SimpleGraph.edge u v).edgeFinset.card = G.edgeFinset.card + 1 := by
  rw [show ∀ inst, @SimpleGraph.edgeFinset V (G ⊔ SimpleGraph.edge u v) inst =
    insert s(u, v) G.edgeFinset from fun _ => by convert edgeFinset_sup (G := G) huv]
  rw [card_insert_of_notMem]
  rw [SimpleGraph.mem_edgeFinset]; exact hnadj

include huv in
lemma old_mem (e : (G ⊔ SimpleGraph.edge u v).edgeFinset) (h : e.1 ≠ s(u, v)) :
    e.1 ∈ G.edgeFinset := by
  have h2 : e.1 ∈ insert s(u, v) G.edgeFinset := by
    have key : ∀ x, x ∈ (G ⊔ SimpleGraph.edge u v).edgeFinset → x ∈ insert s(u, v) G.edgeFinset :=
      fun x hx => by rwa [edgeFinset_sup huv] at hx
    exact key _ e.2
  exact (mem_insert.mp h2).resolve_left h

include hnadj in
lemma ne_new (e : G.edgeFinset) : e.1 ≠ s(u, v) := by
  intro h; have := e.2; rw [h, SimpleGraph.mem_edgeFinset] at this; exact hnadj this

variable (Γ : PolygonalArc) (F : Set P2)

/-- Arcs after inserting the chord. -/
def arcI (e : (G ⊔ SimpleGraph.edge u v).edgeFinset) : PolygonalArc :=
  if h : e.1 = s(u, v) then Γ else D.edgeArc ⟨e.1, old_mem huv e h⟩

include hnadj in
lemma arcI_old (e : G.edgeFinset) :
    arcI D huv Γ ⟨e.1, by rw [edgeFinset_sup huv]; exact mem_insert_of_mem e.2⟩ = D.edgeArc e := by
  unfold arcI; rw [dif_neg (ne_new hnadj e)]

variable {Γ F}
variable (hF : DrawingFaceComponent G D F) (hΓr : Γ.relativeInterior ⊆ F)

include hF hΓr in
/-- A point in two relative interiors lies on old edges only. -/
lemma both_old {e₁ e₂ : (G ⊔ SimpleGraph.edge u v).edgeFinset} (hne : e₁ ≠ e₂) {p : P2}
    (p1 : p ∈ (arcI D huv Γ e₁).relativeInterior) (p2 : p ∈ (arcI D huv Γ e₂).relativeInterior) :
    ∃ (h1 : e₁.1 ≠ s(u, v)) (h2 : e₂.1 ≠ s(u, v)),
      p ∈ (D.edgeArc ⟨e₁.1, old_mem huv e₁ h1⟩).relativeInterior ∧
      p ∈ (D.edgeArc ⟨e₂.1, old_mem huv e₂ h2⟩).relativeInterior := by
  have key : ∀ e : (G ⊔ SimpleGraph.edge u v).edgeFinset, e.1 = s(u, v) →
      p ∈ (arcI D huv Γ e).relativeInterior → p ∉ OrdinaryDrawingImage G D := by
    intro e h hp hi
    unfold arcI at hp; rw [dif_pos h] at hp
    exact Set.disjoint_left.mp (face_disjoint D hF) (hΓr hp) hi
  have old_img : ∀ e : (G ⊔ SimpleGraph.edge u v).edgeFinset, ∀ h : e.1 ≠ s(u, v),
      p ∈ (arcI D huv Γ e).relativeInterior → p ∈ OrdinaryDrawingImage G D := by
    intro e h hp
    unfold arcI at hp; rw [dif_neg h] at hp
    exact carrier_sub_image D _ ((PA.mem_carrier_iff _).mpr (Or.inl hp))
  by_cases h1 : e₁.1 = s(u, v)
  · have h2 : e₂.1 ≠ s(u, v) := fun h => hne (Subtype.ext (h1.trans h.symm))
    exact (key e₁ h1 p1 (old_img e₂ h2 p2)).elim
  · by_cases h2 : e₂.1 = s(u, v)
    · exact (key e₂ h2 p2 (old_img e₁ h1 p1)).elim
    · refine ⟨h1, h2, ?_, ?_⟩
      · unfold arcI at p1; rwa [dif_neg h1] at p1
      · unfold arcI at p2; rwa [dif_neg h2] at p2


/-- No shared nondegenerate subsegment (the drawing axiom for a pair of arcs). -/
def NoShared (A B : PolygonalArc) : Prop :=
  ¬ ∃ i j : ℕ, ∃ (hi : i + 1 < A.vertices.length) (hj : j + 1 < B.vertices.length),
    ∃ p q : P2, p ≠ q ∧ segment ℝ p q ⊆
      segment ℝ A.vertices[i] A.vertices[i + 1] ∩ segment ℝ B.vertices[j] B.vertices[j + 1]

lemma seg_two {p q a b : P2} (hpq : p ≠ q) (h : segment ℝ p q ⊆ {a, b}) : False := by
  have hm := h (midpoint_mem_segment p q)
  have hp := h (left_mem_segment ℝ p q)
  have hq := h (right_mem_segment ℝ p q)
  have m1 : midpoint ℝ p q ≠ p := fun e => hpq ((midpoint_eq_left_iff ℝ).mp e)
  have m2 : midpoint ℝ p q ≠ q := fun e => hpq ((midpoint_eq_right_iff ℝ).mp e)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm hp hq
  rcases hm with hm | hm <;> rcases hp with hp | hp <;> rcases hq with hq | hq <;>
    simp_all

/-- An arc whose carrier avoids `S` except at two points shares no segment with an arc inside `S`. -/
lemma noShared_of {A B : PolygonalArc} {S : Set P2} {a b : P2}
    (hA : A.carrier ⊆ Sᶜ ∪ {a, b}) (hB : B.carrier ⊆ S) : NoShared A B ∧ NoShared B A := by
  have key : ∀ p q : P2, p ≠ q → segment ℝ p q ⊆ A.carrier → segment ℝ p q ⊆ B.carrier → False :=
    fun p q hpq h1 h2 => seg_two hpq fun z hz => by
      rcases hA (h1 hz) with h | h
      · exact (h (hB (h2 hz))).elim
      · exact h
  constructor
  · rintro ⟨i, j, hi, hj, p, q, hpq, hs⟩
    exact key p q hpq (fun z hz => CutPiece.seg_sub_carrier A i hi (hs hz).1)
      (fun z hz => CutPiece.seg_sub_carrier B j hj (hs hz).2)
  · rintro ⟨i, j, hi, hj, p, q, hpq, hs⟩
    exact key p q hpq (fun z hz => CutPiece.seg_sub_carrier A j hj (hs hz).2)
      (fun z hz => CutPiece.seg_sub_carrier B i hi (hs hz).1)

lemma arcI_eq_old (e : (G ⊔ SimpleGraph.edge u v).edgeFinset) (h : e.1 ≠ s(u, v)) :
    arcI D huv Γ e = D.edgeArc ⟨e.1, old_mem huv e h⟩ := by
  unfold arcI; rw [dif_neg h]

lemma arcI_eq_new (e : (G ⊔ SimpleGraph.edge u v).edgeFinset) (h : e.1 = s(u, v)) :
    arcI D huv Γ e = Γ := by
  unfold arcI; rw [dif_pos h]

include hF hΓr in
lemma carrier_new : Γ.carrier ⊆ (OrdinaryDrawingImage G D)ᶜ ∪ {Γ.source, Γ.target} := by
  intro z hz
  rcases (PA.mem_carrier_iff Γ).mp hz with h | h | h
  · exact Or.inl fun hi => Set.disjoint_left.mp (face_disjoint D hF) (hΓr h) hi
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

variable (hs : Γ.source = D.vertexPlacement u) (ht : Γ.target = D.vertexPlacement v)

include hF hΓr hnadj in
lemma noShared_I {e₁ e₂ : (G ⊔ SimpleGraph.edge u v).edgeFinset} (hne : e₁ ≠ e₂) :
    NoShared (arcI D huv Γ e₁) (arcI D huv Γ e₂) := by
  by_cases h1 : e₁.1 = s(u, v)
  · have h2 : e₂.1 ≠ s(u, v) := fun h => hne (Subtype.ext (h1.trans h.symm))
    rw [arcI_eq_new D huv e₁ h1, arcI_eq_old D huv e₂ h2]
    exact (noShared_of (carrier_new D hF hΓr) (carrier_sub_image D _)).1
  · by_cases h2 : e₂.1 = s(u, v)
    · rw [arcI_eq_new D huv e₂ h2, arcI_eq_old D huv e₁ h1]
      exact (noShared_of (carrier_new D hF hΓr) (carrier_sub_image D _)).2
    · rw [arcI_eq_old D huv e₁ h1, arcI_eq_old D huv e₂ h2]
      exact D.no_shared_nondegenerate_subarc fun h => hne (Subtype.ext (Subtype.mk.inj h))

/-- The drawing of `G ⊔ uv` obtained by inserting the chord `Γ` inside the face `F`. -/
def insertChord : OrdinaryPolygonalDrawing (G ⊔ SimpleGraph.edge u v) where
  vertexPlacement := D.vertexPlacement
  vertexPlacement_injective := D.vertexPlacement_injective
  edgeArc := arcI D huv Γ
  edgeArc_endpoints := by
    intro e
    by_cases h : e.1 = s(u, v)
    · refine ⟨u, v, ?_, h, Or.inl ?_⟩
      · exact Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩)
      · rw [arcI_eq_new D huv e h]; exact ⟨hs, ht⟩
    · obtain ⟨a, b, hab, he, hends⟩ := D.edgeArc_endpoints ⟨e.1, old_mem huv e h⟩
      refine ⟨a, b, Or.inl hab, he, ?_⟩
      rw [arcI_eq_old D huv e h]; exact hends
  crossingSet := D.crossingSet
  no_vertex_in_edge_interior := by
    intro w e hw
    by_cases h : e.1 = s(u, v)
    · rw [arcI_eq_new D huv e h] at hw
      exact Set.disjoint_left.mp (face_disjoint D hF) (hΓr hw) (vertex_mem_image D w)
    · rw [arcI_eq_old D huv e h] at hw
      exact D.no_vertex_in_edge_interior _ _ hw
  no_three_edge_interiors_meet := by
    intro e₁ e₂ e₃ p n12 n13 n23 r1 r2 r3
    obtain ⟨h1, h2, q1, q2⟩ := both_old D huv hF hΓr n12 r1 r2
    obtain ⟨h1', h3, -, q3⟩ := both_old D huv hF hΓr n13 r1 r3
    exact D.no_three_edge_interiors_meet
      (fun h => n12 (Subtype.ext (Subtype.mk.inj h)))
      (fun h => n13 (Subtype.ext (Subtype.mk.inj h)))
      (fun h => n23 (Subtype.ext (Subtype.mk.inj h))) q1 q2 q3
  transverse_intersections := by
    intro e₁ e₂ p hne p1 p2
    exact PolygonalArcNoSharedSubarcTransverse _ _ (noShared_I D huv hnadj hF hΓr hne) p p1 p2
  no_shared_nondegenerate_subarc := fun _ _ hne => noShared_I D huv hnadj hF hΓr hne
  crossingSet_spec := by
    intro p
    constructor
    · intro hp
      obtain ⟨e₁, e₂, hne, r1, r2⟩ := (D.crossingSet_spec p).mp hp
      have m : ∀ e : G.edgeFinset, e.1 ∈ (G ⊔ SimpleGraph.edge u v).edgeFinset := fun e => by
        rw [edgeFinset_sup huv]; exact mem_insert_of_mem e.2
      refine ⟨⟨e₁.1, m e₁⟩, ⟨e₂.1, m e₂⟩, fun h => hne (Subtype.ext (Subtype.mk.inj h)), ?_, ?_⟩
      · rw [arcI_old D huv hnadj Γ e₁]; exact r1
      · rw [arcI_old D huv hnadj Γ e₂]; exact r2
    · rintro ⟨e₁, e₂, hne, r1, r2⟩
      obtain ⟨h1, h2, q1, q2⟩ := both_old D huv hF hΓr hne r1 r2
      exact (D.crossingSet_spec p).mpr ⟨_, _, fun h => hne (Subtype.ext (Subtype.mk.inj h)), q1, q2⟩
  adjacentEdgeCrossingCount := _
  adjacentEdgeCrossingCount_eq := rfl


include hF hΓr in
lemma insert_good (hD : Good D) : Good (insertChord D huv hnadj hF hΓr hs ht) := by
  obtain ⟨h0, hlens⟩ := hD
  refine ⟨?_, ?_⟩
  · show (insertChord D huv hnadj hF hΓr hs ht).adjacentEdgeCrossingCount = 0
    rw [(insertChord D huv hnadj hF hΓr hs ht).adjacentEdgeCrossingCount_eq, card_eq_zero,
      filter_eq_empty_iff]
    rintro p hp ⟨e₁, e₂, hne, ⟨w, hw1, hw2⟩, r1, r2⟩
    obtain ⟨h1, h2, q1, q2⟩ := both_old D huv hF hΓr hne r1 r2
    rw [D.adjacentEdgeCrossingCount_eq, card_eq_zero, filter_eq_empty_iff] at h0
    exact h0 hp ⟨_, _, fun h => hne (Subtype.ext (Subtype.mk.inj h)), ⟨w, hw1, hw2⟩, q1, q2⟩
  · intro e f hne x y x1 x2 y1 y2
    obtain ⟨h1, h2, q1, q2⟩ := both_old D huv hF hΓr hne x1 x2
    obtain ⟨h1', h2', r1, r2⟩ := both_old D huv hF hΓr hne y1 y2
    exact hlens _ _ (fun h => hne (Subtype.ext (Subtype.mk.inj h))) x y q1 q2 r1 r2

include hF hΓr in
lemma insert_kplanar {k : ℕ} (hk : IsKPlanar D k) :
    IsKPlanar (insertChord D huv hnadj hF hΓr hs ht) k := by
  intro g
  by_cases h : g.1 = s(u, v)
  · have : edgeCrossings (insertChord D huv hnadj hF hΓr hs ht) g = ∅ := by
      rw [edgeCrossings, filter_eq_empty_iff]
      intro p hp hg
      change p ∈ (arcI D huv Γ g).relativeInterior at hg
      rw [arcI_eq_new D huv g h] at hg
      obtain ⟨e₁, -, -, r1, -⟩ := (D.crossingSet_spec p).mp hp
      exact Set.disjoint_left.mp (face_disjoint D hF) (hΓr hg)
        (carrier_sub_image D e₁ ((PA.mem_carrier_iff _).mpr (Or.inl r1)))
    rw [this]; exact Nat.zero_le _
  · have : edgeCrossings (insertChord D huv hnadj hF hΓr hs ht) g =
        edgeCrossings D ⟨g.1, old_mem huv g h⟩ := by
      unfold edgeCrossings
      change filter (fun p => p ∈ (arcI D huv Γ g).relativeInterior) D.crossingSet = _
      rw [arcI_eq_old D huv g h]
    rw [this]; exact hk _

lemma insert_card :
    (insertChord D huv hnadj hF hΓr hs ht).crossingSet = D.crossingSet := rfl

end Insert

/-- Edge-maximality: no face sees two non-adjacent distinct vertices. -/
def EdgeMaximal (D : OrdinaryPolygonalDrawing G) : Prop :=
  ∀ F, DrawingFaceComponent G D F → ∀ u v : V, u ≠ v → ¬ G.Adj u v →
    Access D F u → Access D F v → False

/-- Every good `k`-planar drawing extends, by face chords, to an edge-maximal good `k`-planar
drawing of a supergraph on the same vertices, with the same crossings. -/
theorem exists_edge_maximal (k : ℕ) : ∀ (n : ℕ) (G : SimpleGraph V) [Fintype G.edgeSet]
    (D : OrdinaryPolygonalDrawing G), Fintype.card (Sym2 V) - G.edgeFinset.card = n →
    Good D → IsKPlanar D k →
    ∃ (G' : SimpleGraph V) (_ : Fintype G'.edgeSet) (D' : OrdinaryPolygonalDrawing G'),
      G ≤ G' ∧ Good D' ∧ IsKPlanar D' k ∧ D'.crossingSet = D.crossingSet ∧ EdgeMaximal D' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G _ D hn hg hk
  by_cases hmax : EdgeMaximal D
  · exact ⟨G, inferInstance, D, le_rfl, hg, hk, rfl, hmax⟩
  · simp only [EdgeMaximal, not_forall] at hmax
    obtain ⟨F, hF, u, v, huv, hnadj, hu, hv, -⟩ := hmax
    obtain ⟨Γ, hs, ht, hΓr⟩ := chord_arc D hF huv hu hv
    have hlt : (G ⊔ SimpleGraph.edge u v).edgeFinset.card ≤ Fintype.card (Sym2 V) :=
      card_le_univ _
    have hc := card_sup (G := G) huv hnadj
    obtain ⟨G', i', D', hle, hg', hk', hcs, hm'⟩ :=
      ih _ (by omega) (G ⊔ SimpleGraph.edge u v) (insertChord D huv hnadj hF hΓr hs ht) rfl
        (insert_good D huv hnadj hF hΓr hs ht hg) (insert_kplanar D huv hnadj hF hΓr hs ht hk)
    exact ⟨G', i', D', le_sup_left.trans hle, hg', hk', hcs, hm'⟩


/-- Reduction: an edge-density bound for edge-maximal good `k`-planar drawings gives it for all
good `k`-planar drawings. -/
theorem density_of_maximal (k : ℕ) (c : ℝ)
    (h : ∀ (G : SimpleGraph V) [Fintype G.edgeSet] (D : OrdinaryPolygonalDrawing G),
      Good D → IsKPlanar D k → EdgeMaximal D → 3 ≤ Fintype.card V →
        (G.edgeFinset.card : ℝ) ≤ c * ((Fintype.card V : ℝ) - 2))
    (G : SimpleGraph V) [Fintype G.edgeSet] (D : OrdinaryPolygonalDrawing G)
    (hg : Good D) (hk : IsKPlanar D k) (hn : 3 ≤ Fintype.card V) :
    (G.edgeFinset.card : ℝ) ≤ c * ((Fintype.card V : ℝ) - 2) := by
  obtain ⟨G', i', D', hle, hg', hk', -, hm'⟩ := exists_edge_maximal k _ G D rfl hg hk
  have hsub : G.edgeFinset.card ≤ G'.edgeFinset.card := by
    apply card_le_card
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hle he
  exact le_trans (by exact_mod_cast hsub) (h G' D' hg' hk' hm' hn)

/-- `KPlanarDensity` from the edge-maximal case. -/
theorem kdensity_of_maximal (k : ℕ) (c : ℝ)
    (h : ∀ (G : SimpleGraph V) [Fintype G.edgeSet] (D : OrdinaryPolygonalDrawing G),
      Good D → IsKPlanar D k → EdgeMaximal D → 3 ≤ Fintype.card V →
        (G.edgeFinset.card : ℝ) ≤ c * ((Fintype.card V : ℝ) - 2)) :
    KPlanarDensity V k c :=
  fun G _ D h0 hl hk hn => density_of_maximal k c h G D ⟨h0, hl⟩ hk hn

end OMA.AlbertsonFoundations.Chord

