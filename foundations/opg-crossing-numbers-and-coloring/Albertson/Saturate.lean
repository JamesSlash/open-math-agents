import Albertson.FaceAccess

/-!
# Saturated drawings (simple-graph saturation)

A good `k`-planar drawing is **saturated** if any two distinct vertices that are accessible from a
common face are joined by an *uncrossed* edge. This is the simple-graph analogue of the
"maximally dense, crossing-minimal" drawings of Ackerman and Büngener–Kaufmann (and of the
"filled" drawings of Goetze–Hoffmann–Rutter–Ueckerdt, minus parallel edges).

* `delD`: the drawing with a set of edges deleted (explicit version of Pegden's
  `OrdinaryPolygonalDrawingDeleteEdges`).
* `exists_reroute`: an edge `uv` whose endpoints see a common face and which has a crossing can be
  redrawn as an uncrossed chord inside that face, strictly decreasing the crossings.
* `exists_saturated`: every good `k`-planar drawing extends (adding edges, rerouting) to a
  saturated good `k`-planar drawing of a supergraph on the same vertices.
* `kdensity_of_saturated`: a density bound for saturated drawings gives `KPlanarDensity`.
* `face_real_sat`: in a saturated drawing, two real vertices on a common face of a plane
  planarization are equal or joined by an uncrossed edge.
-/

set_option linter.unusedSectionVars false

universe u

open Classical Finset
noncomputable section

namespace OMA.AlbertsonFoundations.Saturate

open KPlanar PlanarizeGood Chord

abbrev P2 := EuclideanSpace ℝ (Fin 2)

variable {V : Type*} [Fintype V]

/-! ### Deleting edges -/

section Del

variable {G : SimpleGraph V} [Fintype G.edgeSet] (D : OrdinaryPolygonalDrawing G)
  (S : Finset (Sym2 V))

/-- An edge of `G \ S` as an edge of `G`. -/
def oldE (ed : (G.deleteEdges (S : Set (Sym2 V))).edgeFinset) : G.edgeFinset :=
  ⟨ed.1, by
    apply SimpleGraph.mem_edgeFinset.mpr
    have hed : ed.1 ∈ (G.deleteEdges (S : Set (Sym2 V))).edgeSet :=
      SimpleGraph.mem_edgeFinset.mp ed.2
    rw [SimpleGraph.edgeSet_deleteEdges] at hed
    exact hed.1⟩

lemma oldE_notMem (ed : (G.deleteEdges (S : Set (Sym2 V))).edgeFinset) : (oldE S ed).1 ∉ S := by
  have hed := SimpleGraph.mem_edgeFinset.mp ed.2
  rw [SimpleGraph.edgeSet_deleteEdges] at hed
  exact hed.2

lemma oldE_inj : Function.Injective (oldE (G := G) S) := by
  intro a b h; apply Subtype.ext; exact congrArg (fun x : G.edgeFinset => x.1) h

/-- An edge of `G` outside `S` as an edge of `G \ S`. -/
def newE (e : G.edgeFinset) (he : e.1 ∉ S) : (G.deleteEdges (S : Set (Sym2 V))).edgeFinset :=
  ⟨e.1, by
    apply SimpleGraph.mem_edgeFinset.mpr
    rw [SimpleGraph.edgeSet_deleteEdges]
    exact ⟨SimpleGraph.mem_edgeFinset.mp e.2, he⟩⟩

lemma oldE_newE (e : G.edgeFinset) (he : e.1 ∉ S) : oldE S (newE S e he) = e := rfl

/-- The drawing of `G \ S`. -/
def delD : OrdinaryPolygonalDrawing (G.deleteEdges (S : Set (Sym2 V))) where
  vertexPlacement := D.vertexPlacement
  vertexPlacement_injective := D.vertexPlacement_injective
  edgeArc := fun ed => D.edgeArc (oldE S ed)
  edgeArc_endpoints := by
    intro ed
    rcases D.edgeArc_endpoints (oldE S ed) with ⟨u, v, huv, hedge, hends⟩
    refine ⟨u, v, ?_, ?_, hends⟩
    · rw [← SimpleGraph.mem_edgeSet, SimpleGraph.edgeSet_deleteEdges]
      exact ⟨by simpa using huv, by simpa [← hedge] using oldE_notMem S ed⟩
    · exact hedge
  crossingSet := D.crossingSet.filter (fun p =>
    ∃ e₁ e₂ : G.edgeFinset, e₁ ≠ e₂ ∧ e₁.1 ∉ S ∧ e₂.1 ∉ S ∧
      p ∈ (D.edgeArc e₁).relativeInterior ∧ p ∈ (D.edgeArc e₂).relativeInterior)
  no_vertex_in_edge_interior := fun v ed => D.no_vertex_in_edge_interior v (oldE S ed)
  no_three_edge_interiors_meet := by
    intro e₁ e₂ e₃ p h₁₂ h₁₃ h₂₃ hp₁ hp₂ hp₃
    exact D.no_three_edge_interiors_meet ((oldE_inj S).ne h₁₂) ((oldE_inj S).ne h₁₃)
      ((oldE_inj S).ne h₂₃) hp₁ hp₂ hp₃
  transverse_intersections := by
    intro e₁ e₂ p h₁₂ hp₁ hp₂
    exact D.transverse_intersections ((oldE_inj S).ne h₁₂) hp₁ hp₂
  no_shared_nondegenerate_subarc := by
    intro e₁ e₂ h₁₂
    exact D.no_shared_nondegenerate_subarc ((oldE_inj S).ne h₁₂)
  crossingSet_spec := by
    intro p
    constructor
    · intro hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨e₁, e₂, h₁₂, he₁, he₂, hp₁, hp₂⟩
      refine ⟨newE S e₁ he₁, newE S e₂ he₂, ?_, hp₁, hp₂⟩
      intro h; apply h₁₂
      have := congrArg (oldE S) h
      rwa [oldE_newE, oldE_newE] at this
    · rintro ⟨ed₁, ed₂, h₁₂, hp₁, hp₂⟩
      exact Finset.mem_filter.mpr
        ⟨(D.crossingSet_spec p).2 ⟨_, _, (oldE_inj S).ne h₁₂, hp₁, hp₂⟩,
          oldE S ed₁, oldE S ed₂, (oldE_inj S).ne h₁₂, oldE_notMem S ed₁, oldE_notMem S ed₂,
          hp₁, hp₂⟩
  adjacentEdgeCrossingCount := _
  adjacentEdgeCrossingCount_eq := rfl

lemma delD_cs_sub : (delD D S).crossingSet ⊆ D.crossingSet := filter_subset _ _

lemma delD_img : OrdinaryDrawingImage _ (delD D S) ⊆ OrdinaryDrawingImage G D := by
  rintro p (⟨w, rfl⟩ | hp)
  · exact Or.inl ⟨w, rfl⟩
  · obtain ⟨ed, hed⟩ := Set.mem_iUnion.mp hp
    exact Or.inr (Set.mem_iUnion.mpr ⟨oldE S ed, hed⟩)

lemma delD_good (hD : Good D) : Good (delD D S) := by
  obtain ⟨h0, hl⟩ := hD
  refine ⟨?_, ?_⟩
  · show (delD D S).adjacentEdgeCrossingCount = 0
    rw [(delD D S).adjacentEdgeCrossingCount_eq, card_eq_zero, filter_eq_empty_iff]
    rintro p hp ⟨e₁, e₂, hne, ⟨w, hw1, hw2⟩, r1, r2⟩
    rw [D.adjacentEdgeCrossingCount_eq, card_eq_zero, filter_eq_empty_iff] at h0
    exact h0 (delD_cs_sub D S hp) ⟨oldE S e₁, oldE S e₂, (oldE_inj S).ne hne, ⟨w, hw1, hw2⟩, r1, r2⟩
  · intro e f hne x y x1 x2 y1 y2
    exact hl _ _ ((oldE_inj S).ne hne) x y x1 x2 y1 y2

lemma delD_kplanar {k : ℕ} (hk : IsKPlanar D k) : IsKPlanar (delD D S) k := by
  intro g
  refine le_trans (card_le_card ?_) (hk (oldE S g))
  intro p hp
  unfold edgeCrossings at hp ⊢
  rw [mem_filter] at hp ⊢
  exact ⟨delD_cs_sub D S hp.1, hp.2⟩

/-- Deleting an edge with a crossing strictly decreases the crossings. -/
lemma delD_lt (g : G.edgeFinset) (hS : g.1 ∈ S) (hg : (edgeCrossings D g).Nonempty) :
    (delD D S).crossingSet.card < D.crossingSet.card := by
  apply card_lt_card
  refine ⟨delD_cs_sub D S, fun hsub => ?_⟩
  obtain ⟨p, hp⟩ := hg
  unfold edgeCrossings at hp
  rw [mem_filter] at hp
  have := hsub hp.1
  change p ∈ D.crossingSet.filter _ at this
  obtain ⟨-, e₁, e₂, hne, h1, h2, r1, r2⟩ := mem_filter.mp this
  have n1 : e₁ ≠ g := fun h => h1 (h ▸ hS)
  have n2 : e₂ ≠ g := fun h => h2 (h ▸ hS)
  exact D.no_three_edge_interiors_meet hne n1 n2 r1 r2 hp.2

end Del

/-! ### Faces grow when the image shrinks -/

lemma face_grow {K K' F : Set P2} (hsub : K' ⊆ K)
    (hF : ComplementComponent K F) : ∃ F', ComplementComponent K' F' ∧ F ⊆ F' := by
  obtain ⟨y, hy⟩ := hF.1
  have hyK' : y ∈ K'ᶜ := fun h => hF.2.1 hy (hsub h)
  refine ⟨connectedComponentIn K'ᶜ y, ⟨⟨y, mem_connectedComponentIn hyK'⟩,
    connectedComponentIn_subset _ _, isConnected_connectedComponentIn_iff.mpr hyK', ?_⟩, ?_⟩
  · intro C hC hCK hCc hsubC
    exact hCc.isPreconnected.subset_connectedComponentIn
      (hsubC (mem_connectedComponentIn hyK')) hCK
  · exact hF.2.2.1.isPreconnected.subset_connectedComponentIn hy
      (fun z hz h => hF.2.1 hz (hsub h))

/-! ### Transport along graph equality -/

lemma transport {G₁ G₂ : SimpleGraph V} [i₁ : Fintype G₁.edgeSet] [i₂ : Fintype G₂.edgeSet]
    (h : G₁ = G₂) (k : ℕ) (D : OrdinaryPolygonalDrawing G₁) :
    ∃ D' : OrdinaryPolygonalDrawing G₂, (Good D → Good D') ∧ (IsKPlanar D k → IsKPlanar D' k) ∧
      D'.crossingSet = D.crossingSet := by
  subst h
  obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
  exact ⟨D, id, id, rfl⟩

/-! ### Rerouting -/

/-- An edge `g = uv` with a crossing, whose endpoints are accessible from a common face, can be
redrawn uncrossed: the result is a good `k`-planar drawing of the same graph with fewer
crossings. -/
theorem exists_reroute {G : SimpleGraph V} [Fintype G.edgeSet] (D : OrdinaryPolygonalDrawing G)
    (k : ℕ) (hg : Good D) (hk : IsKPlanar D k) {F : Set P2} (hF : DrawingFaceComponent G D F)
    {u v : V} (huv : u ≠ v) (hu : Access D F u) (hv : Access D F v)
    (g : G.edgeFinset) (hgv : g.1 = s(u, v)) (hc : (edgeCrossings D g).Nonempty) :
    ∃ D' : OrdinaryPolygonalDrawing G, Good D' ∧ IsKPlanar D' k ∧
      D'.crossingSet.card < D.crossingSet.card := by
  set S : Finset (Sym2 V) := {g.1}
  set D1 := delD D S
  obtain ⟨F', hF', hFF'⟩ := face_grow (delD_img D S) hF
  have acc : ∀ w, Access D F w → Access D1 F' w := by
    rintro w ⟨y, hy, hs⟩
    exact ⟨y, hFF' hy, hs.trans hFF'⟩
  have hnadj : ¬ (G.deleteEdges (S : Set (Sym2 V))).Adj u v := by
    rw [SimpleGraph.deleteEdges_adj]; intro h; apply h.2; rw [← hgv]; simp [S]
  obtain ⟨Γ, hs, ht, hΓr⟩ := chord_arc D1 hF' huv (acc u hu) (acc v hv)
  set D2 := insertChord D1 huv hnadj hF' hΓr hs ht
  have hG : G.deleteEdges (S : Set (Sym2 V)) ⊔ SimpleGraph.edge u v = G := by
    ext a b
    simp only [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, SimpleGraph.edge_adj, S,
      coe_singleton, Set.mem_singleton_iff, hgv]
    constructor
    · rintro (⟨h, -⟩ | ⟨h, hab⟩)
      · exact h
      · have hadj : G.Adj u v := by
          have := g.2; rw [hgv, SimpleGraph.mem_edgeFinset] at this; exact this
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hadj
        · exact hadj.symm
    · intro h
      by_cases he : s(a, b) = s(u, v)
      · right
        refine ⟨?_, h.ne⟩
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨h, he⟩
  obtain ⟨D', hg', hk', hcs⟩ := transport hG k D2
  refine ⟨D', hg' (insert_good D1 huv hnadj hF' hΓr hs ht (delD_good D S hg)),
    hk' (insert_kplanar D1 huv hnadj hF' hΓr hs ht (delD_kplanar D S hk)), ?_⟩
  rw [hcs]
  exact delD_lt D S g (mem_singleton_self _) hc

/-! ### Saturation -/

/-- **Saturated drawing**: any two distinct vertices accessible from a common face are joined
by an uncrossed edge. -/
def Saturated {G : SimpleGraph V} [Fintype G.edgeSet] (D : OrdinaryPolygonalDrawing G) : Prop :=
  ∀ F, DrawingFaceComponent G D F → ∀ u v : V, u ≠ v → Access D F u → Access D F v →
    ∃ g : G.edgeFinset, g.1 = s(u, v) ∧ edgeCrossings D g = ∅

lemma Saturated.edgeMaximal {G : SimpleGraph V} [Fintype G.edgeSet]
    {D : OrdinaryPolygonalDrawing G} (h : Saturated D) : EdgeMaximal D := by
  intro F hF u v huv hnadj hu hv
  obtain ⟨g, hg, -⟩ := h F hF u v huv hu hv
  have := g.2; rw [hg, SimpleGraph.mem_edgeFinset] at this; exact hnadj this

theorem exists_saturated (k : ℕ) : ∀ (n c : ℕ) (G : SimpleGraph V) [Fintype G.edgeSet]
    (D : OrdinaryPolygonalDrawing G), Fintype.card (Sym2 V) - G.edgeFinset.card = n →
    D.crossingSet.card = c → Good D → IsKPlanar D k →
    ∃ (G' : SimpleGraph V) (_ : Fintype G'.edgeSet) (D' : OrdinaryPolygonalDrawing G'),
      G ≤ G' ∧ Good D' ∧ IsKPlanar D' k ∧ Saturated D' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ihc =>
  intro G _ D hn hc hg hk
  by_cases hsat : Saturated D
  · exact ⟨G, inferInstance, D, le_rfl, hg, hk, hsat⟩
  · simp only [Saturated, not_forall, not_exists, not_and] at hsat
    obtain ⟨F, hF, u, v, huv, hu, hv, hno⟩ := hsat
    by_cases hadj : G.Adj u v
    · have hmem : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hadj
      have hne : (edgeCrossings D ⟨_, hmem⟩).Nonempty :=
        nonempty_iff_ne_empty.mpr (hno ⟨_, hmem⟩ rfl)
      obtain ⟨D', hg', hk', hlt⟩ := exists_reroute D k hg hk hF huv hu hv ⟨_, hmem⟩ rfl hne
      exact ihc _ (hc ▸ hlt) G D' hn rfl hg' hk'
    · obtain ⟨Γ, hs, ht, hΓr⟩ := chord_arc D hF huv hu hv
      have hlt : (G ⊔ SimpleGraph.edge u v).edgeFinset.card ≤ Fintype.card (Sym2 V) :=
        card_le_univ _
      have hcard := card_sup (G := G) huv hadj
      obtain ⟨G', i', D', hle, hg', hk', hs'⟩ :=
        ihn _ (by omega) _ (G ⊔ SimpleGraph.edge u v) (insertChord D huv hadj hF hΓr hs ht) rfl rfl
          (insert_good D huv hadj hF hΓr hs ht hg) (insert_kplanar D huv hadj hF hΓr hs ht hk)
      exact ⟨G', i', D', le_sup_left.trans hle, hg', hk', hs'⟩

/-- **Reduction to saturated drawings.** -/
theorem kdensity_of_saturated (k : ℕ) (c : ℝ)
    (h : ∀ (G : SimpleGraph V) [Fintype G.edgeSet] (D : OrdinaryPolygonalDrawing G),
      Good D → IsKPlanar D k → Saturated D → 3 ≤ Fintype.card V →
        (G.edgeFinset.card : ℝ) ≤ c * ((Fintype.card V : ℝ) - 2)) :
    KPlanarDensity V k c := by
  intro G _ D h0 hl hk hn
  obtain ⟨G', i', D', hle, hg', hk', hs'⟩ := exists_saturated k _ _ G D rfl rfl ⟨h0, hl⟩ hk
  have hsub : G.edgeFinset.card ≤ G'.edgeFinset.card := by
    apply card_le_card
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hle he
  exact le_trans (by exact_mod_cast hsub) (h G' D' hg' hk' hs' hn)

/-- **Saturation on planarization faces.** In a saturated drawing, two real vertices that are tails
of darts on a common face of a plane planarization are equal or joined by an uncrossed edge. -/
theorem face_real_sat {V : Type u} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {D : OrdinaryPolygonalDrawing G} (S : PieceTrack.PState G D)
    (hS : S.DH.crossingSet.card = 0) (A : PlaneFaceData S.H S.DH) (hsat : Saturated D)
    {d₁ d₂ : S.H.Dart} (hf : A.leftFace d₁ = A.leftFace d₂) {u v : V}
    (hu : d₁.toProd.1 = S.ι u) (hv : d₂.toProd.1 = S.ι v) :
    u = v ∨ ∃ g : G.edgeFinset, g.1 = s(u, v) ∧ edgeCrossings D g = ∅ := by
  by_cases huv : u = v
  · exact Or.inl huv
  right
  have hF : DrawingFaceComponent G D (A.faceSet (A.leftFace d₁)) := by
    have := A.face_component (A.leftFace d₁)
    unfold DrawingFaceComponent at this ⊢
    rwa [S.img] at this
  have acc : ∀ (d : S.H.Dart) (w : V), d.toProd.1 = S.ι w → A.leftFace d = A.leftFace d₁ →
      Access D (A.faceSet (A.leftFace d₁)) w := by
    intro d w hw hd
    obtain ⟨y, hy, hseg⟩ := FaceAccess.access_tail S.DH A hS d
    rw [hw, S.vp_real, hd] at hseg
    rw [hd] at hy
    exact ⟨y, hy, hseg⟩
  exact hsat _ hF u v huv (acc d₁ u hu rfl) (acc d₂ v hv hf.symm)

end OMA.AlbertsonFoundations.Saturate

#print axioms OMA.AlbertsonFoundations.Saturate.exists_saturated
#print axioms OMA.AlbertsonFoundations.Saturate.kdensity_of_saturated
#print axioms OMA.AlbertsonFoundations.Saturate.face_real_sat
