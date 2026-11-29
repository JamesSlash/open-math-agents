import Albertson.FaceAccess
import Tablet.OrdinaryLabeledCrossingDiskFamilyExists
import Tablet.OrdinaryLabeledCrossingDiskFillingFamilyExists
import Tablet.OrdinaryLabeledCrossingDiskCleanification

/-!
# Clean drawings and the extremal choice (layer 1)

`Clean D`: every crossing is a proper "X": it lies in the open interior of a segment of each of
the two edges, and those segments are not parallel. This excludes touchings at bends.

* `clean_of`: Pegden's crossing-disk cleanification (`OrdinaryLabeledCrossingDiskCleanification`)
  turns a good `k`-planar drawing into a clean, good, `k`-planar one with no more crossings. Its
  injective provenance map sends each new crossing to an old crossing of the same two edges.
* `exists_extremal`: every good `k`-planar drawing of `G` gives a supergraph `G'` on the same
  vertices with a drawing `D'` that is good, `k`-planar, clean and edge-maximal, and that has the
  fewest crossings among good `k`-planar drawings of `G'`. Here `G'` has the most edges among
  supergraphs with a good `k`-planar drawing.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open Classical Finset
noncomputable section

namespace OMA.AlbertsonFoundations.Clean

open KPlanar PlanarizeGood

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]

/-- Every crossing is a proper transversal crossing in open segments. -/
def Clean (D : OrdinaryPolygonalDrawing G) : Prop :=
  ∀ (e f : G.edgeFinset) (p : EuclideanSpace ℝ (Fin 2)), e ≠ f →
    p ∈ (D.edgeArc e).relativeInterior → p ∈ (D.edgeArc f).relativeInterior →
    ∃ i j : ℕ, ∃ (hi : i + 1 < (D.edgeArc e).vertices.length)
      (hj : j + 1 < (D.edgeArc f).vertices.length),
      p ∈ openSegment ℝ (D.edgeArc e).vertices[i] (D.edgeArc e).vertices[i + 1] ∧
      p ∈ openSegment ℝ (D.edgeArc f).vertices[j] (D.edgeArc f).vertices[j + 1] ∧
      ¬ ∃ c : ℝ, (D.edgeArc f).vertices[j + 1] - (D.edgeArc f).vertices[j] =
        c • ((D.edgeArc e).vertices[i + 1] - (D.edgeArc e).vertices[i])

lemma owner_pair (D : OrdinaryPolygonalDrawing G) {e f a b : G.edgeFinset} {p : EuclideanSpace ℝ (Fin 2)}
    (hef : e ≠ f) (hab : a ≠ b) (he : p ∈ (D.edgeArc e).relativeInterior)
    (hf : p ∈ (D.edgeArc f).relativeInterior) (ha : p ∈ (D.edgeArc a).relativeInterior)
    (hb : p ∈ (D.edgeArc b).relativeInterior) : (e = a ∧ f = b) ∨ (e = b ∧ f = a) := by
  have hea : e = a ∨ e = b := by
    by_contra h; simp only [not_or] at h
    exact D.no_three_edge_interiors_meet h.1 h.2 hab he ha hb
  have hfa : f = a ∨ f = b := by
    by_contra h; simp only [not_or] at h
    exact D.no_three_edge_interiors_meet h.1 h.2 hab hf ha hb
  rcases hea with rfl | rfl <;> rcases hfa with rfl | rfl
  · exact (hef rfl).elim
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact (hef rfl).elim

lemma nonparallel_symm {v w : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    (h : ¬ ∃ c : ℝ, w = c • v) : ¬ ∃ c : ℝ, v = c • w := by
  rintro ⟨c, hc⟩
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hv hc
  exact h ⟨c⁻¹, by rw [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]⟩

/-- **Cleanification** keeps a drawing good and `k`-planar. -/
theorem clean_of (D : OrdinaryPolygonalDrawing G) (hg : Good D) {k : ℕ} (hk : IsKPlanar D k) :
    ∃ D' : OrdinaryPolygonalDrawing G, Clean D' ∧ Good D' ∧ IsKPlanar D' k ∧
      D'.crossingSet.card ≤ D.crossingSet.card := by
  obtain ⟨F⟩ := OrdinaryLabeledCrossingDiskFamilyExists G D
  obtain ⟨L⟩ := OrdinaryLabeledCrossingDiskFillingFamilyExists G D F
  obtain ⟨Dc, -, hcard, prov, hinj, hlocal, -⟩ := OrdinaryLabeledCrossingDiskCleanification G D F L
  -- the old crossing behind a new crossing of `e, f` is a crossing of `e, f`
  have back : ∀ (e f : G.edgeFinset) (p : {q // q ∈ Dc.crossingSet}), e ≠ f →
      p.1 ∈ (Dc.edgeArc e).relativeInterior → p.1 ∈ (Dc.edgeArc f).relativeInterior →
      (prov p).1 ∈ (D.edgeArc e).relativeInterior ∧ (prov p).1 ∈ (D.edgeArc f).relativeInterior := by
    intro e f p hef he hf
    obtain ⟨-, -, -, h1, h2, -⟩ := (hlocal p).1
    have c1 := (F.disk (prov p)).center_first
    have c2 := (F.disk (prov p)).center_second
    rcases owner_pair Dc hef (F.disk (prov p)).edges_ne he hf h1 h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨c1, c2⟩
    · exact ⟨c2, c1⟩
  refine ⟨Dc, ?_, ⟨?_, ?_⟩, ?_, hcard⟩
  · intro e f p hef hpe hpf
    have hpC : p ∈ Dc.crossingSet := (Dc.crossingSet_spec p).2 ⟨e, f, hef, hpe, hpf⟩
    obtain ⟨-, -, -, hpFirst, hpSecond, i, j, hi, hj, hpOF, hpOS, hnp⟩ := (hlocal ⟨p, hpC⟩).1
    rcases owner_pair Dc hef (F.disk (prov ⟨p, hpC⟩)).edges_ne hpe hpf hpFirst hpSecond with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact ⟨i, j, hi, hj, hpOF, hpOS, hnp⟩
    · rw [h1, h2]
      refine ⟨j, i, hj, hi, hpOS, hpOF, ?_⟩
      have hdir : (Dc.edgeArc (F.disk (prov ⟨p, hpC⟩)).firstEdge).vertices[i + 1] -
          (Dc.edgeArc (F.disk (prov ⟨p, hpC⟩)).firstEdge).vertices[i] ≠ 0 := by
        intro hzero
        have hii : i < (Dc.edgeArc (F.disk (prov ⟨p, hpC⟩)).firstEdge).vertices.length := by omega
        have heq : (Dc.edgeArc (F.disk (prov ⟨p, hpC⟩)).firstEdge).vertices[i]'hii =
            (Dc.edgeArc (F.disk (prov ⟨p, hpC⟩)).firstEdge).vertices[i + 1]'hi := by
          simpa using (sub_eq_zero.mp hzero).symm
        have := ((Dc.edgeArc (F.disk (prov ⟨p, hpC⟩)).firstEdge).simple_vertices.getElem_inj_iff
          (i := i) (j := i + 1) (hi := hii) (hj := hi)).1 heq
        omega
      exact nonparallel_symm hdir hnp
  · rw [Dc.adjacentEdgeCrossingCount_eq, card_eq_zero, filter_eq_empty_iff]
    rintro p hp ⟨e, f, hef, ⟨w, hw1, hw2⟩, he, hf⟩
    obtain ⟨b1, b2⟩ := back e f ⟨p, hp⟩ hef he hf
    have h0 := hg.1
    rw [D.adjacentEdgeCrossingCount_eq, card_eq_zero, filter_eq_empty_iff] at h0
    exact h0 (prov ⟨p, hp⟩).2 ⟨e, f, hef, ⟨w, hw1, hw2⟩, b1, b2⟩
  · intro e f hef x y x1 x2 y1 y2
    by_contra hxy
    have hx : x ∈ Dc.crossingSet := (Dc.crossingSet_spec x).2 ⟨e, f, hef, x1, x2⟩
    have hy : y ∈ Dc.crossingSet := (Dc.crossingSet_spec y).2 ⟨e, f, hef, y1, y2⟩
    obtain ⟨a1, a2⟩ := back e f ⟨x, hx⟩ hef x1 x2
    obtain ⟨b1, b2⟩ := back e f ⟨y, hy⟩ hef y1 y2
    have := hg.2 e f hef _ _ a1 a2 b1 b2
    exact hxy (congrArg Subtype.val (hinj (Subtype.ext this)))
  · intro g
    have hle : (edgeCrossings Dc g).card ≤ (edgeCrossings D g).card := by
      refine card_le_card_of_injOn (fun p => if hp : p ∈ Dc.crossingSet then (prov ⟨p, hp⟩).1 else p)
        ?_ ?_
      · intro p hp
        simp only [edgeCrossings, coe_filter, Set.mem_setOf_eq] at hp ⊢
        rw [dif_pos hp.1]
        obtain ⟨f, f', hff, h1, h2⟩ := (Dc.crossingSet_spec p).1 hp.1
        refine ⟨(prov ⟨p, hp.1⟩).2, ?_⟩
        by_cases hgf : g = f
        · subst hgf; exact (back g f' ⟨p, hp.1⟩ hff h1 h2).1
        · by_cases hgf' : g = f'
          · subst hgf'; exact (back f g ⟨p, hp.1⟩ hff h1 h2).2
          · exact (Dc.no_three_edge_interiors_meet hff (Ne.symm hgf) (Ne.symm hgf') h1 h2 hp.2).elim
      · intro p hp q hq hpq
        simp only [edgeCrossings, coe_filter, Set.mem_setOf_eq] at hp hq
        simp only [dif_pos hp.1, dif_pos hq.1] at hpq
        exact congrArg Subtype.val (hinj (Subtype.ext hpq))
    exact hle.trans (hk g)


/-- Graphs `≥ G` with a good `k`-planar drawing (using the classical edge-set instance). -/
def Adm (G : SimpleGraph V) (k : ℕ) (G' : SimpleGraph V) : Prop :=
  G ≤ G' ∧ ∃ D : OrdinaryPolygonalDrawing G', Good D ∧ IsKPlanar D k

lemma transport (k : ℕ) (H : SimpleGraph V) (i1 i2 : Fintype H.edgeSet)
    (h : ∃ D : @OrdinaryPolygonalDrawing V _ H i1, @Good _ _ _ i1 D ∧ @IsKPlanar _ _ _ i1 D k) :
    ∃ D : @OrdinaryPolygonalDrawing V _ H i2, @Good _ _ _ i2 D ∧ @IsKPlanar _ _ _ i2 D k := by
  obtain rfl : i1 = i2 := Subsingleton.elim _ _
  exact h

/-- **Extremal choice.** -/
theorem exists_extremal (k : ℕ) (D : OrdinaryPolygonalDrawing G) (hg : Good D)
    (hk : IsKPlanar D k) :
    ∃ (G' : SimpleGraph V) (_ : Fintype G'.edgeSet) (D' : OrdinaryPolygonalDrawing G'),
      G ≤ G' ∧ Good D' ∧ IsKPlanar D' k ∧ Clean D' ∧ Chord.EdgeMaximal D' ∧
      (∀ D'' : OrdinaryPolygonalDrawing G', Good D'' → IsKPlanar D'' k →
        D'.crossingSet.card ≤ D''.crossingSet.card) ∧
      (∀ (G'' : SimpleGraph V) [Fintype G''.edgeSet] (D'' : OrdinaryPolygonalDrawing G''),
        G' ≤ G'' → Good D'' → IsKPlanar D'' k → G''.edgeFinset.card ≤ G'.edgeFinset.card) := by
  have hne : ((univ : Finset (SimpleGraph V)).filter (Adm G k)).Nonempty :=
    ⟨G, mem_filter.mpr ⟨mem_univ _, le_rfl, transport k G _ _ ⟨D, hg, hk⟩⟩⟩
  obtain ⟨G', hG', hmax⟩ := exists_max_image _ (fun H : SimpleGraph V => H.edgeFinset.card) hne
  obtain ⟨hle, D0, hg0, hk0⟩ := (mem_filter.mp hG').2
  have hex : ∃ n, ∃ D : OrdinaryPolygonalDrawing G', Good D ∧ IsKPlanar D k ∧
      D.crossingSet.card = n := ⟨_, D0, hg0, hk0, rfl⟩
  obtain ⟨Dm, hgm, hkm, hcm⟩ := Nat.find_spec hex
  have hmin : ∀ D'' : OrdinaryPolygonalDrawing G', Good D'' → IsKPlanar D'' k →
      Dm.crossingSet.card ≤ D''.crossingSet.card := fun D'' h1 h2 =>
    hcm ▸ Nat.find_min' hex ⟨D'', h1, h2, rfl⟩
  obtain ⟨Dc, hc, hgc, hkc, hcard⟩ := clean_of Dm hgm hkm
  have hmax' : ∀ (G'' : SimpleGraph V) [Fintype G''.edgeSet] (D'' : OrdinaryPolygonalDrawing G''),
      G' ≤ G'' → Good D'' → IsKPlanar D'' k → G''.edgeFinset.card ≤ G'.edgeFinset.card := by
    intro G'' inst D'' h1 h2 h3
    have := hmax G'' (mem_filter.mpr ⟨mem_univ _, hle.trans h1, transport k G'' _ _ ⟨D'', h2, h3⟩⟩)
    convert this using 2 <;> first | rfl | (ext; simp) | exact Subsingleton.elim _ _
  refine ⟨G', inferInstance, Dc, hle, hgc, hkc, hc, ?_, fun D'' h1 h2 => (hcard.trans (hmin D'' h1 h2)), hmax'⟩
  intro F hF u v huv hnadj hu hv
  obtain ⟨Γ, hs, ht, hΓr⟩ := Chord.chord_arc Dc hF huv hu hv
  have h1 := hmax' _ (Chord.insertChord Dc huv hnadj hF hΓr hs ht) le_sup_left
    (Chord.insert_good Dc huv hnadj hF hΓr hs ht hgc) (Chord.insert_kplanar Dc huv hnadj hF hΓr hs ht hkc)
  have h2 := Chord.card_sup (G := G') huv hnadj
  omega

end OMA.AlbertsonFoundations.Clean

#print axioms OMA.AlbertsonFoundations.Clean.clean_of
#print axioms OMA.AlbertsonFoundations.Clean.exists_extremal
