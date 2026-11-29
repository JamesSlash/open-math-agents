import Albertson.FaceWalk
import Albertson.PMapOf

/-!
# Faces of `M(G)` are simple cycles (Ackerman, Observation 2.2)

For the plane map of the planarization of a clean, good, `k`-planar drawing `D` of `G`, if no
vertex disconnects `G` and no two crossing edges disconnect `G`, then no face visits a vertex
twice.  Combinatorial core: `PMap.face_rep_cut` (genus bound) and the owner walks of
`FaceWalk`.  Credit: E. Ackerman, *On topological graphs with at most four crossings per edge*,
Comput. Geom. 85 (2019), arXiv:1509.01932, Obs. 2.2.
-/

set_option linter.unusedSectionVars false

open Finset Classical Equiv
noncomputable section

universe u

namespace OMA.AlbertsonFoundations.Maps

open Discharge2 PieceTrack KPlanar

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
  {D : OrdinaryPolygonalDrawing G} (S : PState G D) (P : PlaneFaceData S.H S.DH)

lemma toPMap_mono2 (hcl : Clean.Clean D) : (toPMap S P).Mono2 := by
  intro e
  refine ⟨S.tpos e, fun (d : S.H.Dart) (ho : own' S P d = e) => ?_,
    fun (d : S.H.Dart) (hd : d.toProd.1 ∉ Set.range S.ι) (ho : own' S P d = e) => ?_⟩
  · have := S.tsep (P.dartEdge d) d.toProd.1 d.toProd.2 (by rw [P.dartEdge_eq]; rfl)
    rw [← ho]; exact fun h => this h.symm
  · have hz : IsD S d.toProd.1 := hd
    have hf2 : (nx S P (nx S P d)).toProd.1 = d.toProd.1 := by rw [nx_fst, nx_fst]
    have hne : P.dartEdge d ≠ P.dartEdge (nx S P (nx S P d)) := by
      intro h
      have he' : d.edge = (nx S P (nx S P d)).edge := by
        rw [← P.dartEdge_eq, ← P.dartEdge_eq, h]
      rcases (SimpleGraph.dart_edge_eq_iff _ _).mp he' with h | h
      · exact (rot_facts S P d hz).2.1 h.symm
      · have h1 : d.toProd.1 = (nx S P (nx S P d)).toProd.2 :=
          (congrArg (fun x : S.H.Dart => x.toProd.1) h).trans rfl
        exact (nx S P (nx S P d)).fst_ne_snd (hf2.trans h1)
    have hm := S.tmono d.toProd.1 d.toProd.2 (nx S P (nx S P d)).toProd.2 (P.dartEdge d)
      (P.dartEdge (nx S P (nx S P d))) hd (by rw [P.dartEdge_eq]; rfl)
      (by rw [P.dartEdge_eq, ← hf2]; rfl) hne (own_nx2 S P hcl d hz).symm
    rw [← ho]
    exact hm

/-- Graph walks that avoid `w` lift to map walks that never turn at `w`. -/
lemma prop_walk {k : ℕ} (hl : (toPMap S P).Local k) (hm2 : (toPMap S P).Mono2) (w : S.W)
    {U : Type*} (Γ : SimpleGraph U) (f : U → V)
    (hadj : ∀ p q, Γ.Adj p q → G.Adj (f p) (f q))
    (hfree : ∀ p q, Γ.Adj p q → ∀ x : S.H.Dart, (own' S P x).1 = s(f p, f q) → x.toProd.1 ≠ w)
    (hw : ∀ p, S.ι (f p) ≠ w) {a b : U} (hab : Γ.Reachable a b) :
    ∀ da : S.H.Dart, da.toProd.1 = S.ι (f a) →
      ∀ db : S.H.Dart, db.toProd.1 = S.ι (f b) → Relation.EqvGen ((toPMap S P).avoid w) da db := by
  obtain ⟨p⟩ := hab
  induction p with
  | nil =>
    intro da ha db hb
    exact (toPMap S P).reach_rot hl w da db (ha.trans hb.symm) (by show da.toProd.1 ≠ w; rw [ha]; exact hw _)
  | @cons a c b h p ih =>
    intro da ha db hb
    have hG := hadj _ _ h
    let e : G.edgeFinset := ⟨s(f a, f c), SimpleGraph.mem_edgeFinset.mpr hG⟩
    obtain ⟨d0, h0, ho0⟩ := exists_real_dart S P (f a) e (Sym2.mem_mk_left _ _)
    have c1 := (toPMap S P).reach_rot hl w da d0 (ha.trans h0.symm) (by show da.toProd.1 ≠ w; rw [ha]; exact hw _)
    obtain ⟨r, c2, hr, hro, hrt⟩ := (toPMap S P).reach_other hl hm2 w d0 (fun x hx =>
      hfree _ _ h x (congrArg Subtype.val (show own' S P x = e from hx.trans ho0)))
    obtain ⟨u, hu⟩ := hr
    have hum : u ∈ (own' S P r).1 := S.real_mem u _ (by rw [hu]; exact fst_mem S P r)
    rw [show own' S P r = e from hro.trans ho0] at hum
    rcases Sym2.mem_iff.mp hum with rfl | rfl
    · exact absurd (hu.symm.trans (h0.symm)) hrt
    · exact Relation.EqvGen.trans _ _ _ c1 (Relation.EqvGen.trans _ _ _ c2 (ih r hu.symm db hb))

/-- **Ackerman's Observation 2.2**: faces of `M(G)` never repeat a vertex. -/
theorem toPMap_face_simple {k : ℕ} (hcl : Clean.Clean D) (hg : PlanarizeGood.Good D)
    (hk : IsKPlanar D k) (he : (toPMap S P).Euler) (hdeg : ∀ v, 0 < G.degree v)
    (hvc : ∀ v, (G.induce ({v}ᶜ : Set V)).Connected)
    (hxc : ∀ e₁ e₂ : G.edgeFinset, e₁ ≠ e₂ → (∃ p, p ∈ (D.edgeArc e₁).relativeInterior ∧
        p ∈ (D.edgeArc e₂).relativeInterior) →
      (G.deleteEdges ({e₁.1, e₂.1} : Set (Sym2 V))).Connected)
    {x y : S.H.Dart} (hxy : x ≠ y) (ht : x.toProd.1 = y.toProd.1) :
    ¬ (toPMap S P).succ.SameCycle x y := by
  intro hf
  have hl := toPMap_local S P hcl hg hk
  have hm2 := toPMap_mono2 S P hcl
  have hdart : ∀ w : S.W, ∃ d : S.H.Dart, d.toProd.1 = w := by
    intro w
    by_cases hw : w ∈ Set.range S.ι
    · obtain ⟨v, rfl⟩ := hw
      obtain ⟨u, hu⟩ := (G.degree_pos_iff_exists_adj v).mp (hdeg v)
      obtain ⟨d, hd, -⟩ := exists_real_dart S P v ⟨s(v, u), SimpleGraph.mem_edgeFinset.mpr hu⟩
        (Sym2.mem_mk_left _ _)
      exact ⟨d, hd⟩
    · exact hl.dummy_used w hw
  obtain ⟨d1, d2, t1, t2, hn⟩ :=
    (toPMap S P).face_rep_cut he hdart hl.rot_cyc hl.noloop hxy ht hf
  obtain ⟨r1, c1, ⟨a, ha⟩, ra, -⟩ := (toPMap S P).reach_real hl hm2 _ d1 t1
  obtain ⟨r2, c2, ⟨b, hb⟩, rb, -⟩ := (toPMap S P).reach_real hl hm2 _ d2 t2
  apply hn
  refine Relation.EqvGen.trans _ _ _ c1
    (Relation.EqvGen.trans _ _ _ ?_ (Relation.EqvGen.symm _ _ c2))
  change Relation.EqvGen ((toPMap S P).avoid x.toProd.1) r1 r2
  change r1.toProd.1 ≠ x.toProd.1 at ra
  change r2.toProd.1 ≠ x.toProd.1 at rb
  by_cases hw : x.toProd.1 ∈ Set.range S.ι
  · obtain ⟨z, hz⟩ := hw
    have hax : a ≠ z := fun h => ra (by rw [show r1.toProd.1 = S.ι a from ha.symm, h, hz])
    have hbz : b ≠ z := fun h => rb (by rw [show r2.toProd.1 = S.ι b from hb.symm, h, hz])
    refine prop_walk S P hl hm2 _ (G.induce ({z}ᶜ : Set V)) Subtype.val (fun p q h => h)
      ?_ ?_ ((hvc z).preconnected ⟨a, hax⟩ ⟨b, hbz⟩) r1 ha.symm r2 hb.symm
    · intro p q _ x' hx' hxw
      have hzm : z ∈ (own' S P x').1 :=
        S.real_mem z _ (by rw [hz, ← hxw]; exact fst_mem S P x')
      rw [hx'] at hzm
      rcases Sym2.mem_iff.mp hzm with h | h
      · exact p.2 h.symm
      · exact q.2 h.symm
    · intro p h
      rw [← hz] at h
      exact p.2 (S.ι.injective h)
  · obtain ⟨g, h, hgh, -, hinc, hcg, hch⟩ := S.dummy _ hw
    obtain ⟨eg, heg⟩ := Finset.card_pos.mp (show 0 < (univ.filter fun e : S.H.edgeFinset =>
      x.toProd.1 ∈ e.1 ∧ S.own e = g).card by omega)
    obtain ⟨eh, heh⟩ := Finset.card_pos.mp (show 0 < (univ.filter fun e : S.H.edgeFinset =>
      x.toProd.1 ∈ e.1 ∧ S.own e = h).card by omega)
    simp only [mem_filter, mem_univ, true_and] at heg heh
    have hp : ∃ p, p ∈ (D.edgeArc g).relativeInterior ∧ p ∈ (D.edgeArc h).relativeInterior :=
      ⟨S.DH.vertexPlacement x.toProd.1, by rw [← heg.2]; exact S.dummy_pos _ hw eg heg.1,
        by rw [← heh.2]; exact S.dummy_pos _ hw eh heh.1⟩
    refine prop_walk S P hl hm2 _ (G.deleteEdges ({g.1, h.1} : Set (Sym2 V))) id
      (fun p q hpq => (SimpleGraph.deleteEdges_adj.mp hpq).1)
      ?_ ?_ ((hxc g h hgh hp).preconnected a b) r1 ha.symm r2 hb.symm
    · intro p q hpq x' hx' hxw
      change (own' S P x').1 = s(p, q) at hx'
      have hnot := (SimpleGraph.deleteEdges_adj.mp hpq).2
      rcases hinc (P.dartEdge x') (by rw [← hxw]; exact fst_mem S P x') with h1 | h1
      · exact hnot (by
          rw [← hx']; left; exact congrArg Subtype.val h1)
      · exact hnot (by
          rw [← hx']; right; exact congrArg Subtype.val h1)
    · intro p h; exact hw ⟨p, h⟩

end OMA.AlbertsonFoundations.Maps

#print axioms OMA.AlbertsonFoundations.Maps.toPMap_face_simple
