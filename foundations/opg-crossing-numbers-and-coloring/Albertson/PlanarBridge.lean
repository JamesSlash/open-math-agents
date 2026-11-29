import Albertson.Regression
import Schoenflies.Graph.Redrawing
import Schoenflies.PolyArcRealize
import Tablet.ConnectedPlanarEdgeBound

/-!
# From crossing-free drawings to polygonal plane graphs

This file connects the corrected `Drawing` of the Albertson statement (arbitrary continuous
injective arcs in `ℝ × ℝ`) to two existing Lean developments:

* Álvaro Begué's `schoenflies-lean` (https://github.com/alonamaloh/schoenflies-lean, commit
  `05a43d29`, Apache-2.0): plane graphs `Graph.IsDrawing`, the **polygonal redrawing lemma**
  `Graph.polygonal_redrawing` (every plane drawing of a finite graph by continuous arcs can be
  redrawn with polygonal arcs), and `Schoenflies.isPolyArcCarrier_of_isPolygonal` (a polygonal
  arc is the carrier of a simple vertex chain);
* Wesley Pegden's `crossing-consequences` (https://github.com/wpegden/crossing-consequences,
  commit `8769d142`, Apache-2.0, produced by Trellis): `OrdinaryPolygonalDrawing`, Euler's
  formula and `ConnectedPlanarEdgeBound` (`m ≤ 3n - 6`).

Main results:
* `exists_ordinary_of_crossings_eq_empty`: a crossing-free `Drawing` yields a crossing-free
  `OrdinaryPolygonalDrawing`;
* `edge_bound_of_crossingCount_eq_zero`: a connected finite graph with `n ≥ 3` vertices and a
  crossing-free drawing has at most `3n - 6` edges;
* `K5_crossingCount_ne_zero`, `crossingNumber_K5`: `cr(K₅) = 1`.
-/

namespace OMA.AlbertsonFoundations

open Set OMA.S_opg_crossing_numbers_and_coloring Schoenflies
open scoped Graph

variable {V : Type*}

/-! ## Coordinates -/

/-- `ℝ × ℝ` as the Euclidean plane. -/
noncomputable def toPlane (p : ℝ × ℝ) : Plane := !₂[p.1, p.2]

lemma toPlane_injective : Function.Injective toPlane := by
  intro p q h
  have h0 := congrArg (fun z : Plane => z 0) h
  have h1 := congrArg (fun z : Plane => z 1) h
  simp [toPlane] at h0 h1
  exact Prod.ext h0 h1

lemma continuous_toPlane : Continuous toPlane := by
  unfold toPlane
  fun_prop

/-! ## The plane graph of a drawing -/

variable {G : SimpleGraph V}

/-- The plane point of a vertex. -/
noncomputable def vpt (D : Drawing G) (u : V) : Plane := toPlane (D.pos u)

lemma vpt_injective (D : Drawing G) : Function.Injective (vpt D) :=
  toPlane_injective.comp D.pos_inj

/-- The abstract multigraph (in the sense of Mathlib's `Graph`) underlying a drawing: its
vertices are the plane points of the vertices, its edges the edges of `G`. -/
noncomputable def planeGraph (D : Drawing G) : Graph Plane (Sym2 V) where
  vertexSet := range (vpt D)
  IsLink e x y := e ∈ G.edgeSet ∧ ∃ u v, e = s(u, v) ∧ x = vpt D u ∧ y = vpt D v
  edgeSet := G.edgeSet
  isLink_symm := by
    intro e _
    exact ⟨fun x y ⟨h, u, v, huv, hx, hy⟩ => ⟨h, v, u, huv.trans Sym2.eq_swap, hy, hx⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w ⟨-, a, b, rfl, rfl, rfl⟩ ⟨-, c, d, hcd, rfl, rfl⟩
    rcases Sym2.eq_iff.mp hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; rfl
    · right; rfl
  edge_mem_iff_exists_isLink := by
    intro e
    constructor
    · intro he
      induction e using Sym2.ind with
      | h u v => exact ⟨_, _, he, u, v, rfl, rfl, rfl⟩
    · rintro ⟨x, y, he, -⟩
      exact he
  left_mem_of_isLink := by
    rintro e x y ⟨-, u, v, -, rfl, -⟩
    exact ⟨u, rfl⟩

lemma planeGraph_isLink {D : Drawing G} {e : Sym2 V} {x y : Plane} :
    (planeGraph D).IsLink e x y ↔
      e ∈ G.edgeSet ∧ ∃ u v, e = s(u, v) ∧ x = vpt D u ∧ y = vpt D v := Iff.rfl

lemma planeGraph_edgeSet (D : Drawing G) : E(planeGraph D) = G.edgeSet := rfl

lemma planeGraph_vertexSet (D : Drawing G) : V(planeGraph D) = range (vpt D) := rfl

instance planeGraph_finite [Fintype V] (D : Drawing G) : (planeGraph D).Finite where
  finite_vertexSet := Set.finite_range _
  finite_edgeSet := by
    classical
    exact Set.toFinite G.edgeSet

/-- A vertex of an edge is incident with it in the plane graph. -/
lemma planeGraph_inc {D : Drawing G} {e : Sym2 V} (he : e ∈ G.edgeSet) {u : V} (hu : u ∈ e) :
    (planeGraph D).Inc e (vpt D u) :=
  ⟨vpt D (Sym2.Mem.other hu), he, u, _, (Sym2.other_spec hu).symm, rfl, rfl⟩

open Classical in
/-- The arcs of a drawing, as maps into `Plane`, indexed by `Sym2 V`. -/
noncomputable def planeArc (D : Drawing G) (e : Sym2 V) (t : ℝ) : Plane :=
  if h : e ∈ G.edgeSet then toPlane (D.arc ⟨e, h⟩ t) else 0

lemma planeArc_eq (D : Drawing G) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    planeArc D e = fun t => toPlane (D.arc ⟨e, he⟩ t) := by
  funext t
  simp [planeArc, he]

/-- A parameter of `[0, 1]` is interior, or the arc is at a vertex of the edge there. -/
lemma arc_end_cases (D : Drawing G) (e : G.edgeSet) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t ∈ Ioo (0 : ℝ) 1 ∨ ∃ u ∈ (e : Sym2 V), D.arc e t = D.pos u := by
  have hends := D.arc_ends e
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · right
    subst h0
    have hm : D.arc e 0 ∈ Sym2.map D.pos e.1 := hends ▸ Sym2.mem_mk_left _ _
    obtain ⟨u, hu, hpu⟩ := Sym2.mem_map.mp hm
    exact ⟨u, hu, hpu.symm⟩
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · right
    subst h1
    have hm : D.arc e 1 ∈ Sym2.map D.pos e.1 := hends ▸ Sym2.mem_mk_right _ _
    obtain ⟨u, hu, hpu⟩ := Sym2.mem_map.mp hm
    exact ⟨u, hu, hpu.symm⟩
  left
  exact ⟨h0, h1⟩

/-- **A crossing-free drawing is a plane graph** in the sense of `schoenflies-lean`. -/
theorem isDrawing_of_crossings_eq_empty (D : Drawing G) (hD : crossings D = ∅) :
    Graph.IsDrawing (planeGraph D) (planeArc D) where
  edge_param := by
    intro e he
    have he' : e ∈ G.edgeSet := he
    rw [planeArc_eq D he']
    refine ⟨continuous_toPlane.comp_continuousOn (D.arc_cont _),
      toPlane_injective.comp_injOn (D.arc_inj _), he', ?_⟩
    have hends := D.arc_ends ⟨e, he'⟩
    induction e using Sym2.ind with
    | h u v =>
      simp only [Sym2.map_mk] at hends
      rcases Sym2.eq_iff.mp hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact ⟨u, v, rfl, by simp [vpt, h0], by simp [vpt, h1]⟩
      · exact ⟨v, u, Sym2.eq_swap, by simp [vpt, h0], by simp [vpt, h1]⟩
  vertex_mem_edgeArc := by
    rintro e x y v ⟨he, a, b, rfl, rfl, rfl⟩ ⟨w, rfl⟩ ⟨t, ht, hwt⟩
    rw [planeArc_eq D he] at hwt
    have hwt' : D.arc ⟨_, he⟩ t = D.pos w := toPlane_injective hwt
    rcases arc_end_cases D ⟨_, he⟩ ht with hI | ⟨u, hu, hpu⟩
    · exact absurd ⟨w, hwt'.symm⟩ (D.arc_avoids _ t hI)
    · have hw : w = u := D.pos_inj (hwt'.symm.trans hpu)
      subst hw
      rcases Sym2.mem_iff.mp hu with rfl | rfl
      · left; rfl
      · right; rfl
  edge_inter := by
    rintro e f he hf hef p ⟨t, ht, rfl⟩ ⟨s, hs, hst⟩
    have he' : e ∈ G.edgeSet := he
    have hf' : f ∈ G.edgeSet := hf
    rw [planeArc_eq D he'] at hst ⊢
    rw [planeArc_eq D hf'] at hst
    have hst' : D.arc ⟨f, hf'⟩ s = D.arc ⟨e, he'⟩ t := toPlane_injective hst
    rcases arc_end_cases D ⟨e, he'⟩ ht with htI | ⟨u, hu, hpu⟩
    · rcases arc_end_cases D ⟨f, hf'⟩ hs with hsI | ⟨u', _, hpu'⟩
      · exfalso
        have hmem : (s(⟨e, he'⟩, ⟨f, hf'⟩), D.arc ⟨e, he'⟩ t) ∈ crossings D := by
          refine ⟨?_, ?_⟩
          · rw [Sym2.mk_isDiag_iff]
            intro h
            exact hef (congrArg Subtype.val h)
          · intro x hx
            rcases Sym2.mem_iff.mp hx with rfl | rfl
            · exact ⟨t, htI, rfl⟩
            · exact ⟨s, hsI, hst'⟩
        rw [hD] at hmem
        exact hmem
      · exact absurd ⟨u', (hst'.symm.trans hpu').symm⟩ (D.arc_avoids _ t htI)
    · rcases arc_end_cases D ⟨f, hf'⟩ hs with hsI | ⟨u', hu', hpu'⟩
      · exact absurd ⟨u, (hst'.trans hpu).symm⟩ (D.arc_avoids _ s hsI)
      · have huu : u' = u := D.pos_inj (hpu'.symm.trans (hst'.trans hpu))
        subst huu
        simp only [hpu]
        exact ⟨⟨u', rfl⟩, planeGraph_inc he' hu, planeGraph_inc hf' hu'⟩

/-! ## Simple vertex chains as `PolygonalArc`s -/

namespace PolyArcBridge

variable {n : ℕ} (A : PolyArc n)

lemma vertex_mem_edge_self (k : ℕ) : A.vertex k ∈ A.edge k := left_mem_segment ℝ _ _

lemma vertex_mem_edge_pred (k : ℕ) : A.vertex (k + 1) ∈ A.edge k := right_mem_segment ℝ _ _

lemma edge_inter_subset {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (hij : i ≠ j) {x : Plane}
    (hxi : x ∈ A.edge i) (hxj : x ∈ A.edge j) : x ∈ ({A.vertex i, A.vertex (i + 1)} : Set Plane) :=
  A.edges_meet i hi j hj hij ⟨hxi, hxj⟩

/-- A `PolyArc` (Begué) as a `PolygonalArc` (Pegden). -/
noncomputable def toPolygonalArc : PolygonalArc where
  vertices := (List.range (n + 2)).map A.vertex
  length_ge_two := by simp
  source := A.vertex 0
  target := A.vertex (n + 1)
  source_eq_head := by
    rw [List.head?_eq_getElem?]
    simp
  target_eq_last := by
    rw [List.getLast?_eq_getElem?]
    simp
  carrier := A.carrier
  relativeInterior := A.carrier \ {A.vertex 0, A.vertex (n + 1)}
  carrier_eq := by
    ext x
    simp only [PolyArc.mem_carrier_iff, PolyArc.edge, List.length_map, List.length_range,
      List.getElem_map, List.getElem_range, mem_setOf_eq]
    constructor
    · rintro ⟨i, hi, hx⟩
      exact ⟨i, by omega, hx⟩
    · rintro ⟨i, hi, hx⟩
      exact ⟨i, by omega, hx⟩
  relativeInterior_eq := rfl
  simple_vertices := List.Nodup.map A.vertex_inj List.nodup_range
  segment_intersections := by
    intro i j hi hj hij
    simp only [List.length_map, List.length_range] at hi hj
    simp only [List.getElem_map, List.getElem_range]
    have hin : i ≤ n := by omega
    have hjn : j ≤ n := by omega
    have hne : i ≠ j := by omega
    split_ifs with hj1
    · subst hj1
      ext x
      simp only [mem_inter_iff, mem_singleton_iff]
      constructor
      · rintro ⟨hx1, hx2⟩
        have h1 := edge_inter_subset A hin hjn hne hx1 hx2
        have h2 := edge_inter_subset A hjn hin hne.symm hx2 hx1
        rcases h1 with h1 | h1
        · rcases h2 with h2 | h2
          · exact absurd (A.vertex_inj (h1.symm.trans h2)) (by omega)
          · exact absurd (A.vertex_inj (h1.symm.trans h2)) (by omega)
        · exact h1
      · rintro rfl
        exact ⟨vertex_mem_edge_pred A i, vertex_mem_edge_self A (i + 1)⟩
    · ext x
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hx1 hx2
      have h1 := edge_inter_subset A hin hjn hne hx1 hx2
      have h2 := edge_inter_subset A hjn hin hne.symm hx2 hx1
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        exact absurd (A.vertex_inj (h1.symm.trans h2)) (by omega)
  vertices_avoid_nonincident_interiors := by
    intro i k hi hk hki hki1 hmem
    simp only [List.length_map, List.length_range] at hi hk
    simp only [List.getElem_map, List.getElem_range] at hmem
    have hin : i ≤ n := by omega
    have hseg := openSegment_subset_segment ℝ _ _ hmem
    by_cases hkn : k ≤ n
    · have h := edge_inter_subset A hin hkn (Ne.symm hki) hseg (vertex_mem_edge_self A k)
      rcases h with h | h
      · exact hki (A.vertex_inj h)
      · exact hki1 (A.vertex_inj h)
    · have hk' : k = n + 1 := by omega
      subst hk'
      have hin' : i ≠ n := fun h => hki1 (by omega)
      have h := edge_inter_subset A hin le_rfl hin' hseg (vertex_mem_edge_pred A n)
      rcases h with h | h
      · exact hki (A.vertex_inj h)
      · exact hki1 (A.vertex_inj h)

@[simp] lemma toPolygonalArc_carrier : (toPolygonalArc A).carrier = A.carrier := rfl
@[simp] lemma toPolygonalArc_source : (toPolygonalArc A).source = A.vertex 0 := rfl
@[simp] lemma toPolygonalArc_target : (toPolygonalArc A).target = A.vertex (n + 1) := rfl

end PolyArcBridge

/-- A polygonal arc between two points is the carrier of a `PolygonalArc` with those ends. -/
lemma exists_polygonalArc {P : Set Plane} {a b : Plane} (hP : IsArcBetween P a b)
    (hpoly : IsPolygonal P) :
    ∃ Γ : PolygonalArc, Γ.carrier = P ∧ Γ.source = a ∧ Γ.target = b := by
  obtain ⟨n, A, hcar, h0, h1⟩ := isPolyArcCarrier_of_isPolygonal hP hpoly
  exact ⟨PolyArcBridge.toPolygonalArc A, hcar, h0, h1⟩

lemma segment_infinite {p q : Plane} (hpq : p ≠ q) : (segment ℝ p q).Infinite := by
  rw [segment_eq_image_lineMap]
  exact (Set.Icc_infinite (zero_lt_one' ℝ)).image
    (AffineMap.lineMap_injective ℝ hpq).injOn

/-! ## Crossing-free drawings give crossing-free ordinary polygonal drawings -/

/-- **Bridge.** A crossing-free `Drawing` (continuous arcs) of a finite graph gives a
crossing-free `OrdinaryPolygonalDrawing` of the same graph. -/
theorem exists_ordinary_of_crossings_eq_empty [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (D : Drawing G) (hD : crossings D = ∅) :
    ∃ D' : OrdinaryPolygonalDrawing G, D'.crossingSet.card = 0 := by
  classical
  obtain ⟨dr, hdr, hpoly⟩ :=
    Graph.polygonal_redrawing (planeGraph D) (planeArc D) (isDrawing_of_crossings_eq_empty D hD)
  have hlink : ∀ e : G.edgeFinset,
      (planeGraph D).IsLink e.1 (vpt D (Quot.out e.1).1) (vpt D (Quot.out e.1).2) := fun e =>
    ⟨SimpleGraph.mem_edgeFinset.mp e.2, _, _, (Quot.out_eq e.1).symm, rfl, rfl⟩
  have key : ∀ e : G.edgeFinset, ∃ Γ : PolygonalArc,
      Γ.carrier = Graph.edgeArc dr e.1 ∧ Γ.source = vpt D (Quot.out e.1).1 ∧
        Γ.target = vpt D (Quot.out e.1).2 := fun e =>
    exists_polygonalArc (hdr.edge_isArcBetween (hlink e))
      (hpoly e.1 (SimpleGraph.mem_edgeFinset.mp e.2))
  choose Γ hΓcar hΓs hΓt using key
  -- interiors of distinct edges are disjoint
  have hint : ∀ e : G.edgeFinset, ∀ p, p ∈ (Γ e).relativeInterior →
      p ∈ Graph.edgeArc dr e.1 ∧ p ≠ vpt D (Quot.out e.1).1 ∧ p ≠ vpt D (Quot.out e.1).2 := by
    intro e p hp
    rw [(Γ e).relativeInterior_eq, hΓcar, hΓs, hΓt] at hp
    refine ⟨hp.1, fun h => hp.2 (Or.inl h), fun h => hp.2 (Or.inr h)⟩
  have hdisj : ∀ e₁ e₂ : G.edgeFinset, e₁ ≠ e₂ → ∀ p,
      p ∈ (Γ e₁).relativeInterior → p ∈ (Γ e₂).relativeInterior → False := by
    intro e₁ e₂ hne p h₁ h₂
    obtain ⟨hp₁, hne₁, hne₁'⟩ := hint e₁ p h₁
    obtain ⟨hp₂, -, -⟩ := hint e₂ p h₂
    have hne' : e₁.1 ≠ e₂.1 := fun h => hne (Subtype.ext h)
    obtain ⟨-, ⟨y, -, a, b, hab, rfl, -⟩, -⟩ :=
      hdr.edge_inter (SimpleGraph.mem_edgeFinset.mp e₁.2) (SimpleGraph.mem_edgeFinset.mp e₂.2)
        hne' hp₁ hp₂
    have hout : s((Quot.out e₁.1).1, (Quot.out e₁.1).2) = e₁.1 := Quot.out_eq e₁.1
    have : s((Quot.out e₁.1).1, (Quot.out e₁.1).2) = s(a, b) := hout.trans hab
    rcases Sym2.eq_iff.mp this with ⟨h, -⟩ | ⟨-, h⟩
    · exact hne₁ (by rw [h])
    · exact hne₁' (by rw [h])
  refine ⟨{
    vertexPlacement := vpt D
    vertexPlacement_injective := vpt_injective D
    edgeArc := Γ
    edgeArc_endpoints := fun e => ⟨(Quot.out e.1).1, (Quot.out e.1).2, ?_, ?_, Or.inl ⟨hΓs e, hΓt e⟩⟩
    crossingSet := ∅
    no_vertex_in_edge_interior := ?_
    no_three_edge_interiors_meet := ?_
    transverse_intersections := ?_
    no_shared_nondegenerate_subarc := ?_
    crossingSet_spec := ?_
    adjacentEdgeCrossingCount := 0
    adjacentEdgeCrossingCount_eq := by simp }, by simp⟩
  · have h := SimpleGraph.mem_edgeFinset.mp e.2
    rw [← Quot.out_eq e.1] at h
    exact h
  · exact (Quot.out_eq e.1).symm
  · intro v e hv
    obtain ⟨hp, hne, hne'⟩ := hint e _ hv
    rcases hdr.vertex_mem_edgeArc (hlink e) ⟨v, rfl⟩ hp with h | h
    · exact hne h
    · exact hne' h
  · intro e₁ e₂ e₃ p h12 _ _ hp1 hp2 _
    exact hdisj e₁ e₂ h12 p hp1 hp2
  · intro e₁ e₂ p h12 hp1 hp2
    exact (hdisj e₁ e₂ h12 p hp1 hp2).elim
  · rintro e₁ e₂ h12 ⟨i, j, hi, hj, p, q, hpq, hsub⟩
    have hne' : e₁.1 ≠ e₂.1 := fun h => h12 (Subtype.ext h)
    have hfin : (segment ℝ p q).Finite := by
      refine (Set.finite_range (vpt D)).subset ?_
      intro x hx
      have hx1 : x ∈ Graph.edgeArc dr e₁.1 := by
        rw [← hΓcar, (Γ e₁).carrier_eq]
        exact ⟨i, hi, (hsub hx).1⟩
      have hx2 : x ∈ Graph.edgeArc dr e₂.1 := by
        rw [← hΓcar, (Γ e₂).carrier_eq]
        exact ⟨j, hj, (hsub hx).2⟩
      exact (hdr.edge_inter (SimpleGraph.mem_edgeFinset.mp e₁.2)
        (SimpleGraph.mem_edgeFinset.mp e₂.2) hne' hx1 hx2).1
    exact segment_infinite hpq hfin
  · intro p
    simp only [Finset.notMem_empty, false_iff, not_exists, not_and]
    intro e₁ e₂ h12 hp1 hp2
    exact hdisj e₁ e₂ h12 p hp1 hp2

/-! ## Consequences -/

lemma crossings_eq_empty_of_crossingCount_eq_zero {G : SimpleGraph V} (D : Drawing G)
    (hD : crossingCount D = 0) : crossings D = ∅ :=
  Set.encard_eq_zero.mp hD

/-- **Planar edge bound for the corrected drawings.** A connected finite simple graph with
`n ≥ 3` vertices that has a crossing-free drawing has at most `3n - 6` edges. -/
theorem edge_bound_of_crossingCount_eq_zero [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) (D : Drawing G)
    (hD : crossingCount D = 0) :
    G.edgeFinset.card ≤ 3 * Fintype.card V - 6 :=
  ConnectedPlanarEdgeBound G hconn hn
    (exists_ordinary_of_crossings_eq_empty D (crossings_eq_empty_of_crossingCount_eq_zero D hD))

/-- **`K₅` has no crossing-free drawing.** -/
theorem K5_crossingCount_ne_zero (D : Drawing (⊤ : SimpleGraph (Fin 5))) : crossingCount D ≠ 0 := by
  classical
  intro hD
  have h := edge_bound_of_crossingCount_eq_zero (⊤ : SimpleGraph (Fin 5)) SimpleGraph.connected_top
    (by simp) D hD
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at h
  exact absurd h (by decide)

/-- **`cr(K₅) = 1`** for the corrected crossing number. -/
theorem crossingNumber_K5 : crossingNumber (⊤ : SimpleGraph (Fin 5)) = 1 :=
  OMA.AlbertsonRegression.crossingNumber_K5_eq_one_iff.mpr K5_crossingCount_ne_zero

end OMA.AlbertsonFoundations

#print axioms OMA.AlbertsonFoundations.isDrawing_of_crossings_eq_empty
#print axioms OMA.AlbertsonFoundations.exists_ordinary_of_crossings_eq_empty
#print axioms OMA.AlbertsonFoundations.edge_bound_of_crossingCount_eq_zero
#print axioms OMA.AlbertsonFoundations.K5_crossingCount_ne_zero
#print axioms OMA.AlbertsonFoundations.crossingNumber_K5
