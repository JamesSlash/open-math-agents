import Albertson.Resolve
import Albertson.Smoothing
import Tablet.AdjacentEdgeTailFreeReroute
import Tablet.NoAdjacentMinimalDrawing

/-!
# Good-drawing normalisation: in a minimal drawing, two edges cross at most once

Strategy (no new rerouting surgery):
1. Suppose edges `e, f` of a minimal, adjacent-crossing-free drawing meet at `x ≠ y`.
   Resolve `x` (`Resolve.drawing`): the result has one crossing fewer, and `y` becomes a
   crossing of two *adjacent* pieces (both end at the new vertex).
2. Pegden's `AdjacentEdgeTailFreeReroute` removes at least one more crossing, and
   `NoAdjacentMinimalDrawing` then gives an adjacent-crossing-free drawing of the resolved
   graph with at most `cr − 2` crossings.
3. **Unresolve** (`glue`, this file): glue the four pieces back at the new vertex. This gives
   a drawing of the original graph with at most `cr − 1` crossings, contradicting minimality.
-/

set_option linter.unusedSectionVars false

open Classical
noncomputable section

namespace OMA.AlbertsonFoundations.Unresolve

open PA

/-- Gluing two arcs end to end at a single shared point. -/
lemma glue2 (A B : PolygonalArc) (hAB : A.target = B.source)
    (hmeet : A.carrier ∩ B.carrier ⊆ {A.target})
    (h1 : A.source ∉ B.relativeInterior) (h2 : B.target ∉ A.relativeInterior)
    (h3 : A.source ≠ B.target) :
    ∃ Γ : PolygonalArc, Γ.source = A.source ∧ Γ.target = B.target ∧
      Γ.carrier = A.carrier ∪ B.carrier ∧
      Γ.relativeInterior = (A.carrier ∪ B.carrier) \ {A.source, B.target} ∧
      ∀ i (hi : i + 1 < Γ.vertices.length),
        SegOf A Γ.vertices[i] Γ.vertices[i + 1] ∨ SegOf B Γ.vertices[i] Γ.vertices[i + 1] := by
  let L : List PolygonalArc := [A, B]
  have hattach : ∀ n (hn : n + 1 < L.length), (L[n]).target = (L[n + 1]).source := by
    intro n hn
    have : n = 0 := by simp [L] at hn; omega
    subst this; exact hAB
  have hsucc : ∀ n (hn : n + 1 < L.length),
      (L[n]).carrier ∩ (L[n + 1]).carrier ⊆ ({(L[n]).target} : Set P2) := by
    intro n hn
    have : n = 0 := by simp [L] at hn; omega
    subst this; exact hmeet
  have hnon : ∀ k l (hk : k < L.length) (hl : l < L.length),
      k + 1 < l ∨ l + 1 < k → Disjoint (L[k]).carrier (L[l]).carrier := by
    intro k l hk hl h
    simp [L] at hk hl; omega
  obtain ⟨cert1, cert2⟩ := PolygonalArcEndpointGluedSegmentCertificates L hattach hsucc hnon
  obtain ⟨Γ, -, hs, ht, hc, hr, -, -, hseg⟩ :=
    PolygonalArcFromEndpointGluedPieces L A.source B.target (by simp [L])
      (by intro Γ h; simp [L] at h; rw [← h])
      (by intro Γ h; simp [L] at h; rw [← h])
      hattach
      (by
        intro i hi
        obtain ⟨k, hk, m, hm, -, e1, e2⟩ := PolygonalArcEndpointGluedSegmentOccurrence L hattach i hi
        rw [e1, e2]
        intro h
        have := (List.Nodup.getElem_inj_iff (L[k]).simple_vertices).mp h
        omega)
      cert1 cert2
      (by
        intro Γ hΓ
        simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hΓ
        rw [Set.disjoint_left]
        rcases hΓ with rfl | rfl
        · rintro p hp (rfl | rfl)
          · exact not_mem_relint_source _ hp
          · exact h2 hp
        · rintro p hp (rfl | rfl)
          · exact h1 hp
          · exact not_mem_relint_target _ hp)
  have hcar : {p | ∃ piece : PolygonalArc, piece ∈ L ∧ p ∈ piece.carrier} = A.carrier ∪ B.carrier := by
    ext p; simp [L]
  refine ⟨Γ, hs, ht, hc.trans hcar, hr.trans (by rw [hcar]), fun i hi => ?_⟩
  obtain ⟨piece, hp, m, hm, h⟩ := hseg i hi
  simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · left; refine ⟨m, hm, ?_⟩
    rcases h with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨a.symm, b.symm⟩
    · exact Or.inr ⟨b.symm, a.symm⟩
  · right; refine ⟨m, hm, ?_⟩
    rcases h with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨a.symm, b.symm⟩
    · exact Or.inr ⟨b.symm, a.symm⟩


lemma segOf_eq {Γ : PolygonalArc} {a b : P2} (h : SegOf Γ a b) :
    ∃ k, ∃ hk : k + 1 < Γ.vertices.length, segment ℝ Γ.vertices[k] Γ.vertices[k + 1] =
      segment ℝ a b := by
  obtain ⟨k, hk, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · exact ⟨k, hk, by rw [h1, h2]⟩
  · exact ⟨k, hk, by rw [h1, h2, segment_symm]⟩

/-! ## Unresolving: gluing the pieces back at the dummy vertex -/

section Glue

open Resolve

variable {W : Type*} [Fintype W] {H : SimpleGraph W} [Fintype H.edgeSet]
  {g₁ g₂ : H.edgeFinset}
  (D : OrdinaryPolygonalDrawing (H' H g₁.1 g₂.1))

lemma no_adj_gen {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (D : OrdinaryPolygonalDrawing G) (hadj : D.adjacentEdgeCrossingCount = 0)
    {e₁ e₂ : G.edgeFinset} (hne : e₁ ≠ e₂) {v : V} (h1 : v ∈ e₁.1) (h2 : v ∈ e₂.1) {p : P2}
    (hp1 : p ∈ (D.edgeArc e₁).relativeInterior) (hp2 : p ∈ (D.edgeArc e₂).relativeInterior) :
    False := by
  have hcs : p ∈ D.crossingSet := (D.crossingSet_spec p).mpr ⟨e₁, e₂, hne, hp1, hp2⟩
  rw [D.adjacentEdgeCrossingCount_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hadj
  exact hadj hcs ⟨e₁, e₂, hne, ⟨v, h1, h2⟩, hp1, hp2⟩

lemma no_adj (hadj : D.adjacentEdgeCrossingCount = 0) {e₁ e₂ : E' g₁ g₂} (hne : e₁ ≠ e₂)
    {v : Option W} (h1 : v ∈ e₁.1) (h2 : v ∈ e₂.1) {p : P2}
    (hp1 : p ∈ (D.edgeArc e₁).relativeInterior) (hp2 : p ∈ (D.edgeArc e₂).relativeInterior) :
    False := no_adj_gen D hadj hne h1 h2 hp1 hp2

/-- The new edge `none — u`. -/
def N (u : W) (hu : u ∈ g₁.1 ∨ u ∈ g₂.1) : E' g₁ g₂ := ⟨s(none, some u), mem_new hu⟩

lemma new_ends (u : W) (hu : u ∈ g₁.1 ∨ u ∈ g₂.1) :
    ((D.edgeArc (N u hu)).source = D.vertexPlacement (some u) ∧
      (D.edgeArc (N u hu)).target = D.vertexPlacement none) ∨
    ((D.edgeArc (N u hu)).source = D.vertexPlacement none ∧
      (D.edgeArc (N u hu)).target = D.vertexPlacement (some u)) := by
  obtain ⟨a, b, -, he, h⟩ := D.edgeArc_endpoints (N u hu)
  have he' : (s(none, some u) : Sym2 (Option W)) = s(a, b) := he
  rcases Sym2.eq_iff.mp he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩

lemma mem_carrier_N (u : W) (hu : u ∈ g₁.1 ∨ u ∈ g₂.1) {p : P2} :
    p ∈ (D.edgeArc (N u hu)).carrier ↔ p ∈ (D.edgeArc (N u hu)).relativeInterior ∨
      p = D.vertexPlacement (some u) ∨ p = D.vertexPlacement none := by
  rw [mem_carrier_iff]
  rcases new_ends D u hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> tauto

/-- The piece of the new edge at `u`, oriented from `u` to the dummy vertex. -/
def toZ (u : W) (hu : u ∈ g₁.1 ∨ u ∈ g₂.1) : PolygonalArc :=
  if (D.edgeArc (N u hu)).source = D.vertexPlacement (some u) then D.edgeArc (N u hu)
  else PolygonalArcReverse (D.edgeArc (N u hu))

lemma toZ_carrier (u hu) : (toZ D u hu).carrier = (D.edgeArc (N u hu)).carrier := by
  unfold toZ; split_ifs <;> rfl

lemma toZ_relint (u hu) :
    (toZ D u hu).relativeInterior = (D.edgeArc (N u hu)).relativeInterior := by
  unfold toZ; split_ifs <;> rfl

lemma toZ_ends (u hu) : (toZ D u hu).source = D.vertexPlacement (some u) ∧
    (toZ D u hu).target = D.vertexPlacement none := by
  have hne : D.vertexPlacement none ≠ D.vertexPlacement (some u) :=
    fun h => by cases D.vertexPlacement_injective h
  unfold toZ
  rcases new_ends D u hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_pos h1]; exact ⟨h1, h2⟩
  · rw [if_neg (by rw [h1]; exact hne)]; exact ⟨h2, h1⟩

lemma toZ_seg (u hu) {a b : P2} (h : SegOf (toZ D u hu) a b) : SegOf (D.edgeArc (N u hu)) a b := by
  unfold toZ at h; split_ifs at h
  · exact h
  · exact segOf_of_reverse h

lemma meet_N {u v : W} (hu : u ∈ g₁.1 ∨ u ∈ g₂.1) (hv : v ∈ g₁.1 ∨ v ∈ g₂.1) (huv : u ≠ v)
    (hadj : D.adjacentEdgeCrossingCount = 0) :
    (D.edgeArc (N u hu)).carrier ∩ (D.edgeArc (N v hv)).carrier ⊆
      {D.vertexPlacement none} := by
  have hne : N u hu ≠ N v hv := by
    intro h
    have : (s(none, some u) : Sym2 (Option W)) = s(none, some v) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp this with ⟨-, h⟩ | ⟨h, -⟩
    · exact huv (Option.some.inj h)
    · cases h
  rintro p ⟨hp1, hp2⟩
  rw [mem_carrier_N] at hp1 hp2
  show p = _
  rcases hp1 with r1 | rfl | rfl
  · rcases hp2 with r2 | rfl | rfl
    · exact (no_adj D hadj hne (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _) r1 r2).elim
    · exact (D.no_vertex_in_edge_interior _ _ r1).elim
    · exact (D.no_vertex_in_edge_interior _ _ r1).elim
  · rcases hp2 with r2 | h | h
    · exact (D.no_vertex_in_edge_interior _ _ r2).elim
    · exact (huv (Option.some.inj (D.vertexPlacement_injective h))).elim
    · exact h
  · rfl

lemma mem_g {g : H.edgeFinset} (hg : g = g₁ ∨ g = g₂) {w : W} (hw : w ∈ g.1) :
    w ∈ g₁.1 ∨ w ∈ g₂.1 := by
  rcases hg with rfl | rfl
  · exact Or.inl hw
  · exact Or.inr hw

lemma eu_mem (g : H.edgeFinset) : eu g ∈ g.1 := by rw [e_eq g]; exact Sym2.mem_mk_left _ _
lemma ev_mem (g : H.edgeFinset) : ev g ∈ g.1 := by rw [e_eq g]; exact Sym2.mem_mk_right _ _

lemma eu_ne_ev (g : H.edgeFinset) : eu g ≠ ev g := (e_adj g).ne

lemma glue_ex (hadj : D.adjacentEdgeCrossingCount = 0) (g : H.edgeFinset) (hg : g = g₁ ∨ g = g₂) :
    ∃ Γ : PolygonalArc, Γ.source = D.vertexPlacement (some (eu g)) ∧
      Γ.target = D.vertexPlacement (some (ev g)) ∧
      Γ.carrier = (D.edgeArc (N _ (mem_g hg (eu_mem g)))).carrier ∪
        (D.edgeArc (N _ (mem_g hg (ev_mem g)))).carrier ∧
      Γ.relativeInterior = ((D.edgeArc (N _ (mem_g hg (eu_mem g)))).carrier ∪
        (D.edgeArc (N _ (mem_g hg (ev_mem g)))).carrier) \
          {D.vertexPlacement (some (eu g)), D.vertexPlacement (some (ev g))} ∧
      ∀ i (hi : i + 1 < Γ.vertices.length),
        SegOf (D.edgeArc (N _ (mem_g hg (eu_mem g)))) Γ.vertices[i] Γ.vertices[i + 1] ∨
        SegOf (D.edgeArc (N _ (mem_g hg (ev_mem g)))) Γ.vertices[i] Γ.vertices[i + 1] := by
  set hu := mem_g hg (eu_mem g)
  set hv := mem_g hg (ev_mem g)
  obtain ⟨as, at'⟩ := toZ_ends D _ hu
  obtain ⟨bs, bt⟩ := toZ_ends D _ hv
  have hvp : D.vertexPlacement (some (eu g)) ≠ D.vertexPlacement (some (ev g)) :=
    fun h => eu_ne_ev g (Option.some.inj (D.vertexPlacement_injective h))
  obtain ⟨Γ, hs, ht, hc, hr, hseg⟩ := glue2 (toZ D _ hu) (PolygonalArcReverse (toZ D _ hv))
    (by show _ = (toZ D _ hv).target; rw [at', bt])
    (by
      show (toZ D _ hu).carrier ∩ (toZ D _ hv).carrier ⊆ _
      rw [toZ_carrier, toZ_carrier, at']
      exact meet_N D hu hv (eu_ne_ev g) hadj)
    (by
      show _ ∉ (toZ D _ hv).relativeInterior
      rw [as, toZ_relint]; exact D.no_vertex_in_edge_interior _ _)
    (by
      show (toZ D _ hv).source ∉ _
      rw [bs, toZ_relint]; exact D.no_vertex_in_edge_interior _ _)
    (by show (toZ D _ hu).source ≠ (toZ D _ hv).source; rw [as, bs]; exact hvp)
  have hc' : (PolygonalArcReverse (toZ D _ hv)).carrier = (D.edgeArc (N _ hv)).carrier :=
    toZ_carrier D _ hv
  have hs' : (PolygonalArcReverse (toZ D _ hv)).target = D.vertexPlacement (some (ev g)) := bs
  refine ⟨Γ, hs.trans as, ht.trans hs', ?_, ?_, ?_⟩
  · rw [hc, toZ_carrier, hc']
  · rw [hr, toZ_carrier, hc', as, hs']
  · intro i hi
    rcases hseg i hi with h | h
    · exact Or.inl (toZ_seg D _ hu h)
    · exact Or.inr (toZ_seg D _ hv (segOf_of_reverse h))


variable (hadj : D.adjacentEdgeCrossingCount = 0)

/-- The glued arc of `g ∈ {g₁, g₂}`. -/
def glued (g : H.edgeFinset) (hg : g = g₁ ∨ g = g₂) : PolygonalArc :=
  Classical.choose (glue_ex D hadj g hg)

lemma map_mem (h : H.edgeFinset) (hg : ¬ (h = g₁ ∨ h = g₂)) :
    h.1.map some ∈ E' g₁ g₂ := by
  rw [SimpleGraph.mem_edgeFinset, e_eq h, Sym2.map_mk, SimpleGraph.mem_edgeSet, H'_adj_some]
  refine ⟨e_adj h, fun e => hg (Or.inl (Subtype.ext ((e_eq h).trans e))),
    fun e => hg (Or.inr (Subtype.ext ((e_eq h).trans e)))⟩

/-- The arcs of the unresolved drawing. -/
def arc'' (h : H.edgeFinset) : PolygonalArc :=
  if hg : h = g₁ ∨ h = g₂ then glued D hadj h hg else D.edgeArc ⟨h.1.map some, map_mem h hg⟩

/-- `e` is one of the pieces `h` was cut into. -/
def IsPiece (h : H.edgeFinset) (e : E' g₁ g₂) : Prop :=
  e.1 = h.1.map some ∨ ((h = g₁ ∨ h = g₂) ∧ ∃ w ∈ h.1, e.1 = s(none, some w))

lemma not_map_g {e : E' g₁ g₂} {g : H.edgeFinset} (hg : g = g₁ ∨ g = g₂)
    (he : e.1 = g.1.map some) : False := by
  have := SimpleGraph.mem_edgeFinset.mp e.2
  rw [he, e_eq g, Sym2.map_mk, SimpleGraph.mem_edgeSet, H'_adj_some] at this
  rcases hg with rfl | rfl
  · exact this.2.1 (e_eq _).symm
  · exact this.2.2 (e_eq _).symm

lemma none_not_mem_map' (z : Sym2 W) : none ∉ z.map some := by
  rw [Sym2.mem_map]; rintro ⟨a, -, h⟩; cases h

lemma piece_unique (hdisj : ∀ v, v ∈ g₁.1 → v ∉ g₂.1) {h₁ h₂ : H.edgeFinset} {e : E' g₁ g₂}
    (p1 : IsPiece h₁ e) (p2 : IsPiece h₂ e) : h₁ = h₂ := by
  rcases p1 with m1 | ⟨hg1, w1, hw1, n1⟩ <;> rcases p2 with m2 | ⟨hg2, w2, hw2, n2⟩
  · exact Subtype.ext (Sym2.map.injective (Option.some_injective W) (m1.symm.trans m2))
  · exact absurd (m1 ▸ n2 ▸ Sym2.mem_mk_left _ _ : none ∈ h₁.1.map some) (none_not_mem_map' _)
  · exact absurd (m2 ▸ n1 ▸ Sym2.mem_mk_left _ _ : none ∈ h₂.1.map some) (none_not_mem_map' _)
  · have : w1 = w2 := by
      rcases Sym2.eq_iff.mp (n1.symm.trans n2) with ⟨-, h⟩ | ⟨h, -⟩
      · exact Option.some.inj h
      · cases h
    subst this
    rcases hg1 with rfl | rfl <;> rcases hg2 with rfl | rfl
    · rfl
    · exact (hdisj _ hw1 hw2).elim
    · exact (hdisj _ hw2 hw1).elim
    · rfl

lemma piece_same {h : H.edgeFinset} {e₁ e₂ : E' g₁ g₂} (p1 : IsPiece h e₁) (p2 : IsPiece h e₂)
    (hne : e₁ ≠ e₂) : none ∈ e₁.1 ∧ none ∈ e₂.1 := by
  rcases p1 with m1 | ⟨hg1, w1, -, n1⟩
  · rcases p2 with m2 | ⟨hg2, -, -, -⟩
    · exact (hne (Subtype.ext (m1.trans m2.symm))).elim
    · exact (not_map_g hg2 m1).elim
  · rcases p2 with m2 | ⟨-, w2, -, n2⟩
    · exact (not_map_g hg1 m2).elim
    · rw [n1, n2]; exact ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩

lemma exists_piece (e : E' g₁ g₂) : ∃ h, IsPiece h e := by
  by_cases hn : IsNew e.1
  · rcases nu_mem hn with h | h
    · exact ⟨g₁, Or.inr ⟨Or.inl rfl, _, h, nu_spec hn⟩⟩
    · exact ⟨g₂, Or.inr ⟨Or.inr rfl, _, h, nu_spec hn⟩⟩
  · exact ⟨_, Or.inl (oldE_spec hn).2.2⟩

lemma relint_arc (h : H.edgeFinset) (p : P2) :
    p ∈ (arc'' D hadj h).relativeInterior ↔
      ((h = g₁ ∨ h = g₂) ∧ p = D.vertexPlacement none) ∨
        ∃ e, IsPiece h e ∧ p ∈ (D.edgeArc e).relativeInterior := by
  unfold arc''
  split_ifs with hg
  · obtain ⟨-, -, -, hr, -⟩ := Classical.choose_spec (glue_ex D hadj h hg)
    rw [show (glued D hadj h hg).relativeInterior = _ from hr]
    have hvz : ∀ w, D.vertexPlacement none ≠ D.vertexPlacement (some w) :=
      fun w h => by cases D.vertexPlacement_injective h
    constructor
    · rintro ⟨hp, hn⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hn
      rcases hp with hp | hp <;> rw [mem_carrier_N] at hp
      · rcases hp with r | e | e
        · exact Or.inr ⟨_, Or.inr ⟨hg, _, eu_mem h, rfl⟩, r⟩
        · exact (hn.1 e).elim
        · exact Or.inl ⟨hg, e⟩
      · rcases hp with r | e | e
        · exact Or.inr ⟨_, Or.inr ⟨hg, _, ev_mem h, rfl⟩, r⟩
        · exact (hn.2 e).elim
        · exact Or.inl ⟨hg, e⟩
    · rintro (⟨-, rfl⟩ | ⟨e, he, hp⟩)
      · refine ⟨Or.inl ((mem_carrier_N D _ _).mpr (Or.inr (Or.inr rfl))), ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hvz _, hvz _⟩
      · have hn : p ∉ ({D.vertexPlacement (some (eu h)), D.vertexPlacement (some (ev h))} :
            Set P2) := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          exact ⟨fun e' => D.no_vertex_in_edge_interior _ _ (e' ▸ hp),
            fun e' => D.no_vertex_in_edge_interior _ _ (e' ▸ hp)⟩
        refine ⟨?_, hn⟩
        rcases he with m | ⟨-, w, hw, n⟩
        · exact (not_map_g hg m).elim
        · rw [e_eq h] at hw
          rcases Sym2.mem_iff.mp hw with rfl | rfl
          · left
            have : e = N _ (mem_g hg (eu_mem h)) := Subtype.ext n
            subst this
            exact (mem_carrier_iff _).mpr (Or.inl hp)
          · right
            have : e = N _ (mem_g hg (ev_mem h)) := Subtype.ext n
            subst this
            exact (mem_carrier_iff _).mpr (Or.inl hp)
  · constructor
    · intro hp; exact Or.inr ⟨_, Or.inl rfl, hp⟩
    · rintro (⟨hg', -⟩ | ⟨e, he, hp⟩)
      · exact (hg hg').elim
      · rcases he with m | ⟨hg', -⟩
        · have : e = ⟨h.1.map some, map_mem h hg⟩ := Subtype.ext m
          subst this; exact hp
        · exact (hg hg').elim


lemma seg_arc (h : H.edgeFinset) : ∀ i (hi : i + 1 < (arc'' D hadj h).vertices.length),
    ∃ e, IsPiece h e ∧
      SegOf (D.edgeArc e) (arc'' D hadj h).vertices[i] (arc'' D hadj h).vertices[i + 1] := by
  unfold arc''
  split_ifs with hg
  · intro i hi
    obtain ⟨-, -, -, -, hs⟩ := Classical.choose_spec (glue_ex D hadj h hg)
    rcases hs i hi with s | s
    · exact ⟨_, Or.inr ⟨hg, _, eu_mem h, rfl⟩, s⟩
    · exact ⟨_, Or.inr ⟨hg, _, ev_mem h, rfl⟩, s⟩
  · intro i hi
    exact ⟨_, Or.inl rfl, i, hi, Or.inl ⟨rfl, rfl⟩⟩

lemma ends_arc (h : H.edgeFinset) : ∃ u v, H.Adj u v ∧ h.1 = s(u, v) ∧
    (((arc'' D hadj h).source = D.vertexPlacement (some u) ∧
        (arc'' D hadj h).target = D.vertexPlacement (some v)) ∨
      ((arc'' D hadj h).source = D.vertexPlacement (some v) ∧
        (arc'' D hadj h).target = D.vertexPlacement (some u))) := by
  unfold arc''
  split_ifs with hg
  · obtain ⟨hs, ht, -⟩ := Classical.choose_spec (glue_ex D hadj h hg)
    exact ⟨eu h, ev h, e_adj h, e_eq h, Or.inl ⟨hs, ht⟩⟩
  · obtain ⟨a, b, -, he, hor⟩ := D.edgeArc_endpoints ⟨_, map_mem h hg⟩
    change h.1.map some = s(a, b) at he
    rw [e_eq h, Sym2.map_mk] at he
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨eu h, ev h, e_adj h, e_eq h, hor⟩
    · exact ⟨eu h, ev h, e_adj h, e_eq h, hor.symm⟩

variable (hdisj : ∀ v, v ∈ g₁.1 → v ∉ g₂.1)

include hdisj in
lemma no_shared' {h₁ h₂ : H.edgeFinset} (hne : h₁ ≠ h₂) :
    ¬ ∃ i j : ℕ, ∃ (hi : i + 1 < (arc'' D hadj h₁).vertices.length)
      (hj : j + 1 < (arc'' D hadj h₂).vertices.length), ∃ p q : P2, p ≠ q ∧
        segment ℝ p q ⊆
          segment ℝ (arc'' D hadj h₁).vertices[i] (arc'' D hadj h₁).vertices[i + 1] ∩
            segment ℝ (arc'' D hadj h₂).vertices[j] (arc'' D hadj h₂).vertices[j + 1] := by
  rintro ⟨i, j, hi, hj, p, q, hpq, hsub⟩
  obtain ⟨e₁, p1, s1⟩ := seg_arc D hadj h₁ i hi
  obtain ⟨e₂, p2, s2⟩ := seg_arc D hadj h₂ j hj
  obtain ⟨k, hk, ek⟩ := segOf_eq s1
  obtain ⟨l, hl, el⟩ := segOf_eq s2
  have hne' : e₁ ≠ e₂ := fun h => hne (piece_unique hdisj p1 (h ▸ p2))
  exact D.no_shared_nondegenerate_subarc hne' ⟨k, l, hk, hl, p, q, hpq, by rw [ek, el]; exact hsub⟩

include hdisj in
lemma piece_ne {h₁ h₂ : H.edgeFinset} {e₁ e₂ : E' g₁ g₂} (p1 : IsPiece h₁ e₁)
    (p2 : IsPiece h₂ e₂) (hne : h₁ ≠ h₂) : e₁ ≠ e₂ :=
  fun h => hne (piece_unique hdisj p1 (h ▸ p2))

include hadj in
lemma owner_ne {h₁ h₂ : H.edgeFinset} {e₁ e₂ : E' g₁ g₂} (p1 : IsPiece h₁ e₁)
    (p2 : IsPiece h₂ e₂) (hne : e₁ ≠ e₂) {p : P2} (r1 : p ∈ (D.edgeArc e₁).relativeInterior)
    (r2 : p ∈ (D.edgeArc e₂).relativeInterior) : h₁ ≠ h₂ := by
  rintro rfl
  obtain ⟨n1, n2⟩ := piece_same p1 p2 hne
  exact no_adj D hadj hne n1 n2 r1 r2

lemma z_cases {h : H.edgeFinset} (hz : D.vertexPlacement none ∈ (arc'' D hadj h).relativeInterior) :
    h = g₁ ∨ h = g₂ := by
  rcases (relint_arc D hadj h _).mp hz with ⟨hg, -⟩ | ⟨e, -, hp⟩
  · exact hg
  · exact (D.no_vertex_in_edge_interior _ _ hp).elim

lemma nz_cases {h : H.edgeFinset} {p : P2} (hp : p ∈ (arc'' D hadj h).relativeInterior)
    (hz : p ≠ D.vertexPlacement none) :
    ∃ e, IsPiece h e ∧ p ∈ (D.edgeArc e).relativeInterior := by
  rcases (relint_arc D hadj h _).mp hp with ⟨-, h'⟩ | h'
  · exact (hz h').elim
  · exact h'

/-- **Unresolution.** Gluing the four pieces at the dummy vertex back into `g₁`, `g₂` turns an
adjacent-crossing-free drawing of the resolved graph into a drawing of `H` with one extra
crossing (at the old dummy vertex). -/
def drawing (h12 : g₁ ≠ g₂) : OrdinaryPolygonalDrawing H where
  vertexPlacement w := D.vertexPlacement (some w)
  vertexPlacement_injective := fun a b h => Option.some.inj (D.vertexPlacement_injective h)
  edgeArc := arc'' D hadj
  edgeArc_endpoints := ends_arc D hadj
  crossingSet := insert (D.vertexPlacement none) D.crossingSet
  no_vertex_in_edge_interior := by
    intro w h hp
    by_cases hz : D.vertexPlacement (some w) = D.vertexPlacement none
    · cases D.vertexPlacement_injective hz
    · obtain ⟨e, -, he⟩ := nz_cases D hadj hp hz
      exact D.no_vertex_in_edge_interior _ _ he
  no_three_edge_interiors_meet := by
    intro h₁ h₂ h₃ p n12 n13 n23 r1 r2 r3
    by_cases hz : p = D.vertexPlacement none
    · subst hz
      rcases z_cases D hadj r1 with rfl | rfl <;> rcases z_cases D hadj r2 with rfl | rfl <;>
        rcases z_cases D hadj r3 with rfl | rfl <;> simp_all
    · obtain ⟨e₁, p1, q1⟩ := nz_cases D hadj r1 hz
      obtain ⟨e₂, p2, q2⟩ := nz_cases D hadj r2 hz
      obtain ⟨e₃, p3, q3⟩ := nz_cases D hadj r3 hz
      exact D.no_three_edge_interiors_meet (piece_ne hdisj p1 p2 n12) (piece_ne hdisj p1 p3 n13)
        (piece_ne hdisj p2 p3 n23) q1 q2 q3
  transverse_intersections := by
    intro h₁ h₂ p hne p1 p2
    exact PolygonalArcNoSharedSubarcTransverse _ _ (no_shared' D hadj hdisj hne) p p1 p2
  no_shared_nondegenerate_subarc := fun _ _ hne => no_shared' D hadj hdisj hne
  crossingSet_spec := by
    intro p
    constructor
    · intro hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact ⟨g₁, g₂, h12, (relint_arc D hadj g₁ _).mpr (Or.inl ⟨Or.inl rfl, rfl⟩),
          (relint_arc D hadj g₂ _).mpr (Or.inl ⟨Or.inr rfl, rfl⟩)⟩
      · obtain ⟨e₁, e₂, hne, r1, r2⟩ := (D.crossingSet_spec p).mp hp
        obtain ⟨h₁, p1⟩ := exists_piece e₁
        obtain ⟨h₂, p2⟩ := exists_piece e₂
        exact ⟨h₁, h₂, owner_ne D hadj p1 p2 hne r1 r2,
          (relint_arc D hadj h₁ _).mpr (Or.inr ⟨e₁, p1, r1⟩),
          (relint_arc D hadj h₂ _).mpr (Or.inr ⟨e₂, p2, r2⟩)⟩
    · rintro ⟨h₁, h₂, hne, r1, r2⟩
      by_cases hz : p = D.vertexPlacement none
      · exact Finset.mem_insert.mpr (Or.inl hz)
      · obtain ⟨e₁, p1, q1⟩ := nz_cases D hadj r1 hz
        obtain ⟨e₂, p2, q2⟩ := nz_cases D hadj r2 hz
        exact Finset.mem_insert_of_mem
          ((D.crossingSet_spec p).mpr ⟨e₁, e₂, piece_ne hdisj p1 p2 hne, q1, q2⟩)
  adjacentEdgeCrossingCount := _
  adjacentEdgeCrossingCount_eq := rfl

lemma drawing_card (h12 : g₁ ≠ g₂) :
    (drawing D hadj hdisj h12).crossingSet.card ≤ D.crossingSet.card + 1 :=
  Finset.card_insert_le _ _

end Glue

#print axioms drawing_card

end OMA.AlbertsonFoundations.Unresolve
