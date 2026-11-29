import Tablet.OrdinaryPolygonalDrawing
import Tablet.PolygonalArcReverse
import Tablet.PolygonalArcVertexMemCarrier
import Tablet.PolygonalArcFromEndpointGluedPieces
import Tablet.PolygonalArcEndpointGluedSegmentCertificates
import Tablet.PolygonalArcEndpointGluedVerticesBasic
import Tablet.PolygonalArcEndpointGluedSegmentOccurrence

/-!
# Smoothing a subdivision

If `G'` is a subdivision of `G` (every edge of `G` replaced by a path whose inner vertices
are new and private to it), then an ordinary polygonal drawing of `G'` in which two edges
of the same path never cross gives an ordinary polygonal drawing of `G` with at most as
many crossings: the polygonal arcs along each path are glued (Pegden's
`PolygonalArcFromEndpointGluedPieces`).
-/

open Classical

noncomputable section

namespace OMA.AlbertsonFoundations

abbrev P2 := EuclideanSpace ℝ (Fin 2)

/-! ## Polygonal arcs -/

namespace PA

lemma first (Γ : PolygonalArc) (h : 0 < Γ.vertices.length) : Γ.vertices[0] = Γ.source := by
  have hhead := Γ.source_eq_head
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h] at hhead
  exact Option.some.inj hhead

lemma last (Γ : PolygonalArc) (h : Γ.vertices.length - 1 < Γ.vertices.length) :
    Γ.vertices[Γ.vertices.length - 1] = Γ.target := by
  have hlast := Γ.target_eq_last
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem h] at hlast
  exact Option.some.inj hlast

lemma source_mem (Γ : PolygonalArc) : Γ.source ∈ Γ.carrier := by
  have h0 : 0 < Γ.vertices.length := by have := Γ.length_ge_two; omega
  apply PolygonalArcVertexMemCarrier
  rw [← first Γ h0]; exact List.getElem_mem _

lemma target_mem (Γ : PolygonalArc) : Γ.target ∈ Γ.carrier := by
  have h0 : Γ.vertices.length - 1 < Γ.vertices.length := by have := Γ.length_ge_two; omega
  apply PolygonalArcVertexMemCarrier
  rw [← last Γ h0]; exact List.getElem_mem _

lemma source_ne_target (Γ : PolygonalArc) : Γ.source ≠ Γ.target := by
  have h2 := Γ.length_ge_two
  have h0 : 0 < Γ.vertices.length := by omega
  have h1 : Γ.vertices.length - 1 < Γ.vertices.length := by omega
  rw [← first Γ h0, ← last Γ h1]
  intro h
  have := (List.Nodup.getElem_inj_iff Γ.simple_vertices).mp h
  omega

lemma mem_carrier_iff (Γ : PolygonalArc) {p : P2} :
    p ∈ Γ.carrier ↔ p ∈ Γ.relativeInterior ∨ p = Γ.source ∨ p = Γ.target := by
  rw [Γ.relativeInterior_eq]
  constructor
  · intro hp
    by_cases h : p = Γ.source ∨ p = Γ.target
    · exact Or.inr h
    · exact Or.inl ⟨hp, h⟩
  · rintro (⟨hp, -⟩ | rfl | rfl)
    · exact hp
    · exact source_mem Γ
    · exact target_mem Γ

lemma not_mem_relint_source (Γ : PolygonalArc) : Γ.source ∉ Γ.relativeInterior := by
  rw [Γ.relativeInterior_eq]; exact fun h => h.2 (Or.inl rfl)

lemma not_mem_relint_target (Γ : PolygonalArc) : Γ.target ∉ Γ.relativeInterior := by
  rw [Γ.relativeInterior_eq]; exact fun h => h.2 (Or.inr rfl)

/-- `Γ` has a segment with ends `a`, `b` (in some order). -/
def SegOf (Γ : PolygonalArc) (a b : P2) : Prop :=
  ∃ i, ∃ hi : i + 1 < Γ.vertices.length,
    (Γ.vertices[i] = a ∧ Γ.vertices[i + 1] = b) ∨ (Γ.vertices[i] = b ∧ Γ.vertices[i + 1] = a)

lemma segOf_reverse {Γ : PolygonalArc} {a b : P2} (h : SegOf Γ a b) :
    SegOf (PolygonalArcReverse Γ) a b := by
  obtain ⟨i, hi, hab⟩ := h
  have hlen : (PolygonalArcReverse Γ).vertices = Γ.vertices.reverse := rfl
  refine ⟨Γ.vertices.length - 2 - i, by simp [hlen]; omega, ?_⟩
  have e1 : (PolygonalArcReverse Γ).vertices[Γ.vertices.length - 2 - i]'(by simp [hlen]; omega) =
      Γ.vertices[i + 1] := by
    simp only [hlen, List.getElem_reverse]
    congr 1; omega
  have e2 : (PolygonalArcReverse Γ).vertices[Γ.vertices.length - 2 - i + 1]'(by
      simp [hlen]; omega) = Γ.vertices[i] := by
    simp only [hlen, List.getElem_reverse]
    congr 1; omega
  rw [e1, e2]
  rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right; exact ⟨h2, h1⟩
  · left; exact ⟨h2, h1⟩

lemma segOf_of_reverse {Γ : PolygonalArc} {a b : P2} (h : SegOf (PolygonalArcReverse Γ) a b) :
    SegOf Γ a b := by
  obtain ⟨i, hi, hab⟩ := h
  have hlen : (PolygonalArcReverse Γ).vertices = Γ.vertices.reverse := rfl
  have hi' : i + 1 < Γ.vertices.length := by simpa [hlen] using hi
  refine ⟨Γ.vertices.length - 2 - i, by omega, ?_⟩
  have e1 : (PolygonalArcReverse Γ).vertices[i] = Γ.vertices[Γ.vertices.length - 2 - i + 1] := by
    simp only [hlen, List.getElem_reverse]
    congr 1; omega
  have e2 : (PolygonalArcReverse Γ).vertices[i + 1] = Γ.vertices[Γ.vertices.length - 2 - i] := by
    simp only [hlen, List.getElem_reverse]
    congr 1; omega
  rw [e1, e2] at hab
  rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right; exact ⟨h2, h1⟩
  · left; exact ⟨h2, h1⟩

end PA

/-! ## Subdivisions -/

variable {V V' : Type*} [Fintype V] [Fintype V'] {G : SimpleGraph V} {G' : SimpleGraph V'}
  [Fintype G.edgeSet] [Fintype G'.edgeSet]

/-- A chosen orientation of an edge. -/
def eu (e : G.edgeFinset) : V := (Quot.out e.1).1
def ev (e : G.edgeFinset) : V := (Quot.out e.1).2

lemma e_eq (e : G.edgeFinset) : e.1 = s(eu e, ev e) := (Quot.out_eq e.1).symm

lemma e_adj (e : G.edgeFinset) : G.Adj (eu e) (ev e) := by
  have h := SimpleGraph.mem_edgeFinset.mp e.2
  rw [e_eq] at h
  exact h

/-- `G'` is a subdivision of `G`. -/
structure Subdivision (G : SimpleGraph V) [Fintype G.edgeSet] (G' : SimpleGraph V') where
  ι : V → V'
  ι_inj : Function.Injective ι
  path : G.edgeFinset → List V'
  two_le : ∀ e, 2 ≤ (path e).length
  path_first : ∀ e (h : 0 < (path e).length), (path e)[0] = ι (eu e)
  path_last : ∀ e (h : (path e).length - 1 < (path e).length),
    (path e)[(path e).length - 1] = ι (ev e)
  nodup : ∀ e, (path e).Nodup
  adj : ∀ e k (hk : k + 1 < (path e).length), G'.Adj (path e)[k] (path e)[k + 1]
  inner_not_ι : ∀ e k (hk : k + 1 < (path e).length), 0 < k → (path e)[k] ∉ Set.range ι
  inner_private : ∀ e f, e ≠ f → ∀ k (hk : k + 1 < (path e).length), 0 < k →
    (path e)[k] ∉ path f

namespace Subdivision

variable (S : Subdivision G G')

/-- The `k`-th edge of the path of `e`. -/
def pe (e : G.edgeFinset) (k : ℕ) (hk : k + 1 < (S.path e).length) : G'.edgeFinset :=
  ⟨s((S.path e)[k], (S.path e)[k + 1]), SimpleGraph.mem_edgeFinset.mpr (S.adj e k hk)⟩

/-- Indices of two path edges sharing a vertex. -/
lemma common_vertex {e : G.edgeFinset} {k l : ℕ} (hk : k + 1 < (S.path e).length)
    (hl : l + 1 < (S.path e).length) (hkl : k < l) {w : V'}
    (hwk : w ∈ (S.pe e k hk).1) (hwl : w ∈ (S.pe e l hl).1) :
    l = k + 1 ∧ w = (S.path e)[l] := by
  have nd := S.nodup e
  have inj : ∀ {i j : ℕ} (hi : i < (S.path e).length) (hj : j < (S.path e).length),
      (S.path e)[i] = (S.path e)[j] → i = j := fun hi hj h =>
    (List.Nodup.getElem_inj_iff nd).mp h
  simp only [pe, Sym2.mem_iff] at hwk hwl
  rcases hwk with rfl | rfl <;> rcases hwl with h | h
  · exact absurd (inj (by omega) (by omega) h) (by omega)
  · exact absurd (inj (by omega) (by omega) h) (by omega)
  · have := inj (by omega) (by omega) h
    exact ⟨by omega, h⟩
  · exact absurd (inj (by omega) (by omega) h) (by omega)

end Subdivision

/-! ## Ordinary drawings: ends of arcs -/

section Ends

variable (D : OrdinaryPolygonalDrawing G')

lemma arc_ends (g : G'.edgeFinset) {x y : V'} (hg : g.1 = s(x, y)) :
    ((D.edgeArc g).source = D.vertexPlacement x ∧ (D.edgeArc g).target = D.vertexPlacement y) ∨
    ((D.edgeArc g).source = D.vertexPlacement y ∧ (D.edgeArc g).target = D.vertexPlacement x) := by
  obtain ⟨u, v, -, huv, h⟩ := D.edgeArc_endpoints g
  rw [hg] at huv
  rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact h.symm

lemma endpoint_mem (g : G'.edgeFinset) {p : P2}
    (hp : p = (D.edgeArc g).source ∨ p = (D.edgeArc g).target) :
    ∃ w, w ∈ g.1 ∧ p = D.vertexPlacement w := by
  obtain ⟨u, v, -, huv, h⟩ := D.edgeArc_endpoints g
  have hu : u ∈ g.1 := huv ▸ Sym2.mem_mk_left u v
  have hv : v ∈ g.1 := huv ▸ Sym2.mem_mk_right u v
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hp with rfl | rfl
  · exact ⟨u, hu, h1⟩
  · exact ⟨v, hv, h2⟩
  · exact ⟨v, hv, h1⟩
  · exact ⟨u, hu, h2⟩

/-- Two arcs meet in common interior points or at the image of a common vertex. -/
lemma carrier_meet (g h : G'.edgeFinset) {p : P2} (hpg : p ∈ (D.edgeArc g).carrier)
    (hph : p ∈ (D.edgeArc h).carrier) :
    (p ∈ (D.edgeArc g).relativeInterior ∧ p ∈ (D.edgeArc h).relativeInterior) ∨
      ∃ w, w ∈ g.1 ∧ w ∈ h.1 ∧ p = D.vertexPlacement w := by
  rw [PA.mem_carrier_iff] at hpg hph
  rcases hpg with hg | hg
  · rcases hph with hh | hh
    · exact Or.inl ⟨hg, hh⟩
    · obtain ⟨w, -, rfl⟩ := endpoint_mem D h hh
      exact absurd hg (D.no_vertex_in_edge_interior w g)
  · obtain ⟨w, hw, rfl⟩ := endpoint_mem D g hg
    rcases hph with hh | hh
    · exact absurd hh (D.no_vertex_in_edge_interior w h)
    · obtain ⟨w', hw', hww⟩ := endpoint_mem D h hh
      have := D.vertexPlacement_injective hww
      subst this
      exact Or.inr ⟨w, hw, hw', rfl⟩

end Ends

/-! ## Pieces along a path -/

namespace Subdivision

variable (S : Subdivision G G') (D : OrdinaryPolygonalDrawing G')

/-- The arc of the `k`-th path edge, oriented along the path. -/
def piece (e : G.edgeFinset) (k : ℕ) (hk : k + 1 < (S.path e).length) : PolygonalArc :=
  if (D.edgeArc (S.pe e k hk)).source = D.vertexPlacement (S.path e)[k] then
    D.edgeArc (S.pe e k hk)
  else PolygonalArcReverse (D.edgeArc (S.pe e k hk))

variable {S D}

lemma piece_carrier (e : G.edgeFinset) (k : ℕ) (hk : k + 1 < (S.path e).length) :
    (S.piece D e k hk).carrier = (D.edgeArc (S.pe e k hk)).carrier := by
  unfold piece; split_ifs <;> rfl

lemma piece_relint (e : G.edgeFinset) (k : ℕ) (hk : k + 1 < (S.path e).length) :
    (S.piece D e k hk).relativeInterior = (D.edgeArc (S.pe e k hk)).relativeInterior := by
  unfold piece; split_ifs <;> rfl

lemma piece_ends (e : G.edgeFinset) (k : ℕ) (hk : k + 1 < (S.path e).length) :
    (S.piece D e k hk).source = D.vertexPlacement (S.path e)[k] ∧
      (S.piece D e k hk).target = D.vertexPlacement (S.path e)[k + 1] := by
  have hne : D.vertexPlacement (S.path e)[k] ≠ D.vertexPlacement (S.path e)[k + 1] := by
    intro h
    have := (List.Nodup.getElem_inj_iff (S.nodup e)).mp (D.vertexPlacement_injective h)
    omega
  unfold piece
  rcases arc_ends D (S.pe e k hk) (x := (S.path e)[k]) (y := (S.path e)[k + 1]) rfl with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_pos h1]; exact ⟨h1, h2⟩
  · rw [if_neg (by rw [h1]; exact fun h => hne h.symm)]
    exact ⟨h2, h1⟩

lemma piece_segOf {e : G.edgeFinset} {k : ℕ} {hk : k + 1 < (S.path e).length} {a b : P2} :
    PA.SegOf (S.piece D e k hk) a b ↔ PA.SegOf (D.edgeArc (S.pe e k hk)) a b := by
  unfold piece
  split_ifs
  · rfl
  · exact ⟨PA.segOf_of_reverse, PA.segOf_reverse⟩

variable (S D)

/-- The pieces along the path of `e`. -/
def pieces (e : G.edgeFinset) : List PolygonalArc :=
  List.ofFn (fun k : Fin ((S.path e).length - 1) =>
    S.piece D e k (by have := k.2; omega))

variable {S D}

lemma pieces_length (e : G.edgeFinset) : (S.pieces D e).length = (S.path e).length - 1 := by
  simp [pieces]

lemma pieces_get (e : G.edgeFinset) (n : ℕ) (hn : n < (S.pieces D e).length) :
    (S.pieces D e)[n] = S.piece D e n (by rw [pieces_length] at hn; omega) := by
  simp [pieces]

lemma mem_pieces {e : G.edgeFinset} {Γ : PolygonalArc} (h : Γ ∈ S.pieces D e) :
    ∃ k, ∃ hk : k + 1 < (S.path e).length, Γ = S.piece D e k hk := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem h
  rw [pieces_get]
  exact ⟨n, _, rfl⟩

/-- Two edges of one path do not cross. -/
def NoSelfCross (S : Subdivision G G') (D : OrdinaryPolygonalDrawing G') : Prop :=
  ∀ e k l (hk : k + 1 < (S.path e).length) (hl : l + 1 < (S.path e).length), k ≠ l →
    ∀ p, p ∈ (D.edgeArc (S.pe e k hk)).relativeInterior →
      p ∉ (D.edgeArc (S.pe e l hl)).relativeInterior

lemma pieces_meet (hS : NoSelfCross S D) {e : G.edgeFinset} {k l : ℕ}
    (hk : k + 1 < (S.path e).length) (hl : l + 1 < (S.path e).length) (hkl : k < l) {p : P2}
    (hpk : p ∈ (S.piece D e k hk).carrier) (hpl : p ∈ (S.piece D e l hl).carrier) :
    l = k + 1 ∧ p = D.vertexPlacement (S.path e)[l] := by
  rw [piece_carrier] at hpk hpl
  rcases carrier_meet D _ _ hpk hpl with ⟨h1, h2⟩ | ⟨w, hwk, hwl, rfl⟩
  · exact absurd h2 (hS e k l hk hl (by omega) p h1)
  · obtain ⟨h1, h2⟩ := S.common_vertex hk hl hkl hwk hwl
    exact ⟨h1, by rw [h2]⟩

/-- The glued arc of an edge. -/
lemma exists_glued (hS : NoSelfCross S D) (e : G.edgeFinset) :
    ∃ Γ : PolygonalArc,
      Γ.vertices = PolygonalArcEndpointGluedVertices (S.pieces D e) ∧
        Γ.source = D.vertexPlacement (S.ι (eu e)) ∧
          Γ.target = D.vertexPlacement (S.ι (ev e)) ∧
            Γ.carrier =
              {p | ∃ piece : PolygonalArc, piece ∈ S.pieces D e ∧ p ∈ piece.carrier} ∧
              Γ.relativeInterior =
                {p | ∃ piece : PolygonalArc, piece ∈ S.pieces D e ∧ p ∈ piece.carrier} \
                  ({D.vertexPlacement (S.ι (eu e)), D.vertexPlacement (S.ι (ev e))} : Set P2) ∧
                (∀ piece, piece ∈ S.pieces D e →
                  piece.relativeInterior ⊆ Γ.relativeInterior) ∧
                  (∀ piece, piece ∈ S.pieces D e →
                    ∀ m (hm : m + 1 < piece.vertices.length),
                      ∃ i : ℕ, ∃ hi : i + 1 < Γ.vertices.length,
                        ((Γ.vertices[i] = piece.vertices[m] ∧
                            Γ.vertices[i + 1] = piece.vertices[m + 1]) ∨
                          (Γ.vertices[i] = piece.vertices[m + 1] ∧
                            Γ.vertices[i + 1] = piece.vertices[m]))) ∧
                    (∀ i (hi : i + 1 < Γ.vertices.length),
                      ∃ piece : PolygonalArc, piece ∈ S.pieces D e ∧
                        ∃ m : ℕ, ∃ hm : m + 1 < piece.vertices.length,
                          ((Γ.vertices[i] = piece.vertices[m] ∧
                              Γ.vertices[i + 1] = piece.vertices[m + 1]) ∨
                            (Γ.vertices[i] = piece.vertices[m + 1] ∧
                              Γ.vertices[i + 1] = piece.vertices[m]))) := by
  have hlen2 := S.two_le e
  have hplen := pieces_length (S := S) (D := D) e
  have hattach : ∀ n (hn : n + 1 < (S.pieces D e).length),
      ((S.pieces D e)[n]).target = ((S.pieces D e)[n + 1]).source := by
    intro n hn
    rw [pieces_get, pieces_get, (piece_ends e n _).2, (piece_ends e (n + 1) _).1]
  have hsucc : ∀ n (hn : n + 1 < (S.pieces D e).length),
      ((S.pieces D e)[n]).carrier ∩ ((S.pieces D e)[n + 1]).carrier ⊆
        ({((S.pieces D e)[n]).target} : Set P2) := by
    intro n hn p ⟨h1, h2⟩
    rw [pieces_get] at h1 h2 ⊢
    obtain ⟨-, hp⟩ := pieces_meet hS _ _ (by omega) h1 h2
    rw [(piece_ends e n _).2, hp]
    rfl
  have hnon : ∀ k l (hk : k < (S.pieces D e).length) (hl : l < (S.pieces D e).length),
      k + 1 < l ∨ l + 1 < k →
        Disjoint ((S.pieces D e)[k]).carrier ((S.pieces D e)[l]).carrier := by
    intro k l hk hl hkl
    rw [Set.disjoint_left]
    intro p h1 h2
    rw [pieces_get] at h1 h2
    rcases hkl with hkl | hkl
    · have := (pieces_meet hS _ _ (by omega) h1 h2).1; omega
    · have := (pieces_meet hS _ _ (by omega) h2 h1).1; omega
  obtain ⟨cert1, cert2⟩ :=
    PolygonalArcEndpointGluedSegmentCertificates (S.pieces D e) hattach hsucc hnon
  have hne : S.pieces D e ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_nil] at this
    omega
  have h0 : 0 < (S.path e).length := by omega
  have hL : (S.path e).length - 1 < (S.path e).length := by omega
  refine PolygonalArcFromEndpointGluedPieces (S.pieces D e) _ _ hne ?_ ?_ hattach ?_ cert1 cert2 ?_
  · intro Γ hΓ
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hΓ
    rw [← Option.some.inj hΓ, pieces_get, (piece_ends e 0 _).1]
    congr 1
    exact S.path_first e h0
  · intro Γ hΓ
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hΓ
    rw [← Option.some.inj hΓ, pieces_get, (piece_ends e _ _).2]
    congr 1
    rw [← S.path_last e hL]
    congr 1
    omega
  · intro i hi
    obtain ⟨k, hk, m, hm, -, h1, h2⟩ :=
      PolygonalArcEndpointGluedSegmentOccurrence (S.pieces D e) hattach i hi
    rw [h1, h2]
    intro h
    have := (List.Nodup.getElem_inj_iff (S.pieces D e)[k].simple_vertices).mp h
    omega
  · intro Γ hΓ
    obtain ⟨k, hk, rfl⟩ := mem_pieces hΓ
    rw [Set.disjoint_left, piece_relint]
    rintro p hp (rfl | rfl)
    · exact D.no_vertex_in_edge_interior _ _ hp
    · exact D.no_vertex_in_edge_interior _ _ hp

lemma nonpar {a b c d a' b' c' d' : P2} (hab : (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a))
    (hcd : (c' = c ∧ d' = d) ∨ (c' = d ∧ d' = c)) (h : ¬ ∃ t : ℝ, d - c = t • (b - a)) :
    ¬ ∃ t : ℝ, d' - c' = t • (b' - a') := by
  rintro ⟨t, ht⟩
  apply h
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨t, ht⟩
  · refine ⟨-t, ?_⟩
    rw [neg_smul, ← ht, neg_sub]
  · refine ⟨-t, ?_⟩
    rw [ht, neg_smul, ← smul_neg, neg_sub]
  · refine ⟨t, ?_⟩
    rw [← neg_sub, ht, ← smul_neg, neg_sub]

section Main

variable (hS : NoSelfCross S D)
include hS

/-- The glued arc of `e`. -/
def glued (e : G.edgeFinset) : PolygonalArc := Classical.choose (exists_glued hS e)

lemma glued_source (e : G.edgeFinset) :
    (glued hS e).source = D.vertexPlacement (S.ι (eu e)) := (Classical.choose_spec (exists_glued hS e)).2.1

lemma glued_target (e : G.edgeFinset) :
    (glued hS e).target = D.vertexPlacement (S.ι (ev e)) := (Classical.choose_spec (exists_glued hS e)).2.2.1

lemma pieces_get' (e : G.edgeFinset) (k : ℕ) (hk : k + 1 < (S.path e).length) :
    S.piece D e k hk ∈ S.pieces D e := by
  have hn : k < (S.pieces D e).length := by rw [pieces_length]; omega
  have := List.getElem_mem hn
  rwa [pieces_get] at this

/-- A point of the interior of a glued arc. -/
lemma mem_relint_cases {e : G.edgeFinset} {p : P2} (hp : p ∈ (glued hS e).relativeInterior) :
    (∃ k, ∃ hk : k + 1 < (S.path e).length, p ∈ (D.edgeArc (S.pe e k hk)).relativeInterior) ∨
      ∃ k, ∃ hk : k + 1 < (S.path e).length, 0 < k ∧ p = D.vertexPlacement (S.path e)[k] := by
  unfold glued at hp
  rw [(Classical.choose_spec (exists_glued hS e)).2.2.2.2.1] at hp
  obtain ⟨⟨Γ, hΓ, hpΓ⟩, hends⟩ := hp
  obtain ⟨k, hk, rfl⟩ := mem_pieces hΓ
  have h0 : 0 < (S.path e).length := by omega
  rcases (PA.mem_carrier_iff _).mp hpΓ with h | h | h
  · left; rw [piece_relint] at h; exact ⟨k, hk, h⟩
  · rw [(piece_ends e k hk).1] at h
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exfalso; apply hends; left; rw [h]; congr 1; exact S.path_first e h0
    · right; exact ⟨k, hk, hk0, h⟩
  · rw [(piece_ends e k hk).2] at h
    by_cases hlast : k + 1 + 1 < (S.path e).length
    · right; exact ⟨k + 1, hlast, by omega, h⟩
    · exfalso; apply hends; right
      rw [h, ← S.path_last e (by omega)]
      congr 2
      omega

lemma inner_vertex_not_relint_other {e f : G.edgeFinset} (hef : e ≠ f) {k : ℕ}
    (hk : k + 1 < (S.path e).length) (hk0 : 0 < k)
    (hp : D.vertexPlacement (S.path e)[k] ∈ (glued hS f).relativeInterior) : False := by
  rcases mem_relint_cases hS hp with ⟨l, hl, h⟩ | ⟨l, hl, hl0, h⟩
  · exact D.no_vertex_in_edge_interior _ _ h
  · have h' := D.vertexPlacement_injective h
    apply S.inner_private e f hef k hk hk0
    rw [h']
    exact List.getElem_mem _

lemma relint_pair {e f : G.edgeFinset} (hef : e ≠ f) {p : P2}
    (hpe : p ∈ (glued hS e).relativeInterior) (hpf : p ∈ (glued hS f).relativeInterior) :
    ∃ k, ∃ hk : k + 1 < (S.path e).length,
      p ∈ (D.edgeArc (S.pe e k hk)).relativeInterior ∧
      ∃ l, ∃ hl : l + 1 < (S.path f).length, p ∈ (D.edgeArc (S.pe f l hl)).relativeInterior := by
  rcases mem_relint_cases hS hpe with ⟨k, hk, hk'⟩ | ⟨k, hk, hk0, rfl⟩
  · rcases mem_relint_cases hS hpf with ⟨l, hl, hl'⟩ | ⟨l, hl, hl0, h⟩
    · exact ⟨k, hk, hk', l, hl, hl'⟩
    · rw [h] at hpe
      exact (inner_vertex_not_relint_other hS hef.symm hl hl0 hpe).elim
  · exact (inner_vertex_not_relint_other hS hef hk hk0 hpf).elim

omit hS in
lemma pe_ne {e f : G.edgeFinset} (hef : e ≠ f) {k l : ℕ} (hk : k + 1 < (S.path e).length)
    (hl : l + 1 < (S.path f).length) : S.pe e k hk ≠ S.pe f l hl := by
  intro h
  have hs : s((S.path e)[k], (S.path e)[k + 1]) = s((S.path f)[l], (S.path f)[l + 1]) :=
    congrArg Subtype.val h
  have memf : ∀ x, x ∈ s((S.path e)[k], (S.path e)[k + 1]) → x ∈ S.path f := by
    intro x hx
    rw [hs] at hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> exact List.getElem_mem _
  have meme : ∀ x, x ∈ s((S.path f)[l], (S.path f)[l + 1]) → x ∈ S.path e := by
    intro x hx
    rw [← hs] at hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> exact List.getElem_mem _
  have hk0 : k = 0 := by
    by_contra h0
    exact S.inner_private e f hef k hk (by omega) (memf _ (Sym2.mem_mk_left _ _))
  have hl0 : l = 0 := by
    by_contra h0
    exact S.inner_private f e (Ne.symm hef) l hl (by omega) (meme _ (Sym2.mem_mk_left _ _))
  subst hk0; subst hl0
  have hle : (S.path e).length = 2 := by
    by_contra h2
    have := S.two_le e
    exact S.inner_private e f hef 1 (by omega) (by omega) (memf _ (Sym2.mem_mk_right _ _))
  have hlf : (S.path f).length = 2 := by
    by_contra h2
    have := S.two_le f
    exact S.inner_private f e (Ne.symm hef) 1 (by omega) (by omega) (meme _ (Sym2.mem_mk_right _ _))
  have e0 := S.path_first e (by omega)
  have e1 := S.path_last e (by omega)
  have f0 := S.path_first f (by omega)
  have f1 := S.path_last f (by omega)
  simp only [hle, hlf] at e1 f1
  rw [e0, e1, f0, f1] at hs
  apply hef
  apply Subtype.ext
  rw [e_eq e, e_eq f]
  rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [S.ι_inj h1, S.ι_inj h2]
  · rw [S.ι_inj h1, S.ι_inj h2, Sym2.eq_swap]

/-- Segments of a path arc are segments of the glued arc. -/
lemma segOf_glued {e : G.edgeFinset} {k : ℕ} {hk : k + 1 < (S.path e).length} {a b : P2}
    (h : PA.SegOf (D.edgeArc (S.pe e k hk)) a b) : PA.SegOf (glued hS e) a b := by
  rw [← piece_segOf] at h
  obtain ⟨m, hm, hab⟩ := h
  obtain ⟨i, hi, hi'⟩ := (Classical.choose_spec (exists_glued hS e)).2.2.2.2.2.2.1 _ (pieces_get' hS e k hk) m hm
  refine ⟨i, hi, ?_⟩
  rcases hi' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hab with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · left; exact ⟨h1.trans h3, h2.trans h4⟩
  · right; exact ⟨h1.trans h3, h2.trans h4⟩
  · right; exact ⟨h1.trans h4, h2.trans h3⟩
  · left; exact ⟨h1.trans h4, h2.trans h3⟩

/-- Segments of the glued arc come from path arcs. -/
lemma segOf_of_glued {e : G.edgeFinset} {i : ℕ} (hi : i + 1 < (glued hS e).vertices.length) :
    ∃ k, ∃ hk : k + 1 < (S.path e).length,
      PA.SegOf (D.edgeArc (S.pe e k hk)) (glued hS e).vertices[i] (glued hS e).vertices[i + 1] := by
  obtain ⟨Γ, hΓ, m, hm, h⟩ := (Classical.choose_spec (exists_glued hS e)).2.2.2.2.2.2.2 i hi
  obtain ⟨k, hk, rfl⟩ := mem_pieces hΓ
  refine ⟨k, hk, piece_segOf.mp ⟨m, hm, ?_⟩⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact ⟨h1.symm, h2.symm⟩
  · right; exact ⟨h2.symm, h1.symm⟩

/-- **Smoothing.** An ordinary drawing of a subdivision without self-crossing paths gives an
ordinary drawing of the original graph with at most as many crossings. -/
theorem smoothing : ∃ DG : OrdinaryPolygonalDrawing G, DG.crossingSet.card ≤ D.crossingSet.card := by
  let P : P2 → Prop := fun p => ∃ e₁ e₂ : G.edgeFinset, e₁ ≠ e₂ ∧
    p ∈ (glued hS e₁).relativeInterior ∧ p ∈ (glued hS e₂).relativeInterior
  have hcross : ∀ p, P p → p ∈ D.crossingSet := by
    rintro p ⟨e₁, e₂, h12, h1, h2⟩
    obtain ⟨k, hk, hk', l, hl, hl'⟩ := relint_pair hS h12 h1 h2
    exact (D.crossingSet_spec p).mpr ⟨_, _, pe_ne h12 hk hl, hk', hl'⟩
  refine ⟨{
    vertexPlacement := fun v => D.vertexPlacement (S.ι v)
    vertexPlacement_injective := fun a b h => S.ι_inj (D.vertexPlacement_injective h)
    edgeArc := glued hS
    edgeArc_endpoints := fun e =>
      ⟨eu e, ev e, e_adj e, e_eq e, Or.inl ⟨glued_source hS e, glued_target hS e⟩⟩
    crossingSet := D.crossingSet.filter P
    no_vertex_in_edge_interior := ?_
    no_three_edge_interiors_meet := ?_
    transverse_intersections := ?_
    no_shared_nondegenerate_subarc := ?_
    crossingSet_spec := ?_
    adjacentEdgeCrossingCount := _
    adjacentEdgeCrossingCount_eq := rfl }, Finset.card_filter_le _ _⟩
  · intro v e hv
    rcases mem_relint_cases hS hv with ⟨k, hk, h⟩ | ⟨k, hk, hk0, h⟩
    · exact D.no_vertex_in_edge_interior _ _ h
    · exact S.inner_not_ι e k hk hk0 ⟨v, D.vertexPlacement_injective h⟩
  · intro e₁ e₂ e₃ p h12 h13 h23 h1 h2 h3
    obtain ⟨k, hk, hk', l, hl, hl'⟩ := relint_pair hS h12 h1 h2
    obtain ⟨-, -, -, m, hm, hm'⟩ := relint_pair hS h13 h1 h3
    exact D.no_three_edge_interiors_meet (pe_ne h12 hk hl) (pe_ne h13 hk hm)
      (pe_ne h23 hl hm) hk' hl' hm'
  · intro e₁ e₂ p h12 h1 h2
    obtain ⟨k, hk, hk', l, hl, hl'⟩ := relint_pair hS h12 h1 h2
    obtain ⟨i, j, hi, hj, hpi, hpj, hnp⟩ := D.transverse_intersections (pe_ne h12 hk hl) hk' hl'
    obtain ⟨i', hi', hab⟩ := segOf_glued hS (k := k) (hk := hk) ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩
    obtain ⟨j', hj', hcd⟩ := segOf_glued hS (k := l) (hk := hl) ⟨j, hj, Or.inl ⟨rfl, rfl⟩⟩
    refine ⟨i', j', hi', hj', ?_, ?_, nonpar hab hcd hnp⟩
    · rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hpi
      · rw [h1, h2, segment_symm]; exact hpi
    · rcases hcd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hpj
      · rw [h1, h2, segment_symm]; exact hpj
  · rintro e₁ e₂ h12 ⟨i, j, hi, hj, p, q, hpq, hsub⟩
    obtain ⟨k, hk, i₀, hi₀, hab⟩ := segOf_of_glued hS hi
    obtain ⟨l, hl, j₀, hj₀, hcd⟩ := segOf_of_glued hS hj
    apply D.no_shared_nondegenerate_subarc (pe_ne h12 hk hl)
    refine ⟨i₀, j₀, hi₀, hj₀, p, q, hpq, ?_⟩
    intro x hx
    obtain ⟨hx1, hx2⟩ := hsub hx
    constructor
    · rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hx1
      · rw [h1, h2, segment_symm]; exact hx1
    · rcases hcd with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hx2
      · rw [h1, h2, segment_symm]; exact hx2
  · intro p
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hcross p h, h⟩⟩

end Main

end Subdivision

end OMA.AlbertsonFoundations
