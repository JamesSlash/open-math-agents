import Albertson.Sampling
import Albertson.EulerBound
import Albertson.GoodDrawing

/-!
# k-planar drawings and the edge-peeling lemma

This file defines `edgeCrossings D g`, the crossings of a drawing `D` that lie on the edge `g`;
`IsKPlanar D k`, meaning every edge has at most `k` crossings; and the density statement
`KPlanarDensity V k c`. It then proves the generic **peeling lemma** behind the linear
crossing bounds of Pach–Radoičić–Tardos–Tóth, Ackerman and Büngener–Kaufmann.

Density bounds such as Ackerman's `4`-planar bound `m ≤ 6(n−2)` are **not** proved here.
They enter only as explicit hypotheses of type `KPlanarDensity`, never as axioms.
-/

set_option linter.unusedSectionVars false

open Finset

namespace OMA.AlbertsonFoundations.KPlanar

open OMA.AlbertsonFoundations.Sampling

variable {V : Type*} [Fintype V]

open Classical in
/-- The crossings of `D` lying in the relative interior of edge `g`. -/
noncomputable def edgeCrossings {G : SimpleGraph V} [Fintype G.edgeSet]
    (D : OrdinaryPolygonalDrawing G) (g : G.edgeFinset) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  D.crossingSet.filter fun p => p ∈ (D.edgeArc g).relativeInterior

/-- `D` is `k`-planar: every edge carries at most `k` crossings. -/
def IsKPlanar {G : SimpleGraph V} [Fintype G.edgeSet] (D : OrdinaryPolygonalDrawing G)
    (k : ℕ) : Prop :=
  ∀ g, (edgeCrossings D g).card ≤ k

/-- Two distinct edges share at most one interior point (no lenses). Together with
`adjacentEdgeCrossingCount = 0` this says the drawing is *good*. -/
def LensFree {G : SimpleGraph V} [Fintype G.edgeSet] (D : OrdinaryPolygonalDrawing G) : Prop :=
  ∀ e f : G.edgeFinset, e ≠ f → ∀ x y : EuclideanSpace ℝ (Fin 2),
    x ∈ (D.edgeArc e).relativeInterior → x ∈ (D.edgeArc f).relativeInterior →
    y ∈ (D.edgeArc e).relativeInterior → y ∈ (D.edgeArc f).relativeInterior → x = y

/-- Edge density for `k`-planar graphs on the vertex type `V`: any graph with a `k`-planar
good drawing (adjacent edges do not cross, two edges cross at most once) has `m ≤ c(n−2)` when `n ≥ 3`. (Optimal drawings
can be taken without adjacent crossings, by Pegden's `NoAdjacentMinimalDrawing`, so this is
all that peeling needs.) -/
def KPlanarDensity (V : Type*) [Fintype V] (k : ℕ) (c : ℝ) : Prop :=
  ∀ (G : SimpleGraph V) [Fintype G.edgeSet] (D : OrdinaryPolygonalDrawing G),
    D.adjacentEdgeCrossingCount = 0 → LensFree D → IsKPlanar D k → 3 ≤ Fintype.card V →
      (G.edgeFinset.card : ℝ) ≤ c * ((Fintype.card V : ℝ) - 2)

open Classical in
/-- Deleting an edge `g` from a drawing removes at least the crossings on `g`. -/
lemma delete_heavy (G : SimpleGraph V) [Fintype G.edgeSet] (D : OrdinaryPolygonalDrawing G)
    (g : G.edgeFinset) :
    CrossingNumber (G.deleteEdges (({g.1} : Finset (Sym2 V)) : Set (Sym2 V))) + (edgeCrossings D g).card ≤
        D.crossingSet.card ∧
      (G.deleteEdges (({g.1} : Finset (Sym2 V)) : Set (Sym2 V))).edgeFinset.card + 1 = G.edgeFinset.card := by
  classical
  obtain ⟨D', hD', hm⟩ := OrdinaryPolygonalDrawingDeleteEdges G D {g.1}
  have hsub : D'.crossingSet ⊆ D.crossingSet \ edgeCrossings D g := by
    intro p hp
    rw [hD', mem_filter] at hp
    obtain ⟨hp, e₁, e₂, hne, h1, h2, i1, i2⟩ := hp
    refine mem_sdiff.mpr ⟨hp, fun hg => ?_⟩
    have hg' : p ∈ (D.edgeArc g).relativeInterior := by
      unfold edgeCrossings at hg; exact (mem_filter.mp hg).2
    have n1 : e₁ ≠ g := fun h => h1 (by rw [h]; exact mem_singleton_self _)
    have n2 : e₂ ≠ g := fun h => h2 (by rw [h]; exact mem_singleton_self _)
    exact D.no_three_edge_interiors_meet hne n1 n2 i1 i2 hg'
  have hEC : edgeCrossings D g ⊆ D.crossingSet := by
    unfold edgeCrossings; exact filter_subset _ _
  have hcard := card_le_card hsub
  rw [card_sdiff_of_subset hEC] at hcard
  have hle := card_le_card hEC
  constructor
  · have h0 : CrossingNumber (G.deleteEdges (({g.1} : Finset (Sym2 V)) : Set (Sym2 V))) ≤ D'.crossingSet.card := by
      convert crossingNumber_le_card D'
    omega
  · have hg : ({g.1} ∩ G.edgeFinset : Finset (Sym2 V)).card = 1 := by
      rw [inter_eq_left.mpr (singleton_subset_iff.mpr g.2), card_singleton]
    have hpos : 1 ≤ G.edgeFinset.card := card_pos.mpr ⟨g.1, g.2⟩
    have : (G.deleteEdges (({g.1} : Finset (Sym2 V)) : Set (Sym2 V))).edgeFinset.card = G.edgeFinset.card - 1 := by
      rw [hg] at hm; convert hm
    omega

/-- **Peeling lemma.** Suppose every graph on `V` satisfies `a·m − b(n−2) ≤ cr`, that
`k`-planar graphs on `V` satisfy `m ≤ c(n−2)`, and that `a ≤ k+1`. Then every graph on `V`
satisfies `cr ≥ (k+1)m − ((k+1−a)c + b)(n−2)`. Repeatedly delete an edge with at least `k+1`
crossings from an optimal drawing. -/
theorem peel (k : ℕ) (a b c : ℝ) (hak : a ≤ k + 1) (hn : 3 ≤ Fintype.card V)
    (hbase : ∀ (H : SimpleGraph V) [Fintype H.edgeSet],
      a * H.edgeFinset.card - b * ((Fintype.card V : ℝ) - 2) ≤ CrossingNumber H)
    (hdens : KPlanarDensity V k c) (G : SimpleGraph V) [Fintype G.edgeSet] :
    ((k : ℝ) + 1) * G.edgeFinset.card - (((k : ℝ) + 1 - a) * c + b) * ((Fintype.card V : ℝ) - 2) ≤
      CrossingNumber G := by
  classical
  suffices h : ∀ N (G : SimpleGraph V) [Fintype G.edgeSet], G.edgeFinset.card = N →
      ((k : ℝ) + 1) * N - (((k : ℝ) + 1 - a) * c + b) * ((Fintype.card V : ℝ) - 2) ≤
        CrossingNumber G from h _ G rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro G _ hN
  obtain ⟨D, hD, hadj⟩ := NoAdjacentMinimalDrawing G
  by_cases hk : IsKPlanar D k
  · have hm := hdens G D hadj
      (fun _ _ hef _ _ a b c d => GoodDrawing.lens_free D hD hef a b c d) hk hn
    have hb := hbase G
    rw [hN] at hm hb
    have h0 : 0 ≤ (k : ℝ) + 1 - a := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hm h0]
  · unfold IsKPlanar at hk
    push Not at hk
    obtain ⟨g, hg⟩ := hk
    obtain ⟨h1, h2⟩ := delete_heavy G D g
    have hlt : (G.deleteEdges (({g.1} : Finset (Sym2 V)) : Set (Sym2 V))).edgeFinset.card < N := by omega
    have hih := ih _ hlt (G.deleteEdges (({g.1} : Finset (Sym2 V)) : Set (Sym2 V))) rfl
    have hN' : ((G.deleteEdges (({g.1} : Finset (Sym2 V)) : Set (Sym2 V))).edgeFinset.card : ℝ) = N - 1 := by
      have : (G.deleteEdges (({g.1} : Finset (Sym2 V)) : Set (Sym2 V))).edgeFinset.card = N - 1 := by omega
      rw [this, Nat.cast_sub (by omega)]; simp
    rw [hN'] at hih
    have h3 : ((CrossingNumber (G.deleteEdges (({g.1} : Finset (Sym2 V)) : Set (Sym2 V))) : ℕ) : ℝ) + (k + 1) ≤
        CrossingNumber G := by
      rw [← hD]; exact_mod_cast (by omega : _ ≤ D.crossingSet.card)
    linarith

/-- **Büngener–Kaufmann Theorem 4(b)** from its two inputs, BK Theorem 4(a) and Ackerman's
`4`-planar density `m ≤ 6(n−2)`, both taken as explicit hypotheses:
`cr(G) ≥ 5m − (203/9)(n−2)`. -/
theorem bk4b_of (hn : 3 ≤ Fintype.card V)
    (h4a : ∀ (H : SimpleGraph V) [Fintype H.edgeSet],
      (37 / 9 : ℝ) * H.edgeFinset.card - 155 / 9 * ((Fintype.card V : ℝ) - 2) ≤ CrossingNumber H)
    (hack : KPlanarDensity V 4 6) (G : SimpleGraph V) [Fintype G.edgeSet] :
    (5 : ℝ) * G.edgeFinset.card - 203 / 9 * ((Fintype.card V : ℝ) - 2) ≤ CrossingNumber G := by
  have := peel 4 (37 / 9) (155 / 9) 6 (by norm_num) hn h4a hack G
  convert this using 2 <;> norm_num

/-- The PRTT/Ackerman chain from densities alone, using `c_0 = 3`, `c_1 = 4`, `c_2 = 5`,
`c_3 = 5.5`, `c_4 = 6` (all hypotheses): `cr ≥ 5m − (47/2)(n−2)`. This is the
Ackerman-style bound `5m − 139/6 (n−2)` up to the constant; BK's sharper `203/9` needs 4(a). -/
theorem chain_of (hn : 3 ≤ Fintype.card V) (h0 : KPlanarDensity V 0 3) (h1 : KPlanarDensity V 1 4)
    (h2 : KPlanarDensity V 2 5) (h3 : KPlanarDensity V 3 (11 / 2)) (h4 : KPlanarDensity V 4 6)
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    (5 : ℝ) * G.edgeFinset.card - 47 / 2 * ((Fintype.card V : ℝ) - 2) ≤ CrossingNumber G := by
  have b0 : ∀ (H : SimpleGraph V) [Fintype H.edgeSet],
      (0 : ℝ) * H.edgeFinset.card - 0 * ((Fintype.card V : ℝ) - 2) ≤ CrossingNumber H := by
    intro H _; simp
  have s0 := fun H [Fintype H.edgeSet] => peel 0 0 0 3 (by norm_num) hn b0 h0 H
  have s1 := fun H [Fintype H.edgeSet] => peel 1 1 3 4 (by norm_num) hn
    (fun H _ => by have := s0 H; push_cast at this; linarith) h1 H
  have s2 := fun H [Fintype H.edgeSet] => peel 2 2 7 5 (by norm_num) hn
    (fun H _ => by have := s1 H; push_cast at this; linarith) h2 H
  have s3 := fun H [Fintype H.edgeSet] => peel 3 3 12 (11 / 2) (by norm_num) hn
    (fun H _ => by have := s2 H; push_cast at this; linarith) h3 H
  have s4 := peel 4 4 (35 / 2) 6 (by norm_num) hn
    (fun H _ => by have := s3 H; push_cast at this; linarith) h4 G
  push_cast at s4; linarith

lemma crossingSet_empty_of_zero {G : SimpleGraph V} [Fintype G.edgeSet]
    (D : OrdinaryPolygonalDrawing G) (h : IsKPlanar D 0) : D.crossingSet = ∅ := by
  classical
  rw [eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨e₁, -, -, h1, -⟩ := (D.crossingSet_spec p).mp hp
  have := h e₁
  rw [Nat.le_zero, card_eq_zero, eq_empty_iff_forall_notMem] at this
  exact this p (by unfold edgeCrossings; exact mem_filter.mpr ⟨hp, h1⟩)

/-- **0-planar density** (proved): a graph with a crossing-free drawing has `m ≤ 3(n−2)`.
This is Pegden's connected bound `ConnectedPlanarEdgeBound` applied component by component. -/
theorem density0 : KPlanarDensity V 0 3 := by
  classical
  intro G _ D _ _ hD hn
  have hD0 := crossingSet_empty_of_zero D hD
  have hcomp : ∀ c : G.ConnectedComponent,
      (G.induce c.supp).edgeFinset.card ≤ budget (Fintype.card c.supp) := by
    intro c
    unfold budget
    split_ifs with hbig
    · have hconn : (G.induce c.supp).Connected := by
        simpa [SimpleGraph.ConnectedComponent.toSimpleGraph] using
          (SimpleGraph.ConnectedComponent.connected_toSimpleGraph c)
      obtain ⟨DX, -, -, hX, -⟩ := InducedSubdrawingBridge G D c.supp
      refine ConnectedPlanarEdgeBound (G.induce c.supp) hconn hbig ⟨DX, ?_⟩
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨e₁, e₂, hne, -, -, h1, h2⟩ := (hX p).mp hp
      have : p ∈ D.crossingSet := (D.crossingSet_spec p).mpr ⟨e₁, e₂, hne, h1, h2⟩
      rw [hD0] at this; exact notMem_empty _ this
    · exact SimpleGraph.card_edgeFinset_le_card_choose_two
  have h := edge_card_le_sum_components G _ hcomp
  have hn' := hn
  rw [card_eq_sum_components G] at hn'
  have h2 := h.trans (sum_budget_le _ hn')
  rw [← card_eq_sum_components G] at h2
  have : (G.edgeFinset.card : ℝ) ≤ ((3 * Fintype.card V - 6 : ℕ) : ℝ) := by exact_mod_cast h2
  rw [Nat.cast_sub (by omega)] at this
  push_cast at this
  linarith

/-- With the proved `0`-planar density, the first peeling step gives `cr ≥ m − 3(n−2)`
with no hypotheses. -/
theorem cr_ge_m_sub (hn : 3 ≤ Fintype.card V) (G : SimpleGraph V) [Fintype G.edgeSet] :
    (G.edgeFinset.card : ℝ) - 3 * ((Fintype.card V : ℝ) - 2) ≤ CrossingNumber G := by
  have := peel 0 0 0 3 (by norm_num) hn (fun H _ => by simp) density0 G
  push_cast at this; linarith

/-- `chain_of` with the `0`-planar input discharged by `density0`. -/
theorem chain_of' (hn : 3 ≤ Fintype.card V) (h1 : KPlanarDensity V 1 4)
    (h2 : KPlanarDensity V 2 5) (h3 : KPlanarDensity V 3 (11 / 2)) (h4 : KPlanarDensity V 4 6)
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    (5 : ℝ) * G.edgeFinset.card - 47 / 2 * ((Fintype.card V : ℝ) - 2) ≤ CrossingNumber G :=
  chain_of hn density0 h1 h2 h3 h4 G

/-- Lens-freeness in terms of per-edge crossing sets. -/
theorem lens_free_card {G : SimpleGraph V} [Fintype G.edgeSet] (D : OrdinaryPolygonalDrawing G)
    (hmin : D.crossingSet.card = CrossingNumber G) {e f : G.edgeFinset} (hef : e ≠ f) :
    (edgeCrossings D e ∩ edgeCrossings D f).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [edgeCrossings, Finset.mem_inter, Finset.mem_filter] at ha hb
  exact GoodDrawing.lens_free D hmin hef ha.1.2 ha.2.2 hb.1.2 hb.2.2

/-- **Good-drawing normalisation.** Every graph has a crossing-minimal drawing in which adjacent
edges do not cross and any two edges cross at most once. -/
theorem exists_good_minimal (G : SimpleGraph V) [Fintype G.edgeSet] :
    ∃ D : OrdinaryPolygonalDrawing G, D.crossingSet.card = CrossingNumber G ∧
      D.adjacentEdgeCrossingCount = 0 ∧
      ∀ e f : G.edgeFinset, e ≠ f →
        (edgeCrossings D e ∩ edgeCrossings D f).card ≤ 1 := by
  obtain ⟨D, hD, -⟩ := NoAdjacentMinimalDrawing G
  exact ⟨D, hD, GoodDrawing.minimal_no_adj D hD, fun e f hef => lens_free_card D hD hef⟩

end OMA.AlbertsonFoundations.KPlanar

#print axioms OMA.AlbertsonFoundations.KPlanar.peel
#print axioms OMA.AlbertsonFoundations.KPlanar.bk4b_of
#print axioms OMA.AlbertsonFoundations.KPlanar.chain_of
#print axioms OMA.AlbertsonFoundations.KPlanar.density0
#print axioms OMA.AlbertsonFoundations.KPlanar.cr_ge_m_sub
#print axioms OMA.AlbertsonFoundations.KPlanar.chain_of'
#print axioms OMA.AlbertsonFoundations.KPlanar.exists_good_minimal
