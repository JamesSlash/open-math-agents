import Albertson.PlanarBridge

/-!
# The Euler-type lower bound `cr(G) ≥ |E| − 3|V| + 6`

For the corrected crossing number of the Albertson statement:

* `planar_edge_bound`: a finite simple graph with `n ≥ 3` vertices and a crossing-free drawing
  has at most `3n − 6` edges (no connectivity assumption);
* `edge_card_le_crossingCount_add`: for every drawing `D`, `|E| ≤ crossingCount D + (3n − 6)`
  (delete one edge from every crossing);
* `crossingNumber_ge_euler`: `|E| − (3n − 6) ≤ cr(G)` when `n ≥ 3`.

The component decomposition `edge_card_le_sum_components` adapts
`SimpleGraphComponentEdgeSumBound` from Wesley Pegden's `crossing-consequences`
(https://github.com/wpegden/crossing-consequences, Apache-2.0) to arbitrary per-component weights.
-/

namespace OMA.AlbertsonFoundations

open Set OMA.S_opg_crossing_numbers_and_coloring OMA.AlbertsonRegression
open Classical

variable {V : Type*}

/-! ## Summing edges over connected components -/

/-- Adapted from `SimpleGraphComponentEdgeSumBound` (crossing-consequences, W. Pegden). -/
theorem edge_card_le_sum_components [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : G.ConnectedComponent → ℕ)
    (hcomp : ∀ c : G.ConnectedComponent, (G.induce c.supp).edgeFinset.card ≤ w c) :
    G.edgeFinset.card ≤ ∑ c, w c := by
  let edgeComp : Sym2 V → G.ConnectedComponent := fun e =>
    G.connectedComponentMk e.out.1
  have edge_mem_comp :
      ∀ e : G.edgeFinset, e.1 ∈ (edgeComp e.1).supp.toFinset.sym2 := by
    intro e
    rw [Finset.mem_sym2_iff]
    intro v hv
    have hout : e.1 = s(e.1.out.1, e.1.out.2) := by
      rw [Sym2.mk, e.1.out_eq]
    have hadj : G.Adj e.1.out.1 e.1.out.2 := by
      have he_mem : s(e.1.out.1, e.1.out.2) ∈ G.edgeSet := by
        rw [← hout]
        exact SimpleGraph.mem_edgeFinset.mp e.2
      exact (SimpleGraph.mem_edgeSet (G := G)).mp he_mem
    have hv_cases : v = e.1.out.1 ∨ v = e.1.out.2 := by
      rw [hout] at hv
      simpa using hv
    rcases hv_cases with rfl | rfl
    · exact Set.mem_toFinset.mpr (show e.1.out.1 ∈ (edgeComp e.1).supp from rfl)
    · exact Set.mem_toFinset.mpr
        (((edgeComp e.1).mem_supp_congr_adj hadj).mp
          (show e.1.out.1 ∈ (edgeComp e.1).supp from rfl))
  have edge_card_fiber :
      G.edgeFinset.card =
        ∑ c : G.ConnectedComponent,
          (G.edgeFinset.filter (fun e => edgeComp e = c)).card := by
    simpa [edgeComp] using
      (Finset.card_eq_sum_card_fiberwise (f := edgeComp) (s := G.edgeFinset)
        (t := (Finset.univ : Finset G.ConnectedComponent))
        (by intro e he; exact Finset.mem_univ (edgeComp e)))
  have fiber_subset :
      ∀ c : G.ConnectedComponent,
        (G.edgeFinset.filter (fun e => edgeComp e = c)).card ≤
          (G.edgeFinset ∩ c.supp.toFinset.sym2).card := by
    intro c
    apply Finset.card_le_card
    intro e he
    rw [Finset.mem_filter] at he
    rw [Finset.mem_inter]
    exact ⟨he.1, by simpa [he.2] using edge_mem_comp ⟨e, he.1⟩⟩
  have inter_card_eq :
      ∀ c : G.ConnectedComponent,
        (G.edgeFinset ∩ c.supp.toFinset.sym2).card =
          (G.induce c.supp).edgeFinset.card := by
    intro c
    have hmap :
        (G.induce c.supp).edgeFinset.map (Function.Embedding.subtype (· ∈ c.supp)).sym2Map
          = G.edgeFinset ∩ c.supp.toFinset.sym2 := by
      aesop (add simp [Finset.ext_iff, Sym2.exists, Sym2.forall, SimpleGraph.adj_comm])
    have hcard := congrArg Finset.card hmap
    simpa using hcard.symm
  calc
    G.edgeFinset.card
        = ∑ c : G.ConnectedComponent,
            (G.edgeFinset.filter (fun e => edgeComp e = c)).card := edge_card_fiber
    _ ≤ ∑ c : G.ConnectedComponent, (G.edgeFinset ∩ c.supp.toFinset.sym2).card := by
      exact Finset.sum_le_sum (fun c _ => fiber_subset c)
    _ = ∑ c : G.ConnectedComponent, (G.induce c.supp).edgeFinset.card := by
      simp [inter_card_eq]
    _ ≤ ∑ c : G.ConnectedComponent, w c := Finset.sum_le_sum (fun c _ => hcomp c)

/-- The vertex count is the sum of the component sizes (from the same Pegden lemma). -/
theorem card_eq_sum_components [Fintype V] (G : SimpleGraph V) :
    Fintype.card V = ∑ c : G.ConnectedComponent, Fintype.card c.supp := by
  have hvertex :
      (Finset.univ : Finset V) =
        (Finset.univ : Finset G.ConnectedComponent).biUnion (fun c => c.supp.toFinset) := by
    ext v
    simp
  have hpair :
      Set.PairwiseDisjoint (↑(Finset.univ : Finset G.ConnectedComponent))
        (fun c : G.ConnectedComponent => c.supp.toFinset) := by
    intro c _ d _ hcd
    exact Set.disjoint_toFinset.mpr
      (SimpleGraph.pairwise_disjoint_supp_connectedComponent G hcd)
  calc
    Fintype.card V = (Finset.univ : Finset V).card := by simp
    _ = ((Finset.univ : Finset G.ConnectedComponent).biUnion
          (fun c => c.supp.toFinset)).card := by rw [hvertex]
    _ = ∑ c : G.ConnectedComponent, (c.supp.toFinset).card := by
      rw [Finset.card_biUnion hpair]
    _ = ∑ c : G.ConnectedComponent, Fintype.card c.supp := by simp

/-! ## The planar edge bound without connectivity -/

/-- The per-component edge budget. -/
def budget (k : ℕ) : ℕ := if 3 ≤ k then 3 * k - 6 else k.choose 2

lemma budget_le (k : ℕ) : budget k ≤ 3 * k := by
  unfold budget
  split_ifs with h
  · omega
  · interval_cases k <;> simp

lemma two_budget_le_of_small {k : ℕ} (hk : ¬ 3 ≤ k) : 2 * budget k ≤ k := by
  unfold budget
  rw [if_neg hk]
  interval_cases k <;> simp

lemma sum_budget_le {ι : Type*} [Fintype ι] (n : ι → ℕ) (hN : 3 ≤ ∑ i, n i) :
    ∑ i, budget (n i) ≤ 3 * (∑ i, n i) - 6 := by
  by_cases hbig : ∃ i, 3 ≤ n i
  · obtain ⟨i, hi⟩ := hbig
    have h1 := Finset.add_sum_erase Finset.univ (fun j => budget (n j)) (Finset.mem_univ i)
    have h2 := Finset.add_sum_erase Finset.univ n (Finset.mem_univ i)
    have h3 : ∑ j ∈ Finset.univ.erase i, budget (n j) ≤ ∑ j ∈ Finset.univ.erase i, 3 * n j :=
      Finset.sum_le_sum fun j _ => budget_le (n j)
    rw [← Finset.mul_sum] at h3
    have h4 : budget (n i) = 3 * n i - 6 := by simp [budget, hi]
    omega
  · push Not at hbig
    have h : ∑ i, 2 * budget (n i) ≤ ∑ i, n i :=
      Finset.sum_le_sum fun i _ => two_budget_le_of_small (by have := hbig i; omega)
    rw [← Finset.mul_sum] at h
    omega

/-- **Planar edge bound.** A finite simple graph with `n ≥ 3` vertices and a crossing-free
drawing has at most `3n − 6` edges. -/
theorem planar_edge_bound [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (hn : 3 ≤ Fintype.card V) (D : Drawing G) (hD : crossingCount D = 0) :
    G.edgeFinset.card ≤ 3 * Fintype.card V - 6 := by
  have hcomp : ∀ c : G.ConnectedComponent,
      (G.induce c.supp).edgeFinset.card ≤ budget (Fintype.card c.supp) := by
    intro c
    let φ := (SimpleGraph.Embedding.induce (G := G) c.supp).toHom
    have hφ : Function.Injective φ := (SimpleGraph.Embedding.induce (G := G) c.supp).injective
    let D' := pullbackDrawing φ hφ D
    have hD' : crossingCount D' = 0 :=
      le_antisymm (hD ▸ crossingCount_pullback_le φ hφ D) bot_le
    unfold budget
    split_ifs with hbig
    · have hconn : (G.induce c.supp).Connected := by
        simpa [SimpleGraph.ConnectedComponent.toSimpleGraph] using
          (SimpleGraph.ConnectedComponent.connected_toSimpleGraph c)
      exact edge_bound_of_crossingCount_eq_zero (G.induce c.supp) hconn hbig D' hD'
    · exact SimpleGraph.card_edgeFinset_le_card_choose_two
  have h := edge_card_le_sum_components G _ hcomp
  rw [card_eq_sum_components G] at hn ⊢
  exact h.trans (sum_budget_le _ hn)

/-! ## Deleting one edge per crossing -/

lemma mem_crossings_of_pullback {W : Type*} {H : SimpleGraph W} {G : SimpleGraph V}
    (φ : H →g G) (hφ : Function.Injective φ) (D : Drawing G)
    {c : Sym2 H.edgeSet × (ℝ × ℝ)} (hc : c ∈ crossings (pullbackDrawing φ hφ D)) :
    (Sym2.map (edgeMap φ) c.1, c.2) ∈ crossings D := by
  obtain ⟨hd, hp⟩ := hc
  refine ⟨?_, ?_⟩
  · intro h'
    exact hd ((Sym2.isDiag_map (edgeMap_injective φ hφ)).1 h')
  · intro e he
    obtain ⟨e', he', rfl⟩ := Sym2.mem_map.1 he
    exact hp e' he'

/-- **Edge deletion.** For every drawing, `|E| ≤ crossingCount D + (3n − 6)` when `n ≥ 3`. -/
theorem edge_card_le_crossingCount_add [Fintype V] (G : SimpleGraph V)
    (hn : 3 ≤ Fintype.card V) (D : Drawing G) :
    (G.edgeSet.ncard : ℕ∞) ≤ crossingCount D + (3 * Fintype.card V - 6 : ℕ) := by
  have hfin := crossings_finite D
  set S := hfin.toFinset with hS
  let pick : Sym2 G.edgeSet × (ℝ × ℝ) → G.edgeSet := fun c => (Quot.out c.1).1
  let X : Finset (Sym2 V) := (S.image pick).image Subtype.val
  let H : SimpleGraph V := G.deleteEdges (X : Set (Sym2 V))
  let φ : H →g G := ⟨id, fun h => (G.deleteEdges_le _) h⟩
  have hφ : Function.Injective φ := Function.injective_id
  let D' := pullbackDrawing φ hφ D
  have hD' : crossingCount D' = 0 := by
    unfold crossingCount
    rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
    intro c hc
    have hc' := mem_crossings_of_pullback φ hφ D hc
    have hmemS : (Sym2.map (edgeMap φ) c.1, c.2) ∈ S := hfin.mem_toFinset.mpr hc'
    have hpick_mem : pick (Sym2.map (edgeMap φ) c.1, c.2) ∈ Sym2.map (edgeMap φ) c.1 := by
      have := Sym2.mem_mk_left (Quot.out (Sym2.map (edgeMap φ) c.1)).1
        (Quot.out (Sym2.map (edgeMap φ) c.1)).2
      rw [show s((Quot.out (Sym2.map (edgeMap φ) c.1)).1,
          (Quot.out (Sym2.map (edgeMap φ) c.1)).2) = Sym2.map (edgeMap φ) c.1 from
          Quot.out_eq _] at this
      exact this
    obtain ⟨e, -, he⟩ := Sym2.mem_map.mp hpick_mem
    have hX : (pick (Sym2.map (edgeMap φ) c.1, c.2)).1 ∈ X :=
      Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hmemS)
    have heval : (edgeMap φ e).1 = e.1 := by simp [edgeMap, φ]
    rw [← he, heval] at hX
    have heH := e.2
    simp only [H, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff] at heH
    exact heH.2 (by exact_mod_cast hX)
  have hHbound := planar_edge_bound H hn D' hD'
  have hHcard : H.edgeFinset.card = H.edgeSet.ncard := (Set.ncard_eq_toFinset_card' _).symm
  have hsub : G.edgeSet ⊆ H.edgeSet ∪ (X : Set (Sym2 V)) := by
    intro e he
    by_cases heX : e ∈ (X : Set (Sym2 V))
    · exact Or.inr heX
    · left
      simp only [H, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff]
      exact ⟨he, heX⟩
  have hGle : G.edgeSet.ncard ≤ H.edgeSet.ncard + X.card := by
    calc G.edgeSet.ncard ≤ (H.edgeSet ∪ (X : Set (Sym2 V))).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ H.edgeSet.ncard + (X : Set (Sym2 V)).ncard := Set.ncard_union_le _ _
      _ = H.edgeSet.ncard + X.card := by rw [Set.ncard_coe_finset]
  have hXS : X.card ≤ S.card :=
    Finset.card_image_le.trans Finset.card_image_le
  have hcount : crossingCount D = (S.card : ℕ∞) := by
    unfold crossingCount
    rw [hS, hfin.encard_eq_coe_toFinset_card]
  rw [hcount]
  have : G.edgeSet.ncard ≤ S.card + (3 * Fintype.card V - 6) := by omega
  exact_mod_cast this

/-- **Euler-type crossing bound.** `cr(G) ≥ |E| − (3n − 6)` for every finite simple graph with
`n ≥ 3` vertices. -/
theorem crossingNumber_ge_euler [Fintype V] (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V) :
    ((G.edgeSet.ncard - (3 * Fintype.card V - 6) : ℕ) : ℕ∞) ≤ crossingNumber G := by
  obtain ⟨D, hD⟩ := crossingNumber_attained G
  rw [← hD]
  have h := edge_card_le_crossingCount_add G hn D
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (crossingCount_lt_top D).ne
  rw [← hk] at h ⊢
  have h' : G.edgeSet.ncard ≤ k + (3 * Fintype.card V - 6) := by exact_mod_cast h
  exact_mod_cast (by omega : G.edgeSet.ncard - (3 * Fintype.card V - 6) ≤ k)

end OMA.AlbertsonFoundations

#print axioms OMA.AlbertsonFoundations.planar_edge_bound
#print axioms OMA.AlbertsonFoundations.edge_card_le_crossingCount_add
#print axioms OMA.AlbertsonFoundations.crossingNumber_ge_euler
