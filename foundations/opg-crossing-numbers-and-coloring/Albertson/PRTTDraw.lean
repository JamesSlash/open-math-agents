import Albertson.PRTT
import Albertson.MapDensity

/-!
# PRTT's linear crossing bound for drawings

`cr(G) ≥ 7/3 m − 25/3 (n − 2)` (Pach–Radoičić–Tardos–Tóth, DCG 2006, Theorem 2) from the map
bound `PMap.cross3`: clean connected `3`-plane case via the planarization, components, then
peeling edges with at least four crossings from an optimal good drawing.
-/

set_option linter.unusedSectionVars false

open Finset Classical

universe u

namespace OMA.AlbertsonFoundations.Maps

open PieceTrack KPlanar Discharge2 PlanarizeGood

theorem cross_conn {V : Type u} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (D : OrdinaryPolygonalDrawing G) (hcl : Clean.Clean D) (hg : Good D) (hk : IsKPlanar D 3)
    (hc : G.Connected) (hn : 3 ≤ Fintype.card V) :
    7 / 3 * (G.edgeFinset.card : ℝ) - 25 / 3 * ((Fintype.card V : ℝ) - 2) ≤ D.crossingSet.card := by
  obtain ⟨S, hS, hW, -⟩ := planarize_track hg
  have hD0 : S.DH.crossingSet.card = 0 := by rw [hS]; rfl
  obtain ⟨P⟩ : Nonempty (PlaneFaceData.{u, u} S.H S.DH) := PlaneFaceDataExists S.H S.DH hD0
  have hconn := S.conn hc
  have hW3 : 3 ≤ Fintype.card S.W := by rw [hW]; omega
  have hm : 0 < S.H.edgeFinset.card := by
    obtain ⟨a, b, hab⟩ : ∃ a b : S.W, a ≠ b := by
      by_contra h; push Not at h
      have : Fintype.card S.W ≤ 1 := Fintype.card_le_one_iff.mpr h
      omega
    obtain ⟨p⟩ := hconn.preconnected a b
    cases p with
    | nil => exact absurd rfl hab
    | cons h _ => exact card_pos.mpr ⟨s(a, _), by simpa using h⟩
  have hx := PMap.cross3 (toPMap S P) (toPMap_euler S P hD0 hconn hW3 hm)
    (toPMap_faces3 S P hconn hW3) (toPMap_local S P hcl hg hk) (toPMap_noParX S P)
  have hR : (univ.filter (toPMap S P).real).card = Fintype.card V := by
    have hmap : (univ.filter fun w : S.W => w ∈ Set.range S.ι) = univ.map S.ι := by
      ext w; simp
    convert (show (univ.filter fun w : S.W => w ∈ Set.range S.ι).card = Fintype.card V by
      rw [hmap, card_map, card_univ]) using 2
  have hEc : Fintype.card (toPMap S P).E = G.edgeFinset.card := by
    show Fintype.card G.edgeFinset = _
    convert Fintype.card_coe G.edgeFinset
  have hWc : Fintype.card (toPMap S P).W = Fintype.card V + D.crossingSet.card := hW
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (toPMap S P).W))
    (toPMap S P).real
  rw [card_univ, hWc, hR] at hsplit
  have e0 : (toPMap S P).nE = G.edgeFinset.card := by unfold PMap.nE; rw [hEc]
  have e1 : (toPMap S P).nR = Fintype.card V := by
    unfold PMap.nR; norm_cast; convert hR using 2; ext; simp
  have e2 : (toPMap S P).nX = D.crossingSet.card := by
    unfold PMap.nX; norm_cast
    have := Nat.add_left_cancel hsplit
    convert this using 2; ext; simp
  have hq : 7 * (G.edgeFinset.card : ℚ) - 25 * ((Fintype.card V : ℚ) - 2) ≤
      3 * (D.crossingSet.card : ℚ) := by
    rw [e0, e1, e2] at hx; exact hx
  have hx' : (7 * (G.edgeFinset.card : ℝ) - 25 * ((Fintype.card V : ℝ) - 2)) ≤
      3 * (D.crossingSet.card : ℝ) := by exact_mod_cast hq
  linarith

/-- Component `cc` of a good `3`-plane drawing: its induced subdrawing obeys the bound. -/
lemma cross_comp {V : Type u} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (D : OrdinaryPolygonalDrawing G) (hadj : D.adjacentEdgeCrossingCount = 0) (hlens : LensFree D)
    (h2 : IsKPlanar D 3) (cc : G.ConnectedComponent) (DX : OrdinaryPolygonalDrawing (G.induce cc.supp))
    (hed : ∀ ed : (G.induce cc.supp).edgeFinset, ∃ eG : G.edgeFinset,
      eG.1 = Sym2.map (Subtype.val : cc.supp → V) ed.1 ∧ (∀ v : V, v ∈ eG.1 → v ∈ cc.supp) ∧
        DX.edgeArc ed = D.edgeArc eG)
    (hX : ∀ p, p ∈ DX.crossingSet ↔ ∃ e₁ e₂ : G.edgeFinset, e₁ ≠ e₂ ∧
      (∀ v : V, v ∈ e₁.1 → v ∈ cc.supp) ∧ (∀ v : V, v ∈ e₂.1 → v ∈ cc.supp) ∧
        p ∈ (D.edgeArc e₁).relativeInterior ∧ p ∈ (D.edgeArc e₂).relativeInterior)
    (hadjX : D.adjacentEdgeCrossingCount = 0 → ∀ ⦃p : EuclideanSpace ℝ (Fin 2)⦄ ⦃e₁ e₂ : G.edgeFinset⦄,
      e₁ ≠ e₂ → p ∈ (D.edgeArc e₁).relativeInterior → p ∈ (D.edgeArc e₂).relativeInterior →
        ¬ ∃ v : V, v ∈ e₁.1 ∧ v ∈ e₂.1)
    (hbig : 3 ≤ Fintype.card cc.supp) :
    7 / 3 * ((G.induce cc.supp).edgeFinset.card : ℝ) - 25 / 3 * ((Fintype.card cc.supp : ℝ) - 2) ≤
      DX.crossingSet.card := by
  have hconnc : (G.induce cc.supp).Connected := by
    simpa [SimpleGraph.ConnectedComponent.toSimpleGraph] using
      (SimpleGraph.ConnectedComponent.connected_toSimpleGraph cc)
  have hXD : ∀ p, p ∈ DX.crossingSet → p ∈ D.crossingSet := by
    intro p hp
    obtain ⟨e₁, e₂, hne, -, -, q1, q2⟩ := (hX p).mp hp
    exact (D.crossingSet_spec p).mpr ⟨e₁, e₂, hne, q1, q2⟩
  have hk : IsKPlanar DX 3 := by
    intro ed
    obtain ⟨eG, -, -, harc⟩ := hed ed
    refine le_trans (card_le_card ?_) (h2 eG)
    intro p hp
    unfold edgeCrossings at hp ⊢
    rw [mem_filter] at hp ⊢
    exact ⟨hXD p hp.1, harc ▸ hp.2⟩
  have hne' : ∀ e₁ e₂ : (G.induce cc.supp).edgeFinset, e₁ ≠ e₂ →
      (hed e₁).choose ≠ (hed e₂).choose := by
    intro e₁ e₂ hne h
    apply hne; apply Subtype.ext
    apply Sym2.map.injective Subtype.val_injective
    rw [← (hed e₁).choose_spec.1, ← (hed e₂).choose_spec.1, h]
  have hadj' : DX.adjacentEdgeCrossingCount = 0 := by
    apply Density1.adj_zero_of
    intro p hp e₁ e₂ hne v hv1 hv2 p1 p2
    obtain ⟨hf₁, -, ha1⟩ := (hed e₁).choose_spec
    obtain ⟨hf₂, -, ha2⟩ := (hed e₂).choose_spec
    rw [ha1] at p1; rw [ha2] at p2
    refine hadjX hadj (hne' e₁ e₂ hne) p1 p2 ⟨v.1, ?_, ?_⟩
    · rw [hf₁]; exact Sym2.mem_map.mpr ⟨v, hv1, rfl⟩
    · rw [hf₂]; exact Sym2.mem_map.mpr ⟨v, hv2, rfl⟩
  have hlensX : ∀ e f : (G.induce cc.supp).edgeFinset, e ≠ f →
      ∀ x y : EuclideanSpace ℝ (Fin 2),
      x ∈ (DX.edgeArc e).relativeInterior → x ∈ (DX.edgeArc f).relativeInterior →
      y ∈ (DX.edgeArc e).relativeInterior → y ∈ (DX.edgeArc f).relativeInterior → x = y := by
    intro e f hef x y hx1 hx2 hy1 hy2
    have ha1 := (hed e).choose_spec.2.2
    have ha2 := (hed f).choose_spec.2.2
    rw [ha1] at hx1 hy1; rw [ha2] at hx2 hy2
    exact hlens _ _ (hne' e f hef) x y hx1 hx2 hy1 hy2
  obtain ⟨D', hcl', hg', hk', hle⟩ := Clean.clean_of DX ⟨hadj', hlensX⟩ hk
  have := cross_conn D' hcl' hg' hk' hconnc hbig
  have hle' : (D'.crossingSet.card : ℝ) ≤ DX.crossingSet.card := by exact_mod_cast hle
  linarith

lemma sym2_nonempty {V : Type*} (e : Sym2 V) : ∃ v, v ∈ e :=
  Sym2.ind (fun a b => ⟨a, Sym2.mem_mk_left a b⟩) e

/-- PRTT for good `3`-plane drawings (any number of components). -/
theorem cross_good {V : Type u} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (D : OrdinaryPolygonalDrawing G) (hadj : D.adjacentEdgeCrossingCount = 0) (hlens : LensFree D)
    (h2 : IsKPlanar D 3) (hn : 3 ≤ Fintype.card V) :
    7 / 3 * (G.edgeFinset.card : ℝ) - 25 / 3 * ((Fintype.card V : ℝ) - 2) ≤ D.crossingSet.card := by
  have br := fun cc : G.ConnectedComponent => InducedSubdrawingBridge G D cc.supp
  choose DX _hvp hed hX hadjX using br
  -- per component
  let u : G.ConnectedComponent → ℝ := fun cc =>
    if 3 ≤ Fintype.card cc.supp then 50 / 3 else 43 / 6 * Fintype.card cc.supp
  have hcc : ∀ cc : G.ConnectedComponent,
      7 / 3 * ((G.induce cc.supp).edgeFinset.card : ℝ) - 25 / 3 * (Fintype.card cc.supp : ℝ) ≤
        (DX cc).crossingSet.card - u cc := by
    intro cc
    by_cases hb : 3 ≤ Fintype.card cc.supp
    · have := cross_comp D hadj hlens h2 cc (DX cc) (hed cc) (hX cc) (hadjX cc) hb
      simp only [u, if_pos hb]; linarith
    · simp only [u, if_neg hb]
      have hm := SimpleGraph.card_edgeFinset_le_card_choose_two (G := G.induce cc.supp)
      have hm' : 2 * (G.induce cc.supp).edgeFinset.card ≤ Fintype.card cc.supp := by
        have : Fintype.card cc.supp ≤ 2 := by omega
        have key : ∀ n : ℕ, n ≤ 2 → 2 * n.choose 2 ≤ n := by
          intro n hn; interval_cases n <;> decide
        have := key _ this
        omega
      have hm'' : 2 * ((G.induce cc.supp).edgeFinset.card : ℝ) ≤ Fintype.card cc.supp := by
        exact_mod_cast hm'
      have : (0 : ℝ) ≤ (DX cc).crossingSet.card := by positivity
      linarith
  -- disjointness
  have hXD : ∀ cc p, p ∈ (DX cc).crossingSet → p ∈ D.crossingSet := by
    intro cc p hp
    obtain ⟨e₁, e₂, hne, -, -, q1, q2⟩ := (hX cc p).mp hp
    exact (D.crossingSet_spec p).mpr ⟨e₁, e₂, hne, q1, q2⟩
  have hdisj : (Set.univ : Set G.ConnectedComponent).PairwiseDisjoint
      (fun cc => (DX cc).crossingSet) := by
    intro c1 _ c2 _ hc
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨e₁, e₂, hne, s1, s2, q1, q2⟩ := (hX c1 p).mp hp1
    obtain ⟨f₁, -, -, t1, -, r1, -⟩ := (hX c2 p).mp hp2
    have sep : ∀ e : G.edgeFinset, (∀ v : V, v ∈ e.1 → v ∈ c1.supp) → e ≠ f₁ := by
      intro e he hef
      obtain ⟨v, hv⟩ := sym2_nonempty e.1
      have a1 := he v hv
      have a2 := t1 v (hef ▸ hv)
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at a1 a2
      exact hc (a1.symm.trans a2)
    exact D.no_three_edge_interiors_meet hne (sep e₁ s1) (sep e₂ s2) q1 q2 r1
  have hsumX : ∑ cc, ((DX cc).crossingSet.card : ℝ) ≤ D.crossingSet.card := by
    have h1 : (univ.biUnion fun cc => (DX cc).crossingSet).card = ∑ cc, (DX cc).crossingSet.card :=
      card_biUnion (fun c1 _ c2 _ hc => hdisj (Set.mem_univ c1) (Set.mem_univ c2) hc)
    have h2' : (univ.biUnion fun cc => (DX cc).crossingSet) ⊆ D.crossingSet := by
      intro p hp; obtain ⟨cc, -, hp⟩ := mem_biUnion.mp hp; exact hXD cc p hp
    have := card_le_card h2'
    rw [h1] at this; exact_mod_cast this
  have hm := OMA.AlbertsonFoundations.edge_card_le_sum_components G
    (fun cc => (G.induce cc.supp).edgeFinset.card) (fun _ => le_rfl)
  have hm' : (G.edgeFinset.card : ℝ) ≤ ∑ cc : G.ConnectedComponent, ((G.induce cc.supp).edgeFinset.card : ℝ) := by
    exact_mod_cast hm
  have hnV : (Fintype.card V : ℝ) = ∑ cc : G.ConnectedComponent, (Fintype.card cc.supp : ℝ) := by
    exact_mod_cast OMA.AlbertsonFoundations.card_eq_sum_components G
  have hu : 50 / 3 ≤ ∑ cc, u cc := by
    by_cases hbig : ∃ cc : G.ConnectedComponent, 3 ≤ Fintype.card cc.supp
    · obtain ⟨cc, hb⟩ := hbig
      have : u cc = 50 / 3 := by simp only [u, if_pos hb]
      rw [← this]
      exact single_le_sum (f := u) (fun c _ => by
        simp only [u]; split_ifs <;> positivity) (mem_univ cc)
    · push Not at hbig
      have : ∑ cc, u cc = 43 / 6 * (Fintype.card V : ℝ) := by
        rw [hnV, mul_sum]
        refine sum_congr rfl fun c _ => ?_
        have hc : ¬ 3 ≤ Fintype.card c.supp := by have := hbig c; omega
        simp only [u, if_neg hc]
      rw [this]
      have : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
      linarith
  have hs := sum_le_sum fun cc (_ : cc ∈ univ) => hcc cc
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← hnV] at hs
  linarith

/-- **Pach–Radoičić–Tardos–Tóth (DCG 2006)**: `cr(G) ≥ (7/3)m − (25/3)(n−2)` for every graph on
`n ≥ 3` vertices.  Proof: in an optimal adjacent-crossing-free (hence good) drawing, either it is
`3`-plane (`cross_good`), or delete an edge with `≥ 4 ≥ 7/3` crossings and induct. -/
theorem prtt {V : Type u} [Fintype V] (hn : 3 ≤ Fintype.card V) (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    7 / 3 * (G.edgeFinset.card : ℝ) - 25 / 3 * ((Fintype.card V : ℝ) - 2) ≤ CrossingNumber G := by
  suffices h : ∀ N (G : SimpleGraph V) [Fintype G.edgeSet], G.edgeFinset.card = N →
      7 / 3 * (N : ℝ) - 25 / 3 * ((Fintype.card V : ℝ) - 2) ≤ CrossingNumber G from h _ G rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro G _ hN
  obtain ⟨D, hD, hadj⟩ := NoAdjacentMinimalDrawing G
  by_cases hk : IsKPlanar D 3
  · have := cross_good D hadj
      (fun _ _ hef _ _ a b c d => GoodDrawing.lens_free D hD hef a b c d) hk hn
    rw [hN] at this
    rw [← hD]; exact this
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
    have h3 : ((CrossingNumber (G.deleteEdges (({g.1} : Finset (Sym2 V)) : Set (Sym2 V))) : ℕ) : ℝ) + 4 ≤
        CrossingNumber G := by
      rw [← hD]; exact_mod_cast (by omega : _ ≤ D.crossingSet.card)
    linarith

end OMA.AlbertsonFoundations.Maps

#print axioms OMA.AlbertsonFoundations.Maps.cross_good
#print axioms OMA.AlbertsonFoundations.Maps.prtt
