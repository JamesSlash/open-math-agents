import Albertson.MapDensity

/-!
# Ackerman's `4`-planar density: the inductive wrapper

Ackerman (Comput. Geom. 85 (2019), arXiv 1509.01932, Theorem 4) proves `m ≤ 6(n−2)` for
simple topological graphs with at most four crossings per edge, by induction on `n`:
`n ≤ 10` is trivial; a vertex of degree `≤ 6` is deleted; and if the planarization is not
`2`-connected (Prop. 2.1) the graph splits along a cut vertex or a cut crossing.  The remaining
case is the discharging argument (`AckCore`, stated here as an explicit hypothesis).

Here the cut-crossing case is used in the form: if deleting two crossing edges `e₁, e₂`
disconnects `G`, then only `e₁, e₂` join the two sides, so `m ≤ 6n − 22`.
-/

set_option linter.unusedSectionVars false

open Finset Classical
noncomputable section

universe u

namespace OMA.AlbertsonFoundations.Maps.Ack4

open KPlanar PlanarizeGood

/-- The discharging core of Ackerman's proof (hypothesis): connected, clean, good, `4`-plane,
`n ≥ 11`, minimum degree `≥ 7`, no cut vertex, and no pair of crossing edges whose deletion
disconnects the graph. -/
def AckCore : Prop :=
  ∀ {W : Type u} [Fintype W] {H : SimpleGraph W} [Fintype H.edgeSet]
    (D : OrdinaryPolygonalDrawing H), Clean.Clean D → Good D → IsKPlanar D 4 → H.Connected →
    11 ≤ Fintype.card W → (∀ v, 7 ≤ H.degree v) → (∀ v, (H.induce ({v}ᶜ : Set W)).Connected) →
    (∀ e₁ e₂ : H.edgeFinset, e₁ ≠ e₂ → (∃ p, p ∈ (D.edgeArc e₁).relativeInterior ∧
        p ∈ (D.edgeArc e₂).relativeInterior) →
      (H.deleteEdges ({e₁.1, e₂.1} : Set (Sym2 W))).Connected) →
    (H.edgeFinset.card : ℝ) ≤ 6 * ((Fintype.card W : ℝ) - 2)

variable {V : Type u} [Fintype V]

lemma induce_card (G : SimpleGraph V) [Fintype G.edgeSet] (S : Set V) [Fintype S]
    [Fintype (G.induce S).edgeSet] :
    (G.edgeFinset ∩ S.toFinset.sym2).card = (G.induce S).edgeFinset.card := by
  have hmap :
      (G.induce S).edgeFinset.map (Function.Embedding.subtype (· ∈ S)).sym2Map
        = G.edgeFinset ∩ S.toFinset.sym2 := by
    aesop (add simp [Finset.ext_iff, Sym2.exists, Sym2.forall, SimpleGraph.adj_comm])
  have hcard := congrArg Finset.card hmap
  simpa using hcard.symm

/-- Edges split between two vertex sets plus a few exceptional edges. -/
lemma split_card (G : SimpleGraph V) [Fintype G.edgeSet] (A B : Set V) [Fintype A] [Fintype B]
    [Fintype (G.induce A).edgeSet] [Fintype (G.induce B).edgeSet] (F : Finset (Sym2 V))
    (h : ∀ e ∈ G.edgeFinset, e ∉ F → (∀ v ∈ e, v ∈ A) ∨ (∀ v ∈ e, v ∈ B)) :
    G.edgeFinset.card ≤ (G.induce A).edgeFinset.card + (G.induce B).edgeFinset.card + F.card := by
  rw [← induce_card G A, ← induce_card G B]
  have hsub : G.edgeFinset ⊆ (G.edgeFinset ∩ A.toFinset.sym2) ∪ (G.edgeFinset ∩ B.toFinset.sym2) ∪ F := by
    intro e he
    by_cases hF : e ∈ F
    · exact mem_union_right _ hF
    · rcases h e he hF with hA | hB
      · refine mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨he, ?_⟩))
        rw [mem_sym2_iff]; intro v hv; simpa using hA v hv
      · refine mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨he, ?_⟩))
        rw [mem_sym2_iff]; intro v hv; simpa using hB v hv
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by
    gcongr; exact card_union_le _ _))

/-- Induced subdrawings of good `k`-plane drawings are good and `k`-plane. -/
lemma induce_good {k : ℕ} (G : SimpleGraph V) [Fintype G.edgeSet] (D : OrdinaryPolygonalDrawing G)
    (hadj : D.adjacentEdgeCrossingCount = 0) (hlens : LensFree D) (h2 : IsKPlanar D k) (S : Set V)
    [Fintype S] [Fintype (G.induce S).edgeSet] :
    ∃ DX : OrdinaryPolygonalDrawing (G.induce S), DX.adjacentEdgeCrossingCount = 0 ∧
      LensFree DX ∧ IsKPlanar DX k := by
  obtain ⟨DX, -, hed, hX, hadjX⟩ := InducedSubdrawingBridge G D S
  have hXD : ∀ p, p ∈ DX.crossingSet → p ∈ D.crossingSet := by
    intro p hp
    obtain ⟨e₁, e₂, hne, -, -, q1, q2⟩ := (hX p).mp hp
    exact (D.crossingSet_spec p).mpr ⟨e₁, e₂, hne, q1, q2⟩
  have hk : IsKPlanar DX k := by
    intro ed
    obtain ⟨eG, -, -, harc⟩ := hed ed
    refine le_trans (card_le_card ?_) (h2 eG)
    intro p hp
    unfold edgeCrossings at hp ⊢
    rw [mem_filter] at hp ⊢
    exact ⟨hXD p hp.1, harc ▸ hp.2⟩
  have hne' : ∀ e₁ e₂ : (G.induce S).edgeFinset, e₁ ≠ e₂ →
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
  refine ⟨DX, hadj', ?_, hk⟩
  intro e f hef x y hx1 hx2 hy1 hy2
  have ha1 := (hed e).choose_spec.2.2
  have ha2 := (hed f).choose_spec.2.2
  rw [ha1] at hx1 hy1; rw [ha2] at hx2 hy2
  exact hlens _ _ (hne' e f hef) x y hx1 hx2 hy1 hy2

lemma choose_le (N : ℕ) (h3 : 3 ≤ N) (h10 : N ≤ 10) : N.choose 2 ≤ 6 * (N - 2) := by
  interval_cases N <;> decide

lemma card_set {W : Type u} [Fintype W] (S : Set W) [Fintype S] : Fintype.card S = S.toFinset.card :=
  (Set.toFinset_card S).symm

/-- `kdensity_of_conn` with the connected case needed only up to `|V|` vertices. -/
theorem kdens_of_conn_le {k : ℕ} {c : ℝ} (hc : 3 / 2 ≤ c) (V : Type u) [Fintype V]
    (hconn : ∀ {W : Type u} [Fintype W] {H : SimpleGraph W} [Fintype H.edgeSet]
      (D : OrdinaryPolygonalDrawing H), Fintype.card W ≤ Fintype.card V → Clean.Clean D → Good D →
      IsKPlanar D k → H.Connected →
      3 ≤ Fintype.card W → (H.edgeFinset.card : ℝ) ≤ c * ((Fintype.card W : ℝ) - 2)) :
    KPlanarDensity V k c := by
  intro G _ D hadj hlens h2 hn
  have hcomp : ∀ cc : G.ConnectedComponent,
      (G.induce cc.supp).edgeFinset.card ≤ budgetR c (Fintype.card cc.supp) := by
    intro cc
    unfold budgetR
    split_ifs with hbig
    · have hconnc : (G.induce cc.supp).Connected := by
        simpa [SimpleGraph.ConnectedComponent.toSimpleGraph] using
          (SimpleGraph.ConnectedComponent.connected_toSimpleGraph cc)
      obtain ⟨DX, hadj', hlensX, hk⟩ := induce_good G D hadj hlens h2 cc.supp
      obtain ⟨D', hcl', hg', hk', -⟩ := Clean.clean_of DX ⟨hadj', hlensX⟩ hk
      have := hconn D' (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
        hcl' hg' hk' hconnc hbig
      exact Nat.le_floor this
    · exact SimpleGraph.card_edgeFinset_le_card_choose_two
  have h := OMA.AlbertsonFoundations.edge_card_le_sum_components G _ hcomp
  have hn' := hn
  rw [OMA.AlbertsonFoundations.card_eq_sum_components G] at hn'
  have h2' := sum_budgetR_le hc _ hn'
  rw [← OMA.AlbertsonFoundations.card_eq_sum_components G] at h2'
  have : (G.edgeFinset.card : ℝ) ≤ ((∑ cc : G.ConnectedComponent,
      budgetR c (Fintype.card cc.supp) : ℕ) : ℝ) := by exact_mod_cast h
  linarith

lemma induce_empty_card {W : Type u} [Fintype W] (H : SimpleGraph W) [Fintype H.edgeSet]
    [Fintype (H.induce (∅ : Set W)).edgeSet] : (H.induce (∅ : Set W)).edgeFinset.card = 0 := by
  rw [Finset.card_eq_zero, SimpleGraph.edgeFinset_eq_empty]
  ext e x; exact absurd e.2 (Set.notMem_empty _)

lemma comp_adj {W : Type u} {H : SimpleGraph W} (S : Set W) {x y : W} (hx : x ∈ S) (hy : y ∈ S)
    (h : H.Adj x y) :
    (H.induce S).connectedComponentMk ⟨x, hx⟩ = (H.induce S).connectedComponentMk ⟨y, hy⟩ :=
  SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (by simpa using h)

lemma not_conn {W : Type u} {K : SimpleGraph W} (hne : Nonempty W) (h : ¬ K.Connected) :
    ∃ a b, ¬ K.Reachable a b := by
  by_contra hc; push Not at hc
  exact h ⟨hc⟩

section Cases

variable {W : Type u} [Fintype W] {H : SimpleGraph W} [Fintype H.edgeSet]

/-- Splitting into two sides `A`, `B` (plus exceptional edges `F`) with the bound on each side. -/
lemma two_side
    (hsub : ∀ (S : Set W) [Fintype S] [Fintype (H.induce S).edgeSet],
      Fintype.card S < Fintype.card W → 3 ≤ Fintype.card S →
      ((H.induce S).edgeFinset.card : ℝ) ≤ 6 * ((Fintype.card S : ℝ) - 2))
    (A B : Set W) [Fintype A] [Fintype B] (F : Finset (Sym2 W))
    (h : ∀ e ∈ H.edgeFinset, e ∉ F → (∀ v ∈ e, v ∈ A) ∨ (∀ v ∈ e, v ∈ B))
    (hA : 6 ≤ A.toFinset.card) (hB : 6 ≤ B.toFinset.card)
    (hab : A.toFinset.card + B.toFinset.card ≤ Fintype.card W + 1)
    (hsum : 6 * (A.toFinset.card + B.toFinset.card) + F.card ≤ 6 * Fintype.card W + 12) :
    (H.edgeFinset.card : ℝ) ≤ 6 * ((Fintype.card W : ℝ) - 2) := by
  have hs := split_card H A B F h
  have bA := hsub A (by rw [card_set]; omega) (by rw [card_set]; omega)
  have bB := hsub B (by rw [card_set]; omega) (by rw [card_set]; omega)
  rw [card_set] at bA bB
  have hs' : (H.edgeFinset.card : ℝ) ≤ (H.induce A).edgeFinset.card + (H.induce B).edgeFinset.card
      + F.card := by exact_mod_cast hs
  have hsum' : 6 * ((A.toFinset.card : ℝ) + B.toFinset.card) + F.card ≤
      6 * (Fintype.card W : ℝ) + 12 := by exact_mod_cast hsum
  linarith

/-- Low degree: delete the vertex. -/
lemma case_deg
    (hsub : ∀ (S : Set W) [Fintype S] [Fintype (H.induce S).edgeSet],
      Fintype.card S < Fintype.card W → 3 ≤ Fintype.card S →
      ((H.induce S).edgeFinset.card : ℝ) ≤ 6 * ((Fintype.card S : ℝ) - 2))
    (h4 : 4 ≤ Fintype.card W) (v : W) (hv : H.degree v ≤ 6) :
    (H.edgeFinset.card : ℝ) ≤ 6 * ((Fintype.card W : ℝ) - 2) := by
  have hs := split_card H ({v}ᶜ : Set W) ∅ (H.incidenceFinset v) (by
    intro e he hF
    left; intro w hw
    by_contra hwv
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at hwv
    subst hwv
    exact hF ((H.mem_incidenceFinset _ _).mpr ⟨SimpleGraph.mem_edgeFinset.mp he, hw⟩))
  rw [induce_empty_card, SimpleGraph.card_incidenceFinset_eq_degree] at hs
  have hc : ∀ i : Fintype ({v}ᶜ : Set W), @Fintype.card ({v}ᶜ : Set W) i = Fintype.card W - 1 := by
    intro _; rw [← Set.toFinset_card]; simp [Finset.card_compl]
  have b := hsub {v}ᶜ (by rw [hc _]; omega) (by rw [hc _]; omega)
  rw [hc _] at b
  have : ((Fintype.card W - 1 : ℕ) : ℝ) = Fintype.card W - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [this] at b
  have hs' : (H.edgeFinset.card : ℝ) ≤ (H.induce ({v}ᶜ : Set W)).edgeFinset.card + 0 + H.degree v := by
    exact_mod_cast hs
  have : (H.degree v : ℝ) ≤ 6 := by exact_mod_cast hv
  linarith

/-- A cut vertex: split into the two sides, each containing the cut vertex. -/
lemma case_vcut
    (hsub : ∀ (S : Set W) [Fintype S] [Fintype (H.induce S).edgeSet],
      Fintype.card S < Fintype.card W → 3 ≤ Fintype.card S →
      ((H.induce S).edgeFinset.card : ℝ) ≤ 6 * ((Fintype.card S : ℝ) - 2))
    (hdeg : ∀ v, 7 ≤ H.degree v) (v : W) (a b : ({v}ᶜ : Set W))
    (hab : ¬ (H.induce ({v}ᶜ : Set W)).Reachable a b) :
    (H.edgeFinset.card : ℝ) ≤ 6 * ((Fintype.card W : ℝ) - 2) := by
  set H' := H.induce ({v}ᶜ : Set W)
  set C := H'.connectedComponentMk a
  let side : W → Prop := fun w => ∃ h : w ∈ ({v}ᶜ : Set W), H'.connectedComponentMk ⟨w, h⟩ = C
  have adj_side : ∀ x y, H.Adj x y → x ≠ v → y ≠ v → (side x ↔ side y) := by
    intro x y hxy hx hy
    have e := comp_adj (H := H) ({v}ᶜ : Set W) (x := x) (y := y) hx hy hxy
    constructor
    · rintro ⟨_, h⟩; exact ⟨hy, e ▸ h⟩
    · rintro ⟨_, h⟩; exact ⟨hx, e.symm ▸ h⟩
  let A : Set W := {w | w = v ∨ side w}
  let B : Set W := {w | w = v ∨ ¬ side w}
  have hsplit : ∀ e ∈ H.edgeFinset, e ∉ (∅ : Finset (Sym2 W)) →
      (∀ w ∈ e, w ∈ A) ∨ (∀ w ∈ e, w ∈ B) := by
    intro e he _
    induction e using Sym2.ind with
    | _ x y =>
    have hxy : H.Adj x y := SimpleGraph.mem_edgeFinset.mp he
    have hne : x ≠ y := hxy.ne
    by_cases hs : (x = v ∨ side x) ∧ (y = v ∨ side y)
    · left; intro w hw; rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact hs.1
      · exact hs.2
    · right; intro w hw
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · by_cases hwv : w = v
        · exact Or.inl hwv
        · refine Or.inr fun hsw => hs ⟨Or.inr hsw, ?_⟩
          by_cases hyv : y = v
          · exact Or.inl hyv
          · exact Or.inr ((adj_side _ _ hxy hwv hyv).mp hsw)
      · by_cases hwv : w = v
        · exact Or.inl hwv
        · refine Or.inr fun hsw => hs ⟨?_, Or.inr hsw⟩
          by_cases hxv : x = v
          · exact Or.inl hxv
          · exact Or.inr ((adj_side _ _ hxy hxv hwv).mpr hsw)
  have nbr : ∀ (x : W) (T : Finset W), x ∈ T → (∀ u, H.Adj x u → u ∈ T) →
      H.degree x + 1 ≤ T.card := by
    intro x T hx hu
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnot : x ∉ H.neighborFinset x := by simp
    rw [← card_insert_of_notMem hnot]
    refine card_le_card fun u hu' => ?_
    rcases mem_insert.mp hu' with rfl | hu'
    · exact hx
    · exact hu u ((H.mem_neighborFinset _ _).mp hu')
  have hA : 8 ≤ A.toFinset.card := by
    have := nbr a.1 A.toFinset (Set.mem_toFinset.mpr (Or.inr ⟨a.2, rfl⟩)) (by
      intro u hu
      rw [Set.mem_toFinset]
      by_cases huv : u = v
      · exact Or.inl huv
      · exact Or.inr ((adj_side _ _ hu a.2 huv).mp ⟨a.2, rfl⟩))
    have h7 := hdeg a.1
    omega
  have hbC : ¬ side b.1 := by
    rintro ⟨_, h⟩
    apply hab
    exact SimpleGraph.ConnectedComponent.exact h.symm
  have hB : 8 ≤ B.toFinset.card := by
    have := nbr b.1 B.toFinset (Set.mem_toFinset.mpr (Or.inr hbC)) (by
      intro u hu
      rw [Set.mem_toFinset]
      by_cases huv : u = v
      · exact Or.inl huv
      · exact Or.inr fun hsu => hbC ((adj_side _ _ hu b.2 huv).mpr hsu))
    have h7 := hdeg b.1
    omega
  have hab' : A.toFinset.card + B.toFinset.card ≤ Fintype.card W + 1 := by
    rw [← card_union_add_card_inter]
    have h1 : (A.toFinset ∪ B.toFinset).card ≤ Fintype.card W := card_le_univ _
    have h2 : (A.toFinset ∩ B.toFinset).card ≤ 1 := by
      refine card_le_one.mpr fun x hx y hy => ?_
      simp only [mem_inter, Set.mem_toFinset] at hx hy
      have : ∀ z, z ∈ A → z ∈ B → z = v := by
        intro z hzA hzB
        rcases hzA with h | h
        · exact h
        · rcases hzB with h' | h'
          · exact h'
          · exact absurd h h'
      rw [this x hx.1 hx.2, this y hy.1 hy.2]
    omega
  exact two_side hsub A B ∅ hsplit (by omega) (by omega) hab' (by rw [card_empty]; omega)

lemma nbr_exc (x : W) (T : Finset W) (F : Finset (Sym2 W)) (hx : x ∈ T)
    (hu : ∀ u, H.Adj x u → s(x, u) ∉ F → u ∈ T) : H.degree x + 1 ≤ T.card + F.card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  set Tx := (H.neighborFinset x).filter (fun u => s(x, u) ∈ F)
  have h1 : H.neighborFinset x ⊆ T.erase x ∪ Tx := by
    intro u hu'
    have hadj := (H.mem_neighborFinset _ _).mp hu'
    by_cases hF : s(x, u) ∈ F
    · exact mem_union_right _ (mem_filter.mpr ⟨hu', hF⟩)
    · exact mem_union_left _ (mem_erase.mpr ⟨hadj.ne.symm, hu u hadj hF⟩)
  have h2 : Tx.card ≤ F.card := by
    refine card_le_card_of_injOn (fun u => s(x, u)) (fun u hu' => (mem_filter.mp hu').2) ?_
    intro u _ w _ h
    exact Sym2.congr_right.mp h
  have h3 := card_le_card h1
  have h4 := card_union_le (T.erase x) Tx
  have h5 := card_erase_of_mem hx
  have h6 : 1 ≤ T.card := card_pos.mpr ⟨x, hx⟩
  omega

/-- Two crossing edges whose deletion disconnects `G`: only they join the two sides. -/
lemma case_xcut
    (hsub : ∀ (S : Set W) [Fintype S] [Fintype (H.induce S).edgeSet],
      Fintype.card S < Fintype.card W → 3 ≤ Fintype.card S →
      ((H.induce S).edgeFinset.card : ℝ) ≤ 6 * ((Fintype.card S : ℝ) - 2))
    (hdeg : ∀ v, 7 ≤ H.degree v) (e₁ e₂ : Sym2 W) (a b : W)
    (hab : ¬ (H.deleteEdges ({e₁, e₂} : Set (Sym2 W))).Reachable a b) :
    (H.edgeFinset.card : ℝ) ≤ 6 * ((Fintype.card W : ℝ) - 2) := by
  set H' := H.deleteEdges ({e₁, e₂} : Set (Sym2 W))
  set C := H'.connectedComponentMk a
  let A : Set W := {w | H'.connectedComponentMk w = C}
  let B : Set W := {w | H'.connectedComponentMk w ≠ C}
  let F : Finset (Sym2 W) := {e₁, e₂}
  have adjH' : ∀ x y, H.Adj x y → s(x, y) ∉ F → H'.connectedComponentMk x = H'.connectedComponentMk y := by
    intro x y hxy hF
    apply SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hxy, fun hm => hF ?_⟩
    simpa [F] using hm
  have hsplit : ∀ e ∈ H.edgeFinset, e ∉ F → (∀ w ∈ e, w ∈ A) ∨ (∀ w ∈ e, w ∈ B) := by
    intro e he hF
    induction e using Sym2.ind with
    | _ x y =>
    have hxy : H.Adj x y := SimpleGraph.mem_edgeFinset.mp he
    have hc := adjH' x y hxy hF
    by_cases hx : H'.connectedComponentMk x = C
    · left; intro w hw; rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact hx
      · show _ = C; rw [← hc]; exact hx
    · right; intro w hw; rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact hx
      · show _ ≠ C; rw [← hc]; exact hx
  have hF2 : F.card ≤ 2 := card_le_two
  have hA : 6 ≤ A.toFinset.card := by
    have := nbr_exc a A.toFinset F (Set.mem_toFinset.mpr rfl) (by
      intro u hu hF; rw [Set.mem_toFinset]; show _ = C; rw [← adjH' a u hu hF])
    have := hdeg a; omega
  have hbC : H'.connectedComponentMk b ≠ C := by
    intro h; apply hab; exact SimpleGraph.ConnectedComponent.exact h.symm
  have hB : 6 ≤ B.toFinset.card := by
    have := nbr_exc b B.toFinset F (Set.mem_toFinset.mpr hbC) (by
      intro u hu hF; rw [Set.mem_toFinset]; show _ ≠ C; rw [← adjH' b u hu hF]; exact hbC)
    have := hdeg b; omega
  have hab' : A.toFinset.card + B.toFinset.card ≤ Fintype.card W := by
    rw [← card_union_of_disjoint]
    · exact card_le_univ _
    · rw [disjoint_left]; intro x hx hx'
      simp only [Set.mem_toFinset] at hx hx'
      exact hx' hx
  exact two_side hsub A B F hsplit hA hB (by omega) (by omega)

end Cases

/-- Ackerman's induction: the connected clean case from the core. -/
theorem conn4 (hcore : AckCore.{u}) : ∀ (N : ℕ) {W : Type u} [Fintype W] {H : SimpleGraph W}
    [Fintype H.edgeSet] (D : OrdinaryPolygonalDrawing H), Fintype.card W = N → Clean.Clean D →
    Good D → IsKPlanar D 4 → H.Connected → 3 ≤ N →
    (H.edgeFinset.card : ℝ) ≤ 6 * ((Fintype.card W : ℝ) - 2) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro W _ H _ D hN hcl hg hk hc h3
  have hsub : ∀ (S : Set W) [Fintype S] [Fintype (H.induce S).edgeSet],
      Fintype.card S < Fintype.card W → 3 ≤ Fintype.card S →
      ((H.induce S).edgeFinset.card : ℝ) ≤ 6 * ((Fintype.card S : ℝ) - 2) := by
    intro S _ _ hS h3S
    have dens : KPlanarDensity S 4 6 :=
      kdens_of_conn_le (by norm_num) S (fun D' hle hcl' hg' hk' hc' h3' =>
        ih _ (lt_of_le_of_lt hle (hN ▸ hS)) D' rfl hcl' hg' hk' hc' h3')
    obtain ⟨DX, a, l, kk⟩ := induce_good H D hg.1 hg.2 hk S
    exact dens _ DX a l kk h3S
  by_cases h10 : N ≤ 10
  · have hm := H.card_edgeFinset_le_card_choose_two
    rw [hN] at hm
    have h2 := hm.trans (choose_le N h3 h10)
    have : (H.edgeFinset.card : ℝ) ≤ ((6 * (N - 2) : ℕ) : ℝ) := by exact_mod_cast h2
    rw [Nat.cast_mul, Nat.cast_sub (by omega)] at this
    rw [hN]; push_cast at this ⊢; linarith
  by_cases hdeg : ∃ v, H.degree v ≤ 6
  · obtain ⟨v, hv⟩ := hdeg
    exact case_deg hsub (by omega) v hv
  push Not at hdeg
  have hdeg' : ∀ v, 7 ≤ H.degree v := fun v => hdeg v
  by_cases hcut : ∃ v, ¬ (H.induce ({v}ᶜ : Set W)).Connected
  · obtain ⟨v, hv⟩ := hcut
    have hne : Nonempty ({v}ᶜ : Set W) := by
      obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
      exact ⟨⟨w, hw⟩⟩
    obtain ⟨a, b, hab⟩ := not_conn hne hv
    exact case_vcut hsub hdeg' v a b hab
  push Not at hcut
  by_cases hx : ∃ e₁ e₂ : H.edgeFinset, e₁ ≠ e₂ ∧ (∃ p, p ∈ (D.edgeArc e₁).relativeInterior ∧
      p ∈ (D.edgeArc e₂).relativeInterior) ∧
      ¬ (H.deleteEdges ({e₁.1, e₂.1} : Set (Sym2 W))).Connected
  · obtain ⟨e₁, e₂, -, -, hnc⟩ := hx
    have hne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨a, b, hab⟩ := not_conn hne hnc
    exact case_xcut hsub hdeg' e₁.1 e₂.1 a b hab
  push Not at hx
  exact hcore D hcl hg hk hc (by omega) hdeg' hcut (fun e₁ e₂ hne hp => hx e₁ e₂ hne hp)

/-- **Ackerman's `4`-planar density** `m ≤ 6(n−2)`, from the discharging core (hypothesis). -/
theorem density4_of_core (hcore : AckCore.{u}) (V : Type u) [Fintype V] : KPlanarDensity V 4 6 :=
  kdensity_of_conn (by norm_num) V fun D hcl hg hk hc h3 => conn4 hcore _ D rfl hcl hg hk hc h3

end OMA.AlbertsonFoundations.Maps.Ack4

#print axioms OMA.AlbertsonFoundations.Maps.Ack4.density4_of_core
