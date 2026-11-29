import Albertson.PMapOf
import Albertson.MapNoPar
import Albertson.Density2

/-!
# From plane maps to drawings

`MapBound k c`: every filled plane map with the local `k`-plane axioms has `|E| ≤ c (n_R − 2)`.
It implies the connected case of the `k`-planar density for clean good drawings.
-/

set_option linter.unusedSectionVars false

open Finset Classical

universe u

namespace OMA.AlbertsonFoundations.Maps

open PieceTrack KPlanar Discharge2 PlanarizeGood

/-- The density bound for filled plane maps. -/
def MapBound (k : ℕ) (c : ℝ) : Prop :=
  ∀ M : PMap.{u}, M.Euler → M.Faces3 → M.Local k → M.NoParX → M.Filled →
    3 ≤ (univ.filter M.real).card →
    (Fintype.card M.E : ℝ) ≤ c * ((univ.filter M.real).card - 2)

theorem conn_of_mapBound {k : ℕ} {c : ℝ} (hmb : MapBound.{u} k c) {V : Type u} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (D : OrdinaryPolygonalDrawing G)
    (hcl : Clean.Clean D) (hg : Good D) (hk : IsKPlanar D k) (hc : G.Connected)
    (hn : 3 ≤ Fintype.card V) :
    (G.edgeFinset.card : ℝ) ≤ c * ((Fintype.card V : ℝ) - 2) := by
  obtain ⟨S, hS, hW, -⟩ := planarize_track hg
  have hD0 : S.DH.crossingSet.card = 0 := by rw [hS]; rfl
  obtain ⟨P⟩ : Nonempty (PlaneFaceData.{u, u} S.H S.DH) := PlaneFaceDataExists S.H S.DH hD0
  have hconn := S.conn hc
  have hW3 : 3 ≤ Fintype.card S.W := by rw [hW]; omega
  have hm : 0 < S.H.edgeFinset.card := by
    obtain ⟨a, b, hab⟩ : ∃ a b : S.W, a ≠ b := by
      by_contra h; push_neg at h
      have : Fintype.card S.W ≤ 1 := Fintype.card_le_one_iff.mpr h
      omega
    obtain ⟨p⟩ := hconn.preconnected a b
    cases p with
    | nil => exact absurd rfl hab
    | cons h _ => exact card_pos.mpr ⟨s(a, _), by simpa using h⟩
  obtain ⟨M', he', h3', hl', hp', hF', hr', hE'⟩ := PMap.exists_filled' (toPMap S P)
    (toPMap_euler S P hD0 hconn hW3 hm) (toPMap_faces3 S P hconn hW3)
    (toPMap_local S P hcl hg hk) (toPMap_noParX S P)
  have hR : (univ.filter (toPMap S P).real).card = Fintype.card V := by
    have hmap : (univ.filter fun w : S.W => w ∈ Set.range S.ι) = univ.map S.ι := by
      ext w; simp
    convert (show (univ.filter fun w : S.W => w ∈ Set.range S.ι).card = Fintype.card V by
      rw [hmap, card_map, card_univ]) using 2
  have hr2 : (univ.filter M'.real).card = Fintype.card V := by
    rw [hr']; convert hR using 3
  have hEc : Fintype.card (toPMap S P).E = G.edgeFinset.card := by
    show Fintype.card G.edgeFinset = _
    convert Fintype.card_coe G.edgeFinset
  have := hmb M' he' h3' hl' hp' hF' (by rw [hr2]; exact hn)
  rw [hr2] at this
  have h2 : (G.edgeFinset.card : ℝ) ≤ Fintype.card M'.E := by
    rw [← hEc]; exact_mod_cast hE'
  linarith

/-- Per-component budget. -/
noncomputable def budgetR (c : ℝ) (j : ℕ) : ℕ := if 3 ≤ j then ⌊c * ((j : ℝ) - 2)⌋₊ else j.choose 2

lemma sum_budgetR_le {c : ℝ} (hc : 3 / 2 ≤ c) {ι : Type*} [Fintype ι] (n : ι → ℕ)
    (hN : 3 ≤ ∑ i, n i) :
    ((∑ i, budgetR c (n i) : ℕ) : ℝ) ≤ c * (((∑ i, n i : ℕ) : ℝ) - 2) := by
  have small : ∀ j : ℕ, ¬ 3 ≤ j → 2 * (budgetR c j : ℝ) ≤ j := by
    intro j hj; unfold budgetR; rw [if_neg hj]
    interval_cases j <;> norm_num
  have big : ∀ j : ℕ, 3 ≤ j → (budgetR c j : ℝ) ≤ c * ((j : ℝ) - 2) := by
    intro j hj; unfold budgetR; rw [if_pos hj]
    exact Nat.floor_le (by have : (3 : ℝ) ≤ j := by exact_mod_cast hj
                           nlinarith)
  have all : ∀ j : ℕ, (budgetR c j : ℝ) ≤ c * j := by
    intro j
    by_cases hj : 3 ≤ j
    · have := big j hj; nlinarith
    · have := small j hj; have : (0 : ℝ) ≤ j := by positivity
      nlinarith
  push_cast
  by_cases hbig : ∃ i, 3 ≤ n i
  · obtain ⟨i, hi⟩ := hbig
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j => (n j : ℝ)) (Finset.mem_univ i)]
    have h3 : ∑ j ∈ Finset.univ.erase i, (budgetR c (n j) : ℝ) ≤
        ∑ j ∈ Finset.univ.erase i, c * (n j : ℝ) := Finset.sum_le_sum fun j _ => all (n j)
    rw [← Finset.mul_sum] at h3
    have := big (n i) hi
    nlinarith
  · push_neg at hbig
    have h : ∑ i, 2 * (budgetR c (n i) : ℝ) ≤ ∑ i, (n i : ℝ) :=
      Finset.sum_le_sum fun i _ => small (n i) (by have := hbig i; omega)
    rw [← Finset.mul_sum] at h
    have hN' : (3 : ℝ) ≤ ∑ i, (n i : ℝ) := by exact_mod_cast hN
    nlinarith

/-- The `k`-planar density from its connected clean case. -/
theorem kdensity_of_conn {k : ℕ} {c : ℝ} (hc : 3 / 2 ≤ c) (V : Type u) [Fintype V]
    (hconn : ∀ {W : Type u} [Fintype W] {H : SimpleGraph W} [Fintype H.edgeSet]
      (D : OrdinaryPolygonalDrawing H), Clean.Clean D → Good D → IsKPlanar D k → H.Connected →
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
      obtain ⟨DX, -, hed, hX, hadjX⟩ := InducedSubdrawingBridge G D cc.supp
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
      obtain ⟨D', hcl', hg', hk', -⟩ := Clean.clean_of DX ⟨hadj', hlensX⟩ hk
      have := hconn D' hcl' hg' hk' hconnc hbig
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

/-- **Reduction.** A density bound for filled plane maps gives the `k`-planar density. -/
theorem kdensity_of_mapBound {k : ℕ} {c : ℝ} (hc : 3 / 2 ≤ c) (hmb : MapBound.{u} k c)
    (V : Type u) [Fintype V] : KPlanarDensity V k c :=
  kdensity_of_conn hc V fun D hcl hg hk hconn hn => conn_of_mapBound hmb D hcl hg hk hconn hn

/-- **3-planar maps** via the Goetze et al. linear program, modulo the configuration
inequality `ConfigC`. -/
theorem mapBound3_of_config
    (hC : ∀ M : PMap.{u}, M.Euler → M.Faces3 → M.Local 3 → M.NoParX → M.Filled → M.ConfigC) :
    MapBound.{u} 3 (11 / 2) := by
  intro M he h3 hl hp hf _
  have := PMap.density3_of_config M he h3 hl hf hp (hC M he h3 hl hp hf)
  unfold PMap.nE PMap.nR at this
  have h' : ((Fintype.card M.E : ℚ) : ℝ) ≤ ((11 / 2 * (((univ.filter M.real).card : ℚ) - 2) : ℚ) : ℝ) := by
    exact_mod_cast this
  push_cast at h'
  linarith

/-- The 3-planar density `11/2 (n − 2)`, modulo `ConfigC`. -/
theorem kdensity3_of_config
    (hC : ∀ M : PMap.{u}, M.Euler → M.Faces3 → M.Local 3 → M.NoParX → M.Filled → M.ConfigC)
    (V : Type u) [Fintype V] : KPlanarDensity V 3 (11 / 2) :=
  kdensity_of_mapBound (by norm_num) (mapBound3_of_config hC) V

#print axioms kdensity3_of_config

end OMA.AlbertsonFoundations.Maps
