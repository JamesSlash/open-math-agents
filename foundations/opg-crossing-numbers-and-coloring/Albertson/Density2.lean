import Albertson.Discharge2
import Albertson.Density1

/-!
# The 2-planar density `m ≤ 5(n − 2)`

For a drawing without adjacent crossings in which two edges cross at most once and every edge
has at most two crossings: cleanify (Pegden), planarize with piece tracking, take Pegden's face
data, and run the local discharging of `Discharge2` against the orbit charge `Σ(|O|+v(O)−4) ≤
4n − 8`. Disconnected graphs are handled component by component.
-/

open Finset Classical

universe u

namespace OMA.AlbertsonFoundations.Density2

open PieceTrack KPlanar Discharge2 PlanarizeGood

/-- **2-planar density, connected clean case.** -/
theorem density2_conn {V : Type u} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (D : OrdinaryPolygonalDrawing G) (hcl : Clean.Clean D) (hg : Good D) (hk : IsKPlanar D 2)
    (hc : G.Connected) (hn : 3 ≤ Fintype.card V) :
    G.edgeFinset.card + 10 ≤ 5 * Fintype.card V := by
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
  have hR4 : ∀ w, ¬ (w ∈ Set.range S.ι) → S.H.degree w = 4 := fun w hw => S.deg_dummy w hw
  have hoc := OrbitCharge.orbit_charge S.H S.DH hD0 P hconn hW3 hm
    (fun w => w ∈ Set.range S.ι) hR4
  have hmain := sum_orbits S P (val S P) (orbit_main S P hcl hk hg hconn hW3)
  rw [Discharge2.sum_val] at hmain
  have hmap : (univ.filter fun w : S.W => w ∈ Set.range S.ι) = univ.map S.ι := by
    ext w; simp
  have hRcard : (univ.filter fun w : S.W => w ∈ Set.range S.ι).card = Fintype.card V := by
    rw [hmap, card_map, card_univ]
  have hreal := OrbitCharge.card_real_darts S.H (fun w => w ∈ Set.range S.ι)
  have hdeg : ∑ w ∈ univ.filter (fun w : S.W => w ∈ Set.range S.ι), S.H.degree w =
      2 * G.edgeFinset.card := by
    rw [hmap, sum_map]
    simp only [S.deg_real]
    convert G.sum_degrees_eq_twice_card_edges using 3; ext; simp
  have e1 : ∀ inst : DecidablePred (fun w : S.W => w ∈ Set.range S.ι),
      (@Finset.filter _ _ inst univ).card = Fintype.card V := by
    intro inst; convert hRcard
  have e2 : ∀ inst : DecidablePred (fun d : S.H.Dart => d.toProd.1 ∈ Set.range S.ι),
      (@Finset.filter _ _ inst univ).card = 2 * G.edgeFinset.card := by
    intro inst; rw [← hdeg]; convert hreal
  rw [e1, e2] at hoc
  rw [e2] at hmain
  push_cast at hmain hoc
  have : (G.edgeFinset.card : ℤ) + 10 ≤ 5 * Fintype.card V := by linarith
  exact_mod_cast this

/-- Per-component budget `5k − 10` (or `k choose 2` for `k < 3`). -/
def budget5 (k : ℕ) : ℕ := if 3 ≤ k then 5 * k - 10 else k.choose 2

lemma budget5_le (k : ℕ) : budget5 k ≤ 5 * k := by
  unfold budget5; split_ifs with h
  · omega
  · interval_cases k <;> simp

lemma two_budget5_le {k : ℕ} (hk : ¬ 3 ≤ k) : 2 * budget5 k ≤ k := by
  unfold budget5; rw [if_neg hk]; interval_cases k <;> simp

lemma sum_budget5_le {ι : Type*} [Fintype ι] (n : ι → ℕ) (hN : 3 ≤ ∑ i, n i) :
    ∑ i, budget5 (n i) ≤ 5 * (∑ i, n i) - 10 := by
  by_cases hbig : ∃ i, 3 ≤ n i
  · obtain ⟨i, hi⟩ := hbig
    have h1 := Finset.add_sum_erase Finset.univ (fun j => budget5 (n j)) (Finset.mem_univ i)
    have h2 := Finset.add_sum_erase Finset.univ n (Finset.mem_univ i)
    have h3 : ∑ j ∈ Finset.univ.erase i, budget5 (n j) ≤ ∑ j ∈ Finset.univ.erase i, 5 * n j :=
      Finset.sum_le_sum fun j _ => budget5_le (n j)
    rw [← Finset.mul_sum] at h3
    have h4 : budget5 (n i) = 5 * n i - 10 := by simp [budget5, hi]
    omega
  · push_neg at hbig
    have h : ∑ i, 2 * budget5 (n i) ≤ ∑ i, n i :=
      Finset.sum_le_sum fun i _ => two_budget5_le (by have := hbig i; omega)
    rw [← Finset.mul_sum] at h
    omega

/-- **2-planar density** (proved): a graph with a 2-planar drawing in which adjacent edges do not
cross and two edges cross at most once has `m ≤ 5(n−2)`. -/
theorem density2 {V : Type u} [Fintype V] : KPlanarDensity V 2 5 := by
  intro G _ D hadj hlens h2 hn
  have hcomp : ∀ c : G.ConnectedComponent,
      (G.induce c.supp).edgeFinset.card ≤ budget5 (Fintype.card c.supp) := by
    intro c
    unfold budget5
    split_ifs with hbig
    · have hconn : (G.induce c.supp).Connected := by
        simpa [SimpleGraph.ConnectedComponent.toSimpleGraph] using
          (SimpleGraph.ConnectedComponent.connected_toSimpleGraph c)
      obtain ⟨DX, -, hed, hX, hadjX⟩ := InducedSubdrawingBridge G D c.supp
      have hXD : ∀ p, p ∈ DX.crossingSet → p ∈ D.crossingSet := by
        intro p hp
        obtain ⟨e₁, e₂, hne, -, -, q1, q2⟩ := (hX p).mp hp
        exact (D.crossingSet_spec p).mpr ⟨e₁, e₂, hne, q1, q2⟩
      have hk : IsKPlanar DX 2 := by
        intro ed
        obtain ⟨eG, -, -, harc⟩ := hed ed
        refine le_trans (card_le_card ?_) (h2 eG)
        intro p hp
        unfold edgeCrossings at hp ⊢
        rw [mem_filter] at hp ⊢
        exact ⟨hXD p hp.1, harc ▸ hp.2⟩
      have hne' : ∀ e₁ e₂ : (G.induce c.supp).edgeFinset, e₁ ≠ e₂ →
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
      have hlensX : ∀ e f : (G.induce c.supp).edgeFinset, e ≠ f → ∀ x y : EuclideanSpace ℝ (Fin 2),
          x ∈ (DX.edgeArc e).relativeInterior → x ∈ (DX.edgeArc f).relativeInterior →
          y ∈ (DX.edgeArc e).relativeInterior → y ∈ (DX.edgeArc f).relativeInterior → x = y := by
        intro e f hef x y hx1 hx2 hy1 hy2
        have ha1 := (hed e).choose_spec.2.2
        have ha2 := (hed f).choose_spec.2.2
        rw [ha1] at hx1 hy1; rw [ha2] at hx2 hy2
        exact hlens _ _ (hne' e f hef) x y hx1 hx2 hy1 hy2
      obtain ⟨D', hcl', hg', hk', -⟩ := Clean.clean_of DX ⟨hadj', hlensX⟩ hk
      have := density2_conn D' hcl' hg' hk' hconn hbig
      omega
    · exact SimpleGraph.card_edgeFinset_le_card_choose_two
  have h := OMA.AlbertsonFoundations.edge_card_le_sum_components G _ hcomp
  have hn' := hn
  rw [OMA.AlbertsonFoundations.card_eq_sum_components G] at hn'
  have h2' := h.trans (sum_budget5_le _ hn')
  rw [← OMA.AlbertsonFoundations.card_eq_sum_components G] at h2'
  have : (G.edgeFinset.card : ℝ) ≤ ((5 * Fintype.card V - 10 : ℕ) : ℝ) := by exact_mod_cast h2'
  rw [Nat.cast_sub (by omega)] at this
  push_cast at this
  linarith

/-- The density chain with the 0-, 1- and 2-planar inputs discharged. -/
theorem chain_of''' {V : Type u} [Fintype V] (hn : 3 ≤ Fintype.card V)
    (h3 : KPlanarDensity V 3 (11 / 2)) (h4 : KPlanarDensity V 4 6)
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    (5 : ℝ) * G.edgeFinset.card - 47 / 2 * ((Fintype.card V : ℝ) - 2) ≤ CrossingNumber G :=
  Density1.chain_of'' hn density2 h3 h4 G

end OMA.AlbertsonFoundations.Density2

#print axioms OMA.AlbertsonFoundations.Density2.density2

#print axioms OMA.AlbertsonFoundations.Density2.chain_of'''
