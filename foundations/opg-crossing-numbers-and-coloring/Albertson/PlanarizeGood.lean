import Albertson.GoodDrawing
import Albertson.Density1

/-!
# Full planarization of a good drawing (blocker 2)

Resolving all crossings of a good drawing (adjacent edges never cross, two edges cross at most
once) one at a time with `Resolve.drawing` gives a plane drawing of a graph on
`|V| + cr` vertices: the original vertices keep their degrees and every new vertex has degree 4.
Goodness is preserved by each resolution step (`good_resolve`).
-/

set_option linter.unusedSectionVars false

open Classical
noncomputable section

universe u

namespace OMA.AlbertsonFoundations.PlanarizeGood

open Resolve Density1

/-- A good drawing: adjacent edges do not cross and two edges cross at most once. -/
def Good {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (D : OrdinaryPolygonalDrawing G) : Prop :=
  D.adjacentEdgeCrossingCount = 0 ∧
    ∀ e f : G.edgeFinset, e ≠ f → ∀ x y : EuclideanSpace ℝ (Fin 2),
      x ∈ (D.edgeArc e).relativeInterior → x ∈ (D.edgeArc f).relativeInterior →
      y ∈ (D.edgeArc e).relativeInterior → y ∈ (D.edgeArc f).relativeInterior → x = y

lemma good_of_minimal {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (D : OrdinaryPolygonalDrawing G) (hmin : D.crossingSet.card = CrossingNumber G) : Good D :=
  ⟨GoodDrawing.minimal_no_adj D hmin, fun _ _ hef _ _ a b c d => GoodDrawing.lens_free D hmin hef a b c d⟩

variable {W : Type u} [Fintype W] {H : SimpleGraph W} [Fintype H.edgeSet] {g₁ g₂ : H.edgeFinset}

lemma some_mem_owner {e : E' g₁ g₂} {w : W} (hw : some w ∈ e.1) : w ∈ (owner g₁ g₂ e).1 := by
  by_cases hn : IsNew e.1
  · have he := nu_spec hn
    rw [he] at hw
    rcases Sym2.mem_iff.mp hw with h | h
    · cases h
    · cases h
      have ho : owner g₁ g₂ e = if nu hn ∈ g₁.1 then g₁ else g₂ := by unfold owner; rw [dif_pos hn]
      rw [ho]; split_ifs with h1
      · exact h1
      · exact (nu_mem hn).resolve_left h1
  · rw [owner_old hn]
    have he := (oldE_spec hn).2.2
    rw [he, Sym2.mem_map] at hw
    obtain ⟨a, ha, h⟩ := hw
    cases h; exact ha

lemma none_owner {e : E' g₁ g₂} (hn : none ∈ e.1) : owner g₁ g₂ e = g₁ ∨ owner g₁ g₂ e = g₂ :=
  owner_new (isNew_iff_none.mpr hn)

/-- Resolving a crossing of a good drawing gives a good drawing. -/
theorem good_resolve (D : OrdinaryPolygonalDrawing H) {x : EuclideanSpace ℝ (Fin 2)}
    (hx₁ : x ∈ (D.edgeArc g₁).relativeInterior) (hx₂ : x ∈ (D.edgeArc g₂).relativeInterior)
    (h12 : g₁ ≠ g₂) (hdisj : ∀ v, v ∈ g₁.1 → v ∉ g₂.1) (hG : Good D) :
    Good (Resolve.drawing D hx₁ hx₂ h12 hdisj) := by
  obtain ⟨hadj, hlens⟩ := hG
  obtain ⟨D1, hD1⟩ : ∃ D1, D1 = Resolve.drawing D hx₁ hx₂ h12 hdisj := ⟨_, rfl⟩
  rw [← hD1]
  have harc : ∀ g, D1.edgeArc g = arc D g₁ g₂ hx₁ hx₂ g := by intro g; rw [hD1]; rfl
  have key : ∀ {e₁ e₂ : E' g₁ g₂}, e₁ ≠ e₂ → ∀ {p : EuclideanSpace ℝ (Fin 2)},
      p ∈ (D1.edgeArc e₁).relativeInterior → p ∈ (D1.edgeArc e₂).relativeInterior →
      owner g₁ g₂ e₁ ≠ owner g₁ g₂ e₂ ∧ p ∈ (D.edgeArc (owner g₁ g₂ e₁)).relativeInterior ∧
        p ∈ (D.edgeArc (owner g₁ g₂ e₂)).relativeInterior ∧ p ≠ x := by
    intro e₁ e₂ hne p r1 r2
    rw [harc] at r1 r2
    have a1 := arc_relint D hx₁ hx₂ h12 e₁ r1
    have a2 := arc_relint D hx₁ hx₂ h12 e₂ r2
    refine ⟨fun ho => ?_, a1.1, a2.1, fun h => a1.2 (by rw [h]; rfl)⟩
    exact Set.disjoint_left.mp (same_owner D hx₁ hx₂ h12 hne ho).2 r1 r2
  refine ⟨?_, ?_⟩
  · apply adj_zero_of
    intro p _ e₁ e₂ hne v hv1 hv2 r1 r2
    obtain ⟨ho, q1, q2, hpx⟩ := key hne r1 r2
    rcases v with _ | w
    · rcases none_owner hv1 with o1 | o1 <;> rcases none_owner hv2 with o2 | o2 <;>
        rw [o1] at ho q1 <;> rw [o2] at ho q2 <;> try exact ho rfl
      · exact hpx (hlens _ _ h12 _ _ hx₁ hx₂ q1 q2).symm
      · exact hpx (hlens _ _ h12 _ _ hx₁ hx₂ q2 q1).symm
    · exact Unresolve.no_adj_gen D hadj ho (some_mem_owner hv1) (some_mem_owner hv2) q1 q2
  · intro e₁ e₂ hne p q p1 p2 q1 q2
    obtain ⟨ho, p1', p2', -⟩ := key hne p1 p2
    obtain ⟨-, q1', q2', -⟩ := key hne q1 q2
    exact hlens _ _ ho _ _ p1' p2' q1' q2'


#print axioms OMA.AlbertsonFoundations.PlanarizeGood.good_resolve

lemma exists_partner {w : W} (hw : w ∈ g₁.1 ∨ w ∈ g₂.1) :
    ∃ u, H.Adj w u ∧ (s(w, u) = g₁.1 ∨ s(w, u) = g₂.1) := by
  rcases hw with hw | hw
  · obtain ⟨u, hu⟩ := Sym2.mem_iff_exists.mp hw
    have := SimpleGraph.mem_edgeFinset.mp g₁.2
    rw [hu] at this
    exact ⟨u, this, Or.inl hu.symm⟩
  · obtain ⟨u, hu⟩ := Sym2.mem_iff_exists.mp hw
    have := SimpleGraph.mem_edgeFinset.mp g₂.2
    rw [hu] at this
    exact ⟨u, this, Or.inr hu.symm⟩

/-- Old vertices keep their degree. -/
lemma degree_some (hdisj : ∀ v, v ∈ g₁.1 → v ∉ g₂.1) (w : W) :
    (H' H g₁.1 g₂.1).degree (some w) = H.degree w := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  have hmem : ∀ {o}, o ∈ (H' H g₁.1 g₂.1).neighborFinset (some w) → o = none →
      w ∈ g₁.1 ∨ w ∈ g₂.1 := by
    intro o ho h; subst h
    rw [SimpleGraph.mem_neighborFinset] at ho
    exact H'_adj_none.mp ho.symm
  refine Finset.card_bij (fun o ho => match o, ho with
    | some u, _ => u
    | none, ho => Classical.choose (exists_partner (hmem ho rfl))) ?_ ?_ ?_
  · rintro (_ | u) ho
    · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (Classical.choose_spec (exists_partner (hmem ho rfl))).1
    · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp ho).1
  · rintro (_ | u) ho (_ | v) ho' h
    · rfl
    · have hp := Classical.choose_spec (exists_partner (hmem ho rfl))
      have hv := ((SimpleGraph.mem_neighborFinset _ _ _).mp ho')
      simp only at h
      rw [← h] at hv
      rcases hp.2 with h' | h'
      · exact (hv.2.1 h').elim
      · exact (hv.2.2 h').elim
    · have hp := Classical.choose_spec (exists_partner (hmem ho' rfl))
      have hv := ((SimpleGraph.mem_neighborFinset _ _ _).mp ho)
      simp only at h
      rw [h] at hv
      rcases hp.2 with h' | h'
      · exact (hv.2.1 h').elim
      · exact (hv.2.2 h').elim
    · simp only at h; rw [h]
  · intro u hu
    rw [SimpleGraph.mem_neighborFinset] at hu
    by_cases hg : s(w, u) = g₁.1 ∨ s(w, u) = g₂.1
    · have hw : w ∈ g₁.1 ∨ w ∈ g₂.1 := by
        rcases hg with h | h
        · exact Or.inl (h ▸ Sym2.mem_mk_left _ _)
        · exact Or.inr (h ▸ Sym2.mem_mk_left _ _)
      have ho : none ∈ (H' H g₁.1 g₂.1).neighborFinset (some w) :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (H'_adj_none.mpr hw).symm
      refine ⟨none, ho, ?_⟩
      simp only
      have hp := (Classical.choose_spec (exists_partner (hmem ho rfl))).2
      set p := Classical.choose (exists_partner (hmem ho rfl))
      rcases hp with h1 | h1 <;> rcases hg with h2 | h2
      · exact Sym2.congr_right.mp (h1.trans h2.symm)
      · exact (hdisj w (h1 ▸ Sym2.mem_mk_left _ _) (h2 ▸ Sym2.mem_mk_left _ _)).elim
      · exact (hdisj w (h2 ▸ Sym2.mem_mk_left _ _) (h1 ▸ Sym2.mem_mk_left _ _)).elim
      · exact Sym2.congr_right.mp (h1.trans h2.symm)
    · simp only [not_or] at hg
      exact ⟨some u, (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨hu, hg.1, hg.2⟩, rfl⟩

/-- The new vertex has degree 4. -/
lemma degree_none (hdisj : ∀ v, v ∈ g₁.1 → v ∉ g₂.1) :
    (H' H g₁.1 g₂.1).degree none = 4 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have e1 := e_eq g₁
  have e2 := e_eq g₂
  have h : (H' H g₁.1 g₂.1).neighborFinset none =
      {some (eu g₁), some (ev g₁), some (eu g₂), some (ev g₂)} := by
    ext o
    rw [SimpleGraph.mem_neighborFinset]
    rcases o with _ | v
    · simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, iff_false]
      exact (H' H g₁.1 g₂.1).loopless.irrefl _
    · rw [H'_adj_none, e1, e2, Sym2.mem_iff, Sym2.mem_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq, or_assoc]
  rw [h]
  have a1 : eu g₁ ≠ ev g₁ := (e_adj g₁).ne
  have a2 : eu g₂ ≠ ev g₂ := (e_adj g₂).ne
  have d1 := hdisj (eu g₁) (Unresolve.eu_mem g₁)
  have d2 := hdisj (ev g₁) (Unresolve.ev_mem g₁)
  have c1 : eu g₁ ≠ eu g₂ := fun h => d1 (h ▸ Unresolve.eu_mem g₂)
  have c2 : eu g₁ ≠ ev g₂ := fun h => d1 (h ▸ Unresolve.ev_mem g₂)
  have c3 : ev g₁ ≠ eu g₂ := fun h => d2 (h ▸ Unresolve.eu_mem g₂)
  have c4 : ev g₁ ≠ ev g₂ := fun h => d2 (h ▸ Unresolve.ev_mem g₂)
  rw [Finset.card_insert_of_notMem (by simp [a1, c1, c2]),
    Finset.card_insert_of_notMem (by simp [c3, c4]),
    Finset.card_insert_of_notMem (by simp [a2]), Finset.card_singleton]

/-- **Full planarization of a good drawing.** -/
theorem planarize : ∀ (N : ℕ) (W : Type u) [Fintype W] (H : SimpleGraph W) [Fintype H.edgeSet]
    (D : OrdinaryPolygonalDrawing H), D.crossingSet.card = N → Good D →
    ∃ (W' : Type u) (_ : Fintype W') (P : SimpleGraph W') (_ : Fintype P.edgeSet)
      (DP : OrdinaryPolygonalDrawing P) (ι : W ↪ W'),
      DP.crossingSet = ∅ ∧ Fintype.card W' = Fintype.card W + N ∧
      (∀ w, P.degree (ι w) = H.degree w) ∧ (∀ w', w' ∉ Set.range ι → P.degree w' = 4) := by
  intro N
  induction N with
  | zero =>
    intro W _ H _ D hN _
    exact ⟨W, inferInstance, H, inferInstance, D, Function.Embedding.refl W,
      Finset.card_eq_zero.mp hN, rfl, fun _ => rfl, fun w' h => (h ⟨w', rfl⟩).elim⟩
  | succ N ih =>
    intro W _ H _ D hN hG
    obtain ⟨x, hx⟩ : D.crossingSet.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e, f, hef, hx₁, hx₂⟩ := (D.crossingSet_spec x).mp hx
    have hdisj : ∀ v, v ∈ e.1 → v ∉ f.1 := fun v hv hv' =>
      Unresolve.no_adj_gen D hG.1 hef hv hv' hx₁ hx₂
    obtain ⟨D1, hD1⟩ : ∃ D1, D1 = Resolve.drawing D hx₁ hx₂ hef hdisj := ⟨_, rfl⟩
    have hc1 : D1.crossingSet.card = N := by
      have : D1.crossingSet = D.crossingSet.erase x := by rw [hD1]; rfl
      rw [this, Finset.card_erase_of_mem hx]; omega
    have hG1 : Good D1 := hD1 ▸ good_resolve D hx₁ hx₂ hef hdisj hG
    obtain ⟨W', i1, P, i2, DP, ι, hcs, hcard, hdeg, hdeg4⟩ := ih (Option W) _ D1 hc1 hG1
    refine ⟨W', i1, P, i2, DP, (Function.Embedding.some).trans ι, hcs, ?_, ?_, ?_⟩
    · rw [hcard, Fintype.card_option]; ring
    · intro w
      rw [Function.Embedding.trans_apply, Function.Embedding.some_apply, hdeg]
      convert degree_some hdisj w
    · intro w' hw'
      by_cases hr : w' ∈ Set.range ι
      · obtain ⟨o, rfl⟩ := hr
        rcases o with _ | w
        · rw [hdeg]; convert degree_none hdisj
        · exact (hw' ⟨w, rfl⟩).elim
      · exact hdeg4 w' hr

/-- Edge count of a planarization (handshake). -/
lemma planar_edges {W W' : Type u} [Fintype W] [Fintype W'] {H : SimpleGraph W} {P : SimpleGraph W'}
    [Fintype H.edgeSet] [Fintype P.edgeSet] (ι : W ↪ W') {N : ℕ}
    (hcard : Fintype.card W' = Fintype.card W + N)
    (hdeg : ∀ w, P.degree (ι w) = H.degree w) (hdeg4 : ∀ w', w' ∉ Set.range ι → P.degree w' = 4) :
    P.edgeFinset.card = H.edgeFinset.card + 2 * N := by
  have hP := P.sum_degrees_eq_twice_card_edges
  have hH := H.sum_degrees_eq_twice_card_edges
  rw [← Finset.sum_add_sum_compl (Finset.univ.map ι)] at hP
  rw [Finset.sum_map] at hP
  simp only [hdeg] at hP
  have hc : ∀ w' ∈ (Finset.univ.map ι)ᶜ, P.degree w' = 4 := by
    intro w' hw'
    apply hdeg4
    rintro ⟨w, rfl⟩
    simp at hw'
  rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_compl, Finset.card_map] at hP
  simp only [Finset.card_univ, hcard, smul_eq_mul] at hP
  rw [show ∀ inst, @SimpleGraph.edgeFinset W' P inst = P.edgeFinset from
    fun _ => by congr; exact Subsingleton.elim _ _] at hP
  rw [show ∀ inst, @SimpleGraph.edgeFinset W H inst = H.edgeFinset from
    fun _ => by congr; exact Subsingleton.elim _ _] at hH
  omega

/-- Every graph has a planarization of a crossing-minimal good drawing: a plane graph with the
original vertices (degrees kept) plus `CrossingNumber G` new vertices of degree 4. -/
theorem planarize_minimal {V : Type u} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    ∃ (W' : Type u) (_ : Fintype W') (P : SimpleGraph W') (_ : Fintype P.edgeSet)
      (DP : OrdinaryPolygonalDrawing P) (ι : V ↪ W'),
      DP.crossingSet = ∅ ∧ Fintype.card W' = Fintype.card V + CrossingNumber G ∧
      (∀ v, P.degree (ι v) = G.degree v) ∧ (∀ w', w' ∉ Set.range ι → P.degree w' = 4) ∧
      P.edgeFinset.card = G.edgeFinset.card + 2 * CrossingNumber G := by
  obtain ⟨D, hD, -⟩ := NoAdjacentMinimalDrawing G
  obtain ⟨W', i1, P, i2, DP, ι, hcs, hcard, hdeg, hdeg4⟩ :=
    planarize _ V G D hD (good_of_minimal D hD)
  exact ⟨W', i1, P, i2, DP, ι, hcs, hcard, hdeg, hdeg4, planar_edges ι hcard hdeg hdeg4⟩

end OMA.AlbertsonFoundations.PlanarizeGood

#print axioms OMA.AlbertsonFoundations.PlanarizeGood.planarize
#print axioms OMA.AlbertsonFoundations.PlanarizeGood.planarize_minimal
