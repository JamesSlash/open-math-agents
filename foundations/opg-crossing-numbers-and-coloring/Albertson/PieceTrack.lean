import Albertson.PlanarizeGood

/-!
# Piece tracking through planarization (blocker 3, part 2)

We planarize a good drawing `D` of `G` one crossing at a time, keeping a map `own` from the
current edges (pieces) to the edges of `G`, plus invariants (`PState`). At the end the drawing is
plane and

* every piece at a real vertex `v` is owned by an edge at `v`, and different pieces at `v` have
  different owners;
* every dummy vertex carries exactly two pieces of each of two distinct, vertex-disjoint edges
  of `G`, and nothing else;
* the pieces of `g` number exactly `1 + #(crossings on g)`, so a `k`-planar edge splits into at most
  `k + 1` pieces.
-/

set_option linter.unusedSectionVars false

open Classical Finset
noncomputable section

universe u

namespace OMA.AlbertsonFoundations.PieceTrack

open Resolve Density1 KPlanar PlanarizeGood

section Owner

variable {W : Type*} [Fintype W] {H : SimpleGraph W} [Fintype H.edgeSet] {g₁ g₂ : H.edgeFinset}

lemma owner_of_map (f : H.edgeFinset) (hf : f.1.map some ∈ E' g₁ g₂) :
    owner g₁ g₂ ⟨f.1.map some, hf⟩ = f := by
  have hn : ¬ IsNew (⟨f.1.map some, hf⟩ : E' g₁ g₂).1 := by
    intro h; exact none_not_mem_map _ (isNew_iff_none.mp h)
  rw [owner_old hn]
  exact Subtype.ext (map_some_inj (oldE_spec hn).2.2).symm

lemma owner_N (h12 : g₁ ≠ g₂) (hdisj : ∀ v, v ∈ g₁.1 → v ∉ g₂.1) {u : W}
    (hu : u ∈ g₁.1 ∨ u ∈ g₂.1) :
    owner g₁ g₂ (Unresolve.N u hu) = if u ∈ g₁.1 then g₁ else g₂ := by
  have hn : IsNew (Unresolve.N (g₁ := g₁) (g₂ := g₂) u hu).1 := ⟨u, rfl⟩
  unfold owner; rw [dif_pos hn, nu_eq' hn rfl]

lemma owner_old_ne {e : E' g₁ g₂} (hn : ¬ IsNew e.1) : owner g₁ g₂ e ≠ g₁ ∧ owner g₁ g₂ e ≠ g₂ := by
  rw [owner_old hn]
  obtain ⟨h1, h2, -⟩ := oldE_spec hn
  exact ⟨fun h => h1 (congrArg Subtype.val h), fun h => h2 (congrArg Subtype.val h)⟩

/-- Pieces through a common old vertex with the same owner coincide. -/
lemma owner_inj_at {e₁ e₂ : E' g₁ g₂} {w : W} (h1 : some w ∈ e₁.1) (h2 : some w ∈ e₂.1)
    (ho : owner g₁ g₂ e₁ = owner g₁ g₂ e₂) : e₁ = e₂ := by
  by_cases n1 : IsNew e₁.1 <;> by_cases n2 : IsNew e₂.1
  · apply Subtype.ext
    have a1 := nu_spec n1; have a2 := nu_spec n2
    rw [a1] at h1 ⊢; rw [a2] at h2 ⊢
    rcases Sym2.mem_iff.mp h1 with h | h; · cases h
    rcases Sym2.mem_iff.mp h2 with h' | h'; · cases h'
    rw [← h, ← h']
  · rcases owner_new n1 with h | h <;> rw [h] at ho
    · exact ((owner_old_ne n2).1 ho.symm).elim
    · exact ((owner_old_ne n2).2 ho.symm).elim
  · rcases owner_new n2 with h | h <;> rw [h] at ho
    · exact ((owner_old_ne n1).1 ho).elim
    · exact ((owner_old_ne n1).2 ho).elim
  · rw [owner_old n1, owner_old n2] at ho
    apply Subtype.ext
    rw [(oldE_spec n1).2.2, (oldE_spec n2).2.2, ho]

/-- Every edge through `w` is the owner of a piece through `some w`. -/
lemma owner_surj_at (h12 : g₁ ≠ g₂) (hdisj : ∀ v, v ∈ g₁.1 → v ∉ g₂.1) {f : H.edgeFinset}
    {w : W} (hw : w ∈ f.1) : ∃ e : E' g₁ g₂, some w ∈ e.1 ∧ owner g₁ g₂ e = f := by
  by_cases hg : f = g₁ ∨ f = g₂
  · have hu : w ∈ g₁.1 ∨ w ∈ g₂.1 := Unresolve.mem_g hg hw
    refine ⟨Unresolve.N w hu, Sym2.mem_mk_right _ _, ?_⟩
    rw [owner_N h12 hdisj]
    rcases hg with rfl | rfl
    · rw [if_pos hw]
    · rw [if_neg (fun h => hdisj w h hw)]
  · exact ⟨⟨_, Unresolve.map_mem f hg⟩, Sym2.mem_map.mpr ⟨w, hw, rfl⟩, owner_of_map f _⟩

/-- The pieces owned by `g₁`. -/
lemma owner_eq_g₁ (h12 : g₁ ≠ g₂) (hdisj : ∀ v, v ∈ g₁.1 → v ∉ g₂.1) (e : E' g₁ g₂) :
    owner g₁ g₂ e = g₁ ↔ ∃ u ∈ g₁.1, e.1 = s(none, some u) := by
  constructor
  · intro ho
    by_cases hn : IsNew e.1
    · refine ⟨nu hn, ?_, nu_spec hn⟩
      unfold owner at ho; rw [dif_pos hn] at ho
      split_ifs at ho with h
      · exact h
      · exact (h12 ho.symm).elim
    · exact ((owner_old_ne hn).1 ho).elim
  · rintro ⟨u, hu, he⟩
    have hn : IsNew e.1 := ⟨u, he⟩
    unfold owner; rw [dif_pos hn, nu_eq' hn he, if_pos hu]

lemma owner_eq_g₂ (h12 : g₁ ≠ g₂) (hdisj : ∀ v, v ∈ g₁.1 → v ∉ g₂.1) (e : E' g₁ g₂) :
    owner g₁ g₂ e = g₂ ↔ ∃ u ∈ g₂.1, e.1 = s(none, some u) := by
  constructor
  · intro ho
    by_cases hn : IsNew e.1
    · refine ⟨nu hn, ?_, nu_spec hn⟩
      unfold owner at ho; rw [dif_pos hn] at ho
      split_ifs at ho with h
      · exact (h12 ho).elim
      · exact (nu_mem hn).resolve_left h
    · exact ((owner_old_ne hn).2 ho).elim
  · rintro ⟨u, hu, he⟩
    have hn : IsNew e.1 := ⟨u, he⟩
    unfold owner; rw [dif_pos hn, nu_eq' hn he, if_neg (fun h => hdisj u h hu)]

/-- The set of pieces owned by `f`. -/
lemma owner_fiber (h12 : g₁ ≠ g₂) (hdisj : ∀ v, v ∈ g₁.1 → v ∉ g₂.1) (f : H.edgeFinset) :
    (univ.filter fun e : E' g₁ g₂ => owner g₁ g₂ e = f).card = if f = g₁ ∨ f = g₂ then 2 else 1 := by
  split_ifs with hg
  · have key : ∀ e : E' g₁ g₂, owner g₁ g₂ e = f ↔ ∃ u ∈ f.1, e.1 = s(none, some u) := by
      rcases hg with rfl | rfl
      · exact owner_eq_g₁ h12 hdisj
      · exact owner_eq_g₂ h12 hdisj
    rw [card_eq_two]
    have ha := Unresolve.mem_g hg (Unresolve.eu_mem f)
    have hb := Unresolve.mem_g hg (Unresolve.ev_mem f)
    refine ⟨Unresolve.N _ ha, Unresolve.N _ hb, ?_, ?_⟩
    · intro h
      have := congrArg Subtype.val h
      simp only [Unresolve.N] at this
      rcases Sym2.eq_iff.mp this with ⟨-, h'⟩ | ⟨h', -⟩
      · exact Unresolve.eu_ne_ev f (Option.some.inj h')
      · cases h'
    · ext e
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, key]
      constructor
      · rintro ⟨u, hu, he⟩
        rw [e_eq f] at hu
        rcases Sym2.mem_iff.mp hu with rfl | rfl
        · left; exact Subtype.ext he
        · right; exact Subtype.ext he
      · rintro (rfl | rfl)
        · exact ⟨_, Unresolve.eu_mem f, rfl⟩
        · exact ⟨_, Unresolve.ev_mem f, rfl⟩
  · rw [card_eq_one]
    refine ⟨⟨_, Unresolve.map_mem f hg⟩, ?_⟩
    ext e
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro ho
      by_cases hn : IsNew e.1
      · rcases owner_new hn with h | h
        · exact (hg (Or.inl (ho.symm.trans h))).elim
        · exact (hg (Or.inr (ho.symm.trans h))).elim
      · rw [owner_old hn] at ho
        exact Subtype.ext ((oldE_spec hn).2.2.trans (by rw [ho]))
    · rintro rfl; exact owner_of_map f _

end Owner


section Cr

variable {W : Type*} [Fintype W] {H : SimpleGraph W} [Fintype H.edgeSet]
  (D : OrdinaryPolygonalDrawing H) {x : EuclideanSpace ℝ (Fin 2)} {g₁ g₂ : H.edgeFinset}
  (hx₁ : x ∈ (D.edgeArc g₁).relativeInterior) (hx₂ : x ∈ (D.edgeArc g₂).relativeInterior)
  (h12 : g₁ ≠ g₂) (hdisj : ∀ v, v ∈ g₁.1 → v ∉ g₂.1)

/-- The crossings on the pieces of `f` are those of `f`, minus `x`; pieces count once each. -/
lemma piece_sum (D1 : OrdinaryPolygonalDrawing (H' H g₁.1 g₂.1))
    (hD1 : D1 = Resolve.drawing D hx₁ hx₂ h12 hdisj) (f : H.edgeFinset) :
    ∑ e ∈ univ.filter (fun e : E' g₁ g₂ => owner g₁ g₂ e = f), (1 + (edgeCrossings D1 e).card) =
      1 + (edgeCrossings D f).card := by
  have harc : ∀ g, D1.edgeArc g = arc D g₁ g₂ hx₁ hx₂ g := by intro g; rw [hD1]; rfl
  have hcs : D1.crossingSet = D.crossingSet.erase x := by rw [hD1]; rfl
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, owner_fiber h12 hdisj]
  have hU : (univ.filter fun e : E' g₁ g₂ => owner g₁ g₂ e = f).biUnion (edgeCrossings D1) =
      (edgeCrossings D f).erase x := by
    ext p
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_erase, edgeCrossings]
    constructor
    · rintro ⟨e, rfl, hp, hr⟩
      rw [hcs, mem_erase] at hp
      rw [harc] at hr
      exact ⟨hp.1, hp.2, (arc_relint D hx₁ hx₂ h12 e hr).1⟩
    · rintro ⟨hpx, hp, hr⟩
      obtain ⟨e, ho, he⟩ := lift D hx₁ hx₂ h12 hdisj f hr hpx
      exact ⟨e, ho, by rw [hcs]; exact mem_erase.mpr ⟨hpx, hp⟩, by rw [harc]; exact he⟩
  have hdis : Set.PairwiseDisjoint
      (↑(univ.filter fun e : E' g₁ g₂ => owner g₁ g₂ e = f)) (edgeCrossings D1) := by
    intro e₁ h1 e₂ h2 hne
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at h1 h2
    have hd := (same_owner D hx₁ hx₂ h12 hne (h1.trans h2.symm)).2
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    simp only [edgeCrossings, mem_filter, harc] at hp1 hp2
    exact Set.disjoint_left.mp hd hp1.2 hp2.2
  rw [← card_biUnion hdis, hU]
  split_ifs with hg
  · have hx : x ∈ edgeCrossings D f := by
      unfold edgeCrossings
      rw [mem_filter]
      refine ⟨(D.crossingSet_spec x).mpr ⟨g₁, g₂, h12, hx₁, hx₂⟩, ?_⟩
      rcases hg with rfl | rfl
      · exact hx₁
      · exact hx₂
    have := card_erase_add_one hx
    omega
  · have hx : x ∉ edgeCrossings D f := by
      unfold edgeCrossings
      rw [mem_filter]
      rintro ⟨-, hr⟩
      exact x_not_old D hx₁ hx₂ h12 f (fun h => hg (Or.inl (Subtype.ext h)))
        (fun h => hg (Or.inr (Subtype.ext h))) hr
    rw [erase_eq_of_notMem hx]

/-- Resolving a crossing does not change the drawn point set. -/
lemma image_resolve :
    OrdinaryDrawingImage _ (Resolve.drawing D hx₁ hx₂ h12 hdisj) = OrdinaryDrawingImage H D := by
  ext p
  unfold OrdinaryDrawingImage
  simp only [Set.mem_union, Set.mem_range, Set.mem_iUnion]
  constructor
  · rintro (⟨w, rfl⟩ | ⟨e, he⟩)
    · rcases w with _ | w
      · exact Or.inr ⟨g₁, (PA.mem_carrier_iff _).mpr (Or.inl hx₁)⟩
      · exact Or.inl ⟨w, rfl⟩
    · exact Or.inr ⟨_, arc_carrier D hx₁ hx₂ e he⟩
  · rintro (⟨w, rfl⟩ | ⟨f, hf⟩)
    · exact Or.inl ⟨some w, rfl⟩
    · obtain ⟨u, v, -, -, hs, ht⟩ := ends D f
      rcases (PA.mem_carrier_iff _).mp hf with hr | rfl | rfl
      · by_cases hpx : p = x
        · exact Or.inl ⟨none, hpx.symm⟩
        · obtain ⟨e, -, he⟩ := lift D hx₁ hx₂ h12 hdisj f hr hpx
          exact Or.inr ⟨e, (PA.mem_carrier_iff _).mpr (Or.inl he)⟩
      · exact Or.inl ⟨some u, hs.symm⟩
      · exact Or.inl ⟨some v, ht.symm⟩

end Cr


/-- A partial planarization of a good drawing `D` of `G`, with piece owners. -/
structure PState {V : Type u} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (D : OrdinaryPolygonalDrawing G) where
  W : Type u
  [fW : Fintype W]
  H : SimpleGraph W
  [fH : Fintype H.edgeSet]
  DH : OrdinaryPolygonalDrawing H
  ι : V ↪ W
  own : H.edgeFinset → G.edgeFinset
  good : Good DH
  cs_sub : DH.crossingSet ⊆ D.crossingSet
  relint_sub : ∀ e, (DH.edgeArc e).relativeInterior ⊆ (D.edgeArc (own e)).relativeInterior
  real_mem : ∀ v (e : H.edgeFinset), ι v ∈ e.1 → v ∈ (own e).1
  real_inj : ∀ v (e₁ e₂ : H.edgeFinset), ι v ∈ e₁.1 → ι v ∈ e₂.1 → own e₁ = own e₂ → e₁ = e₂
  same_disj : ∀ e₁ e₂ : H.edgeFinset, e₁ ≠ e₂ → own e₁ = own e₂ →
    Disjoint (DH.edgeArc e₁).relativeInterior (DH.edgeArc e₂).relativeInterior
  dummy : ∀ w, w ∉ Set.range ι → ∃ g h : G.edgeFinset, g ≠ h ∧ (∀ v ∈ g.1, v ∉ h.1) ∧
    (∀ e : H.edgeFinset, w ∈ e.1 → own e = g ∨ own e = h) ∧
    (univ.filter fun e : H.edgeFinset => w ∈ e.1 ∧ own e = g).card = 2 ∧
    (univ.filter fun e : H.edgeFinset => w ∈ e.1 ∧ own e = h).card = 2
  deg_real : ∀ v, H.degree (ι v) = G.degree v
  deg_dummy : ∀ w, w ∉ Set.range ι → H.degree w = 4
  card_W : Fintype.card W + DH.crossingSet.card = Fintype.card V + D.crossingSet.card
  fiber : ∀ g, ∑ e ∈ univ.filter (fun e => own e = g), (1 + (edgeCrossings DH e).card) =
    1 + (edgeCrossings D g).card
  vp_real : ∀ v, DH.vertexPlacement (ι v) = D.vertexPlacement v
  img : OrdinaryDrawingImage H DH = OrdinaryDrawingImage G D
  conn : G.Connected → H.Connected
  dummy_pos : ∀ w, w ∉ Set.range ι → ∀ e : H.edgeFinset, w ∈ e.1 →
    DH.vertexPlacement w ∈ (D.edgeArc (own e)).relativeInterior

attribute [instance] PState.fW PState.fH

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
  {D : OrdinaryPolygonalDrawing G}

/-- The initial state: nothing resolved yet. -/
def PState.init (hG : Good D) : PState G D where
  W := V
  H := G
  DH := D
  ι := Function.Embedding.refl V
  own := id
  good := hG
  cs_sub := subset_rfl
  relint_sub := fun _ => subset_rfl
  real_mem := fun _ _ h => h
  real_inj := fun _ _ _ _ _ h => h
  same_disj := fun _ _ hne h => (hne h).elim
  dummy := fun w hw => (hw ⟨w, rfl⟩).elim
  deg_real := fun _ => rfl
  deg_dummy := fun w hw => (hw ⟨w, rfl⟩).elim
  card_W := rfl
  fiber := by
    intro g
    rw [show (univ.filter fun e : G.edgeFinset => id e = g) = {g} by ext; simp, sum_singleton]
  vp_real := fun _ => rfl
  img := rfl
  conn := id
  dummy_pos := fun w hw => (hw ⟨w, rfl⟩).elim


/-- One resolution step preserves the invariants. -/
theorem PState.step (hG : Good D) (S : PState G D) (hne : S.DH.crossingSet.Nonempty) :
    ∃ S' : PState G D, S'.DH.crossingSet.card + 1 = S.DH.crossingSet.card := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨g₁, g₂, h12, hx₁, hx₂⟩ := (S.DH.crossingSet_spec x).mp hx
  have hdisj : ∀ v, v ∈ g₁.1 → v ∉ g₂.1 := fun v hv hv' =>
    Unresolve.no_adj_gen S.DH S.good.1 h12 hv hv' hx₁ hx₂
  obtain ⟨D1, hD1⟩ : ∃ D1, D1 = Resolve.drawing S.DH hx₁ hx₂ h12 hdisj := ⟨_, rfl⟩
  have harc : ∀ g, D1.edgeArc g = arc S.DH g₁ g₂ hx₁ hx₂ g := by intro g; rw [hD1]; rfl
  have hcs : D1.crossingSet = S.DH.crossingSet.erase x := by rw [hD1]; rfl
  have hgood : Good D1 := hD1 ▸ good_resolve S.DH hx₁ hx₂ h12 hdisj S.good
  have hrel : ∀ e : E' g₁ g₂, (D1.edgeArc e).relativeInterior ⊆
      (S.DH.edgeArc (owner g₁ g₂ e)).relativeInterior := by
    intro e p hp; rw [harc] at hp; exact (arc_relint S.DH hx₁ hx₂ h12 e hp).1
  let own' : E' g₁ g₂ → G.edgeFinset := fun e => S.own (owner g₁ g₂ e)
  -- the two owners at the new vertex
  have hG12 : S.own g₁ ≠ S.own g₂ := fun h =>
    Set.disjoint_left.mp (S.same_disj g₁ g₂ h12 h) hx₁ hx₂
  have hGdisj : ∀ v ∈ (S.own g₁).1, v ∉ (S.own g₂).1 := fun v hv hv' =>
    Unresolve.no_adj_gen D hG.1 hG12 hv hv' (S.relint_sub g₁ hx₁) (S.relint_sub g₂ hx₂)
  -- counting pieces through an old vertex
  have hcount : ∀ (w : S.W) (g : G.edgeFinset),
      (univ.filter fun e : E' g₁ g₂ => some w ∈ e.1 ∧ own' e = g).card =
        (univ.filter fun f : S.H.edgeFinset => w ∈ f.1 ∧ S.own f = g).card := by
    intro w g
    refine card_bij (fun e _ => owner g₁ g₂ e) ?_ ?_ ?_
    · intro e he
      simp only [mem_filter, mem_univ, true_and] at he ⊢
      exact ⟨some_mem_owner he.1, he.2⟩
    · intro a ha b hb h
      simp only [mem_filter, mem_univ, true_and] at ha hb
      exact owner_inj_at ha.1 hb.1 h
    · intro f hf
      simp only [mem_filter, mem_univ, true_and] at hf ⊢
      obtain ⟨e, he, ho⟩ := owner_surj_at h12 hdisj hf.1
      exact ⟨e, ⟨he, by simp only [own']; rw [ho]; exact hf.2⟩, ho⟩
  refine ⟨{
    W := Option S.W
    H := H' S.H g₁.1 g₂.1
    DH := D1
    ι := S.ι.trans Function.Embedding.some
    own := own'
    good := hgood
    cs_sub := by rw [hcs]; exact (erase_subset _ _).trans S.cs_sub
    relint_sub := fun e => (hrel e).trans (S.relint_sub _)
    real_mem := fun v e he => S.real_mem v _ (some_mem_owner he)
    real_inj := fun v e₁ e₂ h1 h2 ho =>
      owner_inj_at h1 h2 (S.real_inj v _ _ (some_mem_owner h1) (some_mem_owner h2) ho)
    same_disj := by
      intro e₁ e₂ hne ho
      by_cases ho' : owner g₁ g₂ e₁ = owner g₁ g₂ e₂
      · have := (same_owner S.DH hx₁ hx₂ h12 hne ho').2
        rw [harc, harc]; exact this
      · exact (S.same_disj _ _ ho' ho).mono (hrel e₁) (hrel e₂)
    dummy := by
      intro w hw
      rcases w with _ | w
      · refine ⟨S.own g₁, S.own g₂, hG12, hGdisj, ?_, ?_, ?_⟩
        · intro e he
          rcases none_owner he with h | h
          · left; simp only [own']; rw [h]
          · right; simp only [own']; rw [h]
        · have hf := owner_fiber h12 hdisj g₁
          rw [if_pos (Or.inl rfl)] at hf
          rw [← hf]
          congr 1; ext e
          simp only [mem_filter, mem_univ, true_and, own']
          constructor
          · rintro ⟨he, ho⟩
            rcases none_owner he with h | h
            · exact h
            · rw [h] at ho; exact (hG12 ho.symm).elim
          · intro h
            obtain ⟨u, -, hu⟩ := (owner_eq_g₁ h12 hdisj e).mp h
            exact ⟨by rw [hu]; exact Sym2.mem_mk_left _ _, by rw [h]⟩
        · have hf := owner_fiber h12 hdisj g₂
          rw [if_pos (Or.inr rfl)] at hf
          rw [← hf]
          congr 1; ext e
          simp only [mem_filter, mem_univ, true_and, own']
          constructor
          · rintro ⟨he, ho⟩
            rcases none_owner he with h | h
            · rw [h] at ho; exact (hG12 ho).elim
            · exact h
          · intro h
            obtain ⟨u, -, hu⟩ := (owner_eq_g₂ h12 hdisj e).mp h
            exact ⟨by rw [hu]; exact Sym2.mem_mk_left _ _, by rw [h]⟩
      · have hw' : w ∉ Set.range S.ι := by
          rintro ⟨v, rfl⟩; exact hw ⟨v, rfl⟩
        obtain ⟨g, h, hgh, hd, hinc, c1, c2⟩ := S.dummy w hw'
        exact ⟨g, h, hgh, hd, fun e he => hinc _ (some_mem_owner he),
          by convert (hcount w g).trans c1, by convert (hcount w h).trans c2⟩
    deg_real := by
      intro v
      rw [← S.deg_real v]
      convert degree_some hdisj (S.ι v) using 2
      rfl
    deg_dummy := by
      intro w hw
      rcases w with _ | w
      · convert degree_none hdisj
      · have hw' : w ∉ Set.range S.ι := by
          rintro ⟨v, rfl⟩; exact hw ⟨v, rfl⟩
        rw [← S.deg_dummy w hw']
        convert degree_some hdisj w
    card_W := by
      have h1 := S.card_W
      have h2 : D1.crossingSet.card + 1 = S.DH.crossingSet.card := by
        rw [hcs]; exact card_erase_add_one hx
      rw [Fintype.card_option]; omega
    fiber := by
      intro g
      rw [← S.fiber g]
      rw [← sum_fiberwise_of_maps_to (s := univ.filter fun e : E' g₁ g₂ => own' e = g)
        (t := univ.filter fun f : S.H.edgeFinset => S.own f = g) (g := owner g₁ g₂)
        (fun e he => by simpa [own'] using he)]
      refine sum_congr rfl fun f hf => ?_
      rw [← piece_sum S.DH hx₁ hx₂ h12 hdisj D1 hD1 f]
      congr 1; ext e
      simp only [mem_filter, mem_univ, true_and, own'] at hf ⊢
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨by rw [h]; exact hf, h⟩
    vp_real := fun v => by rw [hD1]; exact S.vp_real v
    img := by rw [hD1, image_resolve]; exact S.img
    conn := fun hc => Density1.connected' (S.conn hc)
    dummy_pos := by
      intro w hw e he
      rw [hD1]
      rcases w with _ | w
      · show x ∈ _
        rcases none_owner he with h | h
        · simp only [own']; rw [h]; exact S.relint_sub g₁ hx₁
        · simp only [own']; rw [h]; exact S.relint_sub g₂ hx₂
      · have hw' : w ∉ Set.range S.ι := by
          rintro ⟨v, rfl⟩; exact hw ⟨v, rfl⟩
        exact S.dummy_pos w hw' _ (some_mem_owner he) }, ?_⟩
  show D1.crossingSet.card + 1 = _
  rw [hcs]; exact card_erase_add_one hx


theorem PState.run (hG : Good D) : ∀ (N : ℕ) (S : PState G D), S.DH.crossingSet.card = N →
    ∃ S' : PState G D, S'.DH.crossingSet = ∅ := by
  intro N
  induction N with
  | zero => intro S hS; exact ⟨S, card_eq_zero.mp hS⟩
  | succ N ih =>
    intro S hS
    obtain ⟨S', hS'⟩ := S.step hG (card_pos.mp (by omega))
    exact ih S' (by omega)

/-- **Planarization with piece tracking.** A good drawing `D` of `G` becomes a plane drawing of a
graph on `|V| + cr(D)` vertices. Real vertices keep their degrees and see each incident edge of
`G` exactly once. Every dummy vertex has degree 4 and carries two pieces of each of two distinct,
vertex-disjoint edges of `G`. Each edge `g` of `G` is cut into exactly `1 + #(crossings on g)`
pieces. -/
theorem planarize_track (hG : Good D) :
    ∃ S : PState G D, S.DH.crossingSet = ∅ ∧
      Fintype.card S.W = Fintype.card V + D.crossingSet.card ∧
      ∀ g, (univ.filter fun e => S.own e = g).card = 1 + (edgeCrossings D g).card := by
  obtain ⟨S, hS⟩ := PState.run hG _ (PState.init hG) rfl
  refine ⟨S, hS, by have := S.card_W; rw [hS, card_empty] at this; omega, fun g => ?_⟩
  rw [← S.fiber g]
  have : ∀ e, edgeCrossings S.DH e = ∅ := fun e => by
    unfold edgeCrossings; rw [hS, filter_empty]
  simp [this]

/-- In a `k`-planar good drawing every edge is cut into at most `k + 1` pieces. -/
theorem pieces_le (hG : Good D) {k : ℕ} (hk : IsKPlanar D k) :
    ∃ S : PState G D, S.DH.crossingSet = ∅ ∧
      Fintype.card S.W = Fintype.card V + D.crossingSet.card ∧
      ∀ g, (univ.filter fun e => S.own e = g).card ≤ k + 1 := by
  obtain ⟨S, h1, h2, h3⟩ := planarize_track hG
  exact ⟨S, h1, h2, fun g => by rw [h3]; have := hk g; omega⟩

end OMA.AlbertsonFoundations.PieceTrack

#print axioms OMA.AlbertsonFoundations.PieceTrack.planarize_track
#print axioms OMA.AlbertsonFoundations.PieceTrack.pieces_le
