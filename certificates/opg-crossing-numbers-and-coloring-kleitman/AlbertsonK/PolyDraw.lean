/-
# Bridge: Pegden's polygonal `CrossingNumber` equals the general `crossingNumber`

`polyArc_isArc`: the carrier of a `PolygonalArc` is an arc between its ends (via Begué's
`isArcBetween_poly`). `toDrawing`: an ordinary polygonal drawing is a `Drawing` (Statement.lean)
with `crossingCount = crossingSet.card` (no three edge interiors meet). With
`CrossingNumber_le_crossingNumber` (Bridge.lean) this gives `crossingNumber_eq`.
-/
import Albertson.Bridge
import Albertson.PlanarBridge
import Schoenflies.Graph.Redrawing

open Set Schoenflies OMA.S_opg_crossing_numbers_and_coloring

set_option linter.unusedSectionVars false

noncomputable section

namespace AlbertsonK

lemma mem_poly_iff : ∀ (l : List Plane), 2 ≤ l.length → ∀ z,
    (z ∈ poly l ↔ ∃ i, ∃ hi : i + 1 < l.length, z ∈ segment ℝ l[i] l[i + 1])
  | [], h => by simp at h
  | [_], h => by simp at h
  | u :: v :: rest, _ => fun z => by
    cases rest with
    | nil =>
      simp only [poly_cons_cons, poly_singleton, mem_union, mem_singleton_iff]
      constructor
      · rintro (h | h)
        · exact ⟨0, by simp, h⟩
        · exact ⟨0, by simp, by simp [h, right_mem_segment]⟩
      · rintro ⟨i, hi, h⟩
        have : i = 0 := by simp at hi; omega
        subst this; exact Or.inl h
    | cons w rest' =>
      rw [poly_cons_cons, mem_union, mem_poly_iff (v :: w :: rest') (by simp) z]
      constructor
      · rintro (h | ⟨i, hi, h⟩)
        · exact ⟨0, by simp, h⟩
        · exact ⟨i + 1, by simpa using hi, by simpa using h⟩
      · rintro ⟨i, hi, h⟩
        rcases i with _ | i
        · exact Or.inl h
        · exact Or.inr ⟨i, by simpa using hi, by simpa using h⟩

lemma isArcList_of : ∀ (l : List Plane), (∀ i (hi : i + 1 < l.length), l[i] ≠ l[i + 1]) →
    (∀ i j (hi : i + 1 < l.length) (hj : j + 1 < l.length), i < j →
      segment ℝ l[i] l[i + 1] ∩ segment ℝ l[j] l[j + 1] = if j = i + 1 then {l[j]} else ∅) →
    IsArcList l
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | u :: v :: rest, hne, hseg => by
    refine ⟨hne 0 (by simp), ?_, isArcList_of (v :: rest)
      (fun i hi => hne (i + 1) (by simp at hi ⊢; omega))
      (fun i j hi hj hij => by
        have := hseg (i + 1) (j + 1) (by simp at hi ⊢; omega) (by simp at hj ⊢; omega) (by omega)
        rw [if_congr (show j + 1 = i + 1 + 1 ↔ j = i + 1 by omega) rfl rfl] at this
        exact this)⟩
    ext z; constructor
    · rintro ⟨hz1, hz2⟩
      cases rest with
      | nil => simpa using hz2
      | cons w rest' =>
        obtain ⟨j, hj, hz⟩ := (mem_poly_iff (v :: w :: rest') (by simp) z).mp hz2
        have h0 := hseg 0 (j + 1) (by simp) (by simp at hj ⊢; omega) (by omega)
        have hz' := (Set.ext_iff.mp h0 z).mp ⟨hz1, hz⟩
        split_ifs at hz' with hj1
        · have : j = 0 := by omega
          subst this; simpa using hz'
        · exact hz'.elim
    · rintro rfl
      exact ⟨right_mem_segment ℝ _ _, mem_poly_of_mem (List.mem_cons_self ..)⟩

/-- The carrier of a polygonal arc is an arc between its ends. -/
theorem polyArc_isArc (Γ : PolygonalArc) : IsArcBetween Γ.carrier Γ.source Γ.target := by
  have hc : Γ.carrier = poly Γ.vertices := by
    rw [Γ.carrier_eq]; ext z; rw [mem_poly_iff _ Γ.length_ge_two]; rfl
  have hl : IsArcList Γ.vertices := isArcList_of _
    (fun i hi e => by
      have := (List.Nodup.getElem_inj_iff Γ.simple_vertices).mp e; omega)
    (fun i j hi hj hij => Γ.segment_intersections hi hj hij)
  have hs := Γ.source_eq_head
  have ht := Γ.target_eq_last
  rw [hc]
  rcases hv : Γ.vertices with _ | ⟨u, _ | ⟨v, rest⟩⟩
  · have := Γ.length_ge_two; rw [hv] at this; simp at this
  · have := Γ.length_ge_two; rw [hv] at this; simp at this
  · rw [hv] at hl hs ht
    simp only [List.head?_cons, Option.some.injEq] at hs
    subst hs
    have h1 := isArcBetween_poly _ v rest hl
    have h2 : lastP v rest = Γ.target := by
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.some.injEq,
        List.getLast_cons (List.cons_ne_nil _ _)] at ht
      exact ht
    rwa [h2] at h1

/-- Coordinates. -/
def ofP (z : Plane) : ℝ × ℝ := (z 0, z 1)

lemma ofP_injective : Function.Injective ofP := by
  intro a b h
  simp only [ofP, Prod.mk.injEq] at h
  ext i; fin_cases i
  · exact h.1
  · exact h.2

lemma continuous_ofP : Continuous ofP := by unfold ofP; fun_prop

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]

/-- Edge of the finset version. -/
def fE (e : G.edgeSet) : G.edgeFinset := ⟨e.1, by simp⟩

lemma fE_injective : Function.Injective (fE (G := G)) := by
  intro a b h; exact Subtype.ext (congrArg (fun x : G.edgeFinset => x.1) h)

/-- A parametrisation of each edge arc. -/
def prm (D : OrdinaryPolygonalDrawing G) (e : G.edgeFinset) : ℝ → Plane :=
  Classical.choose (polyArc_isArc (D.edgeArc e))

lemma prm_spec (D : OrdinaryPolygonalDrawing G) (e : G.edgeFinset) :
    ContinuousOn (prm D e) unitInterval ∧ InjOn (prm D e) unitInterval ∧
      prm D e '' unitInterval = (D.edgeArc e).carrier ∧
      prm D e 0 = (D.edgeArc e).source ∧ prm D e 1 = (D.edgeArc e).target :=
  Classical.choose_spec (polyArc_isArc (D.edgeArc e))

lemma prm_Ioo (D : OrdinaryPolygonalDrawing G) (e : G.edgeFinset) :
    prm D e '' Ioo 0 1 = (D.edgeArc e).relativeInterior := by
  obtain ⟨-, hi, him, h0, h1⟩ := prm_spec D e
  have := openArc_eq_diff (f := prm D e) hi
  unfold openArc at this
  rw [this, him, h0, h1, (D.edgeArc e).relativeInterior_eq]

/-- An ordinary polygonal drawing as a `Drawing`. -/
def toDrawing (D : OrdinaryPolygonalDrawing G) : Drawing G where
  pos := fun v => ofP (D.vertexPlacement v)
  pos_inj := ofP_injective.comp D.vertexPlacement_injective
  arc := fun e => ofP ∘ prm D (fE e)
  arc_cont := fun e => continuous_ofP.comp_continuousOn (prm_spec D (fE e)).1
  arc_inj := fun e => ofP_injective.comp_injOn (prm_spec D (fE e)).2.1
  arc_ends := fun e => by
    obtain ⟨-, -, -, h0, h1⟩ := prm_spec D (fE e)
    obtain ⟨u, v, -, he, hor⟩ := D.edgeArc_endpoints (fE e)
    have he' : e.1 = s(u, v) := he
    simp only [Function.comp_apply, h0, h1, he', Sym2.map_mk]
    rcases hor with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · rw [hs, ht]
    · rw [hs, ht, Sym2.eq_swap]
  arc_avoids := fun e t ht => by
    rintro ⟨v, hv⟩
    have hmem : prm D (fE e) t ∈ (D.edgeArc (fE e)).relativeInterior := by
      rw [← prm_Ioo]; exact ⟨t, ht, rfl⟩
    have : D.vertexPlacement v = prm D (fE e) t := ofP_injective hv
    exact D.no_vertex_in_edge_interior v (fE e) (this ▸ hmem)
  meet_finite := fun e f hef => by
    refine (D.crossingSet.finite_toSet.image ofP).subset ?_
    rintro z ⟨⟨s, hs, rfl⟩, ⟨t, ht, hst⟩⟩
    have h1 : prm D (fE e) s ∈ (D.edgeArc (fE e)).relativeInterior := by
      rw [← prm_Ioo]; exact ⟨s, hs, rfl⟩
    have h2 : prm D (fE f) t ∈ (D.edgeArc (fE f)).relativeInterior := by
      rw [← prm_Ioo]; exact ⟨t, ht, rfl⟩
    have heq : prm D (fE f) t = prm D (fE e) s := ofP_injective hst
    rw [heq] at h2
    refine ⟨prm D (fE e) s, ?_, rfl⟩
    exact (D.crossingSet_spec _).mpr ⟨fE e, fE f, fun h => hef (fE_injective h), h1, h2⟩

lemma arcInterior_toDrawing (D : OrdinaryPolygonalDrawing G) (e : G.edgeSet) :
    arcInterior ((toDrawing D).arc e) = ofP '' (D.edgeArc (fE e)).relativeInterior := by
  simp only [arcInterior, toDrawing]
  rw [image_comp, prm_Ioo]

theorem crossingCount_toDrawing (D : OrdinaryPolygonalDrawing G) :
    crossingCount (toDrawing D) = D.crossingSet.card := by
  unfold crossingCount
  have himg : Prod.snd '' crossings (toDrawing D) = ofP '' (D.crossingSet : Set Plane) := by
    ext z; constructor
    · rintro ⟨c, ⟨hd, hc⟩, rfl⟩
      induction c using Prod.rec with
      | mk q z =>
      induction q using Sym2.ind with
      | h e f =>
      have he := hc e (Sym2.mem_mk_left _ _)
      have hf := hc f (Sym2.mem_mk_right _ _)
      rw [arcInterior_toDrawing] at he hf
      obtain ⟨p, hp, rfl⟩ := he
      obtain ⟨p', hp', hpp⟩ := hf
      rw [ofP_injective hpp] at hp'
      refine ⟨p, (D.crossingSet_spec p).mpr ⟨fE e, fE f, fun h => hd ?_, hp, hp'⟩, rfl⟩
      rw [fE_injective h]; exact Sym2.mk_isDiag_iff.mpr rfl
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨e, f, hef, he, hf⟩ := (D.crossingSet_spec p).mp hp
      let e' : G.edgeSet := ⟨e.1, SimpleGraph.mem_edgeFinset.mp e.2⟩
      let f' : G.edgeSet := ⟨f.1, SimpleGraph.mem_edgeFinset.mp f.2⟩
      refine ⟨(s(e', f'), ofP p), ⟨fun h => hef ?_, fun g hg => ?_⟩, rfl⟩
      · have := Sym2.mk_isDiag_iff.mp h
        exact Subtype.ext (congrArg (fun x : G.edgeSet => x.1) this)
      · rcases Sym2.mem_iff.mp hg with rfl | rfl
        · rw [arcInterior_toDrawing]; exact ⟨p, he, rfl⟩
        · rw [arcInterior_toDrawing]; exact ⟨p, hf, rfl⟩
  have hinj : InjOn Prod.snd (crossings (toDrawing D)) := by
    rintro ⟨q, z⟩ ⟨hd, hc⟩ ⟨q', z'⟩ ⟨hd', hc'⟩ (hzz : z = z')
    subst hzz
    simp only [Prod.mk.injEq, and_true]
    have hin : ∀ (q : Sym2 G.edgeSet) (g : G.edgeSet),
        (∀ e ∈ q, z ∈ arcInterior ((toDrawing D).arc e)) → g ∈ q →
        ∃ p ∈ (D.edgeArc (fE g)).relativeInterior, ofP p = z := by
      intro q g h hg; have := h g hg; rw [arcInterior_toDrawing] at this; exact this
    induction q using Sym2.ind with
    | h e f =>
    induction q' using Sym2.ind with
    | h e' f' =>
    have hne : e ≠ f := fun h => hd (Sym2.mk_isDiag_iff.mpr h)
    have hne' : e' ≠ f' := fun h => hd' (Sym2.mk_isDiag_iff.mpr h)
    obtain ⟨p, hp, rfl⟩ := hin _ e hc (Sym2.mem_mk_left _ _)
    have key : ∀ g, (∃ p' ∈ (D.edgeArc (fE g)).relativeInterior, ofP p' = ofP p) →
        p ∈ (D.edgeArc (fE g)).relativeInterior := by
      rintro g ⟨p', hp', hpp⟩; rw [← ofP_injective hpp]; exact hp'
    have pe := key e (hin _ e hc (Sym2.mem_mk_left _ _))
    have pf := key f (hin _ f hc (Sym2.mem_mk_right _ _))
    have pe' := key e' (hin _ e' hc' (Sym2.mem_mk_left _ _))
    have pf' := key f' (hin _ f' hc' (Sym2.mem_mk_right _ _))
    have three : ∀ a b c : G.edgeSet, a ≠ b → a ≠ c → b ≠ c →
        p ∈ (D.edgeArc (fE a)).relativeInterior → p ∈ (D.edgeArc (fE b)).relativeInterior →
        p ∈ (D.edgeArc (fE c)).relativeInterior → False := fun a b c h1 h2 h3 =>
      D.no_three_edge_interiors_meet (fun h => h1 (fE_injective h)) (fun h => h2 (fE_injective h))
        (fun h => h3 (fE_injective h))
    have m1 : e' = e ∨ e' = f := by
      by_contra h; push Not at h; exact three e f e' hne h.1.symm h.2.symm pe pf pe'
    have m2 : f' = e ∨ f' = f := by
      by_contra h; push Not at h; exact three e f f' hne h.1.symm h.2.symm pe pf pf'
    rcases m1 with rfl | rfl <;> rcases m2 with rfl | rfl
    · exact absurd rfl hne'
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hne'
  rw [← hinj.encard_image, himg, (ofP_injective.injOn).encard_image, Set.encard_coe_eq_coe_finsetCard]

/-- The polygonal crossing number is attained by a `Drawing`. -/
theorem crossingNumber_le_CrossingNumber : crossingNumber G ≤ CrossingNumber G := by
  obtain ⟨D, hD, -⟩ := NoAdjacentMinimalDrawing G
  rw [← hD, ← crossingCount_toDrawing]
  exact iInf_le _ _

/-- **Bridge.** `crossingNumber G = CrossingNumber G`. -/
theorem crossingNumber_eq : crossingNumber G = CrossingNumber G :=
  le_antisymm crossingNumber_le_CrossingNumber OMA.AlbertsonFoundations.CrossingNumber_le_crossingNumber

end AlbertsonK

#print axioms AlbertsonK.crossingNumber_eq
