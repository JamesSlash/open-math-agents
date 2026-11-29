import Albertson.CutPiece
import Tablet.OrdinaryPolygonalDrawing
import Tablet.PolygonalArcNoSharedSubarcTransverse

/-!
# Resolving one crossing

Given an ordinary polygonal drawing `D` of `H` and a crossing point `x` of two edges `g₁ ≠ g₂`,
replace `x` by a new vertex `none : Option W`. The edges `g₁` and `g₂` are deleted, and each
end `u` of `g₁` or `g₂` gets a new edge `none — u`, drawn along the piece of `gᵢ` from `u` to
`x` (cut with Pegden's `PolygonalArcPointCutData`). The result is an ordinary polygonal
drawing whose crossing set is `D.crossingSet.erase x`.
-/

set_option linter.unusedSectionVars false

open Classical
noncomputable section

namespace OMA.AlbertsonFoundations.Resolve

open CutPiece

variable {W : Type*} [Fintype W] {H : SimpleGraph W} [Fintype H.edgeSet]

/-- Adjacency after resolving the crossing of `g₁, g₂`. -/
def rel (g₁ g₂ : Sym2 W) (H : SimpleGraph W) : Option W → Option W → Prop
  | some u, some v => H.Adj u v ∧ s(u, v) ≠ g₁ ∧ s(u, v) ≠ g₂
  | none, some u => u ∈ g₁ ∨ u ∈ g₂
  | some u, none => u ∈ g₁ ∨ u ∈ g₂
  | none, none => False

/-- The graph after resolving. -/
def H' (H : SimpleGraph W) (g₁ g₂ : Sym2 W) : SimpleGraph (Option W) where
  Adj := rel g₁ g₂ H
  symm := ⟨by
    intro a b h
    rcases a with _ | a <;> rcases b with _ | b <;> simp only [rel] at h ⊢
    · exact h
    · exact h
    · rw [Sym2.eq_swap]; exact ⟨h.1.symm, h.2⟩⟩
  loopless := ⟨by
    intro a h
    rcases a with _ | a <;> simp only [rel] at h
    exact H.loopless.irrefl _ h.1⟩

lemma H'_adj_some {g₁ g₂ : Sym2 W} {u v : W} :
    (H' H g₁ g₂).Adj (some u) (some v) ↔ H.Adj u v ∧ s(u, v) ≠ g₁ ∧ s(u, v) ≠ g₂ := Iff.rfl

lemma H'_adj_none {g₁ g₂ : Sym2 W} {u : W} :
    (H' H g₁ g₂).Adj none (some u) ↔ u ∈ g₁ ∨ u ∈ g₂ := Iff.rfl

variable (D : OrdinaryPolygonalDrawing H) (x : P2) (g₁ g₂ : H.edgeFinset)

/-- Placement after resolving: the new vertex sits at `x`. -/
def vpt' : Option W → P2
  | none => x
  | some w => D.vertexPlacement w

lemma ends (e : H.edgeFinset) : ∃ u v, u ≠ v ∧ e.1 = s(u, v) ∧
    (D.edgeArc e).source = D.vertexPlacement u ∧ (D.edgeArc e).target = D.vertexPlacement v := by
  obtain ⟨u, v, huv, he, h⟩ := D.edgeArc_endpoints e
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨u, v, huv.ne, he, h1, h2⟩
  · exact ⟨v, u, huv.ne.symm, by rw [he, Sym2.eq_swap], h1, h2⟩

/-- The piece of the arc `Q` cut at `x` that ends at the point `y`. -/
def piece {Q : PolygonalArc} (K : PolygonalArcPointCutData Q x) (y : P2) : PolygonalArc :=
  if Q.source = y then K.prefixArc else K.suffixArc

variable {x}

lemma piece_relint {Q : PolygonalArc} (K : PolygonalArcPointCutData Q x)
    (hx : x ∈ Q.relativeInterior) (y : P2) :
    (piece x K y).relativeInterior ⊆ Q.relativeInterior \ {x} := by
  unfold piece; split_ifs
  · exact prefix_relint_sub K hx
  · exact suffix_relint_sub K hx

lemma piece_seg {Q : PolygonalArc} (K : PolygonalArcPointCutData Q x) (y : P2)
    (j : ℕ) (hj : j + 1 < (piece x K y).vertices.length) :
    ∃ i, ∃ hi : i + 1 < Q.vertices.length,
      segment ℝ (piece x K y).vertices[j] (piece x K y).vertices[j + 1] ⊆
        segment ℝ Q.vertices[i] Q.vertices[i + 1] := by
  unfold piece at hj ⊢
  split_ifs at hj ⊢
  · exact prefix_seg_sub K j hj
  · exact suffix_seg_sub K j hj

lemma piece_carrier {Q : PolygonalArc} (K : PolygonalArcPointCutData Q x) (y : P2) :
    (piece x K y).carrier ⊆ Q.carrier := by
  unfold piece; split_ifs
  · exact K.prefix_carrier_subset
  · exact K.suffix_carrier_subset

/-- Two pieces for different end points `y₁ ≠ y₂` of `Q` meet only at `x`. -/
lemma piece_inter {Q : PolygonalArc} (K : PolygonalArcPointCutData Q x) {y₁ y₂ : P2}
    (h1 : y₁ = Q.source ∨ y₁ = Q.target) (h2 : y₂ = Q.source ∨ y₂ = Q.target) (hne : y₁ ≠ y₂) :
    (piece x K y₁).carrier ∩ (piece x K y₂).carrier ⊆ {x} ∧
      Disjoint (piece x K y₁).relativeInterior (piece x K y₂).relativeInterior := by
  have key : (Q.source = y₁ ∧ Q.source ≠ y₂) ∨ (Q.source ≠ y₁ ∧ Q.source = y₂) := by
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact absurd rfl hne
    · exact Or.inl ⟨rfl, hne⟩
    · exact Or.inr ⟨fun h => hne h.symm, rfl⟩
    · exact absurd rfl hne
  unfold piece
  rcases key with ⟨a, b⟩ | ⟨a, b⟩
  · rw [if_pos a, if_neg b]
    exact ⟨K.carrier_intersection.subset, prefix_suffix_relint_disjoint K⟩
  · rw [if_neg a, if_pos b]
    exact ⟨by rw [Set.inter_comm]; exact K.carrier_intersection.subset,
      (prefix_suffix_relint_disjoint K).symm⟩

lemma piece_ends {Q : PolygonalArc} (K : PolygonalArcPointCutData Q x) {y : P2}
    (hy : y = Q.source ∨ y = Q.target) :
    ((piece x K y).source = y ∧ (piece x K y).target = x) ∨
      ((piece x K y).source = x ∧ (piece x K y).target = y) := by
  unfold piece
  split_ifs with h
  · exact Or.inl ⟨K.prefix_source.trans h, K.prefix_target⟩
  · refine Or.inr ⟨K.suffix_source, K.suffix_target.trans ?_⟩
    rcases hy with rfl | rfl
    · exact absurd rfl h
    · rfl

/-! ## The resolved drawing -/

section Build

variable (hx₁ : x ∈ (D.edgeArc g₁).relativeInterior) (hx₂ : x ∈ (D.edgeArc g₂).relativeInterior)

/-- Cut data for `g₁` and `g₂` at `x`. -/
def K₁ : PolygonalArcPointCutData (D.edgeArc g₁) x :=
  Classical.choice (PolygonalArcPointCutDataExists _ x hx₁)
def K₂ : PolygonalArcPointCutData (D.edgeArc g₂) x :=
  Classical.choice (PolygonalArcPointCutDataExists _ x hx₂)

abbrev E' := (H' H g₁.1 g₂.1).edgeFinset

def IsNew (e : Sym2 (Option W)) : Prop := ∃ u : W, e = s(none, some u)

def nu {e : Sym2 (Option W)} (h : IsNew e) : W := Classical.choose h

lemma nu_spec {e : Sym2 (Option W)} (h : IsNew e) : e = s(none, some (nu h)) :=
  Classical.choose_spec h

lemma nu_eq' {e : Sym2 (Option W)} (h : IsNew e) {u : W} (he : e = s(none, some u)) :
    nu h = u := by
  have h2 : (s(none, some u) : Sym2 (Option W)) = s(none, some (nu h)) := he.symm.trans (nu_spec h)
  rw [Sym2.eq_iff] at h2
  rcases h2 with ⟨-, h2⟩ | ⟨h1, -⟩
  · exact (Option.some.inj h2).symm
  · exact absurd h1 (by simp)

lemma nu_eq {u : W} (h : IsNew (s(none, some u) : Sym2 (Option W))) : nu h = u := by
  have := nu_spec h
  rw [Sym2.eq_iff] at this
  rcases this with ⟨-, h2⟩ | ⟨h1, -⟩
  · exact (Option.some.inj h2).symm
  · exact absurd h1 (by simp)

variable {g₁ g₂}

lemma nu_mem {e : E' g₁ g₂} (h : IsNew e.1) : nu h ∈ g₁.1 ∨ nu h ∈ g₂.1 := by
  have he := SimpleGraph.mem_edgeFinset.mp e.2
  rw [nu_spec h, SimpleGraph.mem_edgeSet] at he
  exact he

lemma exists_old {e : E' g₁ g₂} (h : ¬ IsNew e.1) :
    ∃ f : H.edgeFinset, f.1 ≠ g₁.1 ∧ f.1 ≠ g₂.1 ∧ e.1 = f.1.map some := by
  obtain ⟨e, he⟩ := e
  have he' := SimpleGraph.mem_edgeFinset.mp he
  revert h he he'
  induction e using Sym2.ind with
  | h a b =>
  intro he h he'
  rw [SimpleGraph.mem_edgeSet] at he'
  rcases a with _ | a <;> rcases b with _ | b
  · exact absurd he' (by simp [H'])
  · exact absurd ⟨b, rfl⟩ h
  · exact absurd ⟨a, Sym2.eq_swap⟩ h
  · obtain ⟨hab, h1, h2⟩ := he'
    exact ⟨⟨s(a, b), SimpleGraph.mem_edgeFinset.mpr hab⟩, h1, h2, by simp⟩

def oldE {e : E' g₁ g₂} (h : ¬ IsNew e.1) : H.edgeFinset := Classical.choose (exists_old h)

lemma oldE_spec {e : E' g₁ g₂} (h : ¬ IsNew e.1) :
    (oldE h).1 ≠ g₁.1 ∧ (oldE h).1 ≠ g₂.1 ∧ e.1 = (oldE h).1.map some :=
  Classical.choose_spec (exists_old h)

variable (g₁ g₂)

/-- The edge of `H` that an edge of `H'` is drawn along. -/
def owner (e : E' g₁ g₂) : H.edgeFinset :=
  if h : IsNew e.1 then (if nu h ∈ g₁.1 then g₁ else g₂) else oldE h

/-- The arc of an edge of `H'`. -/
def arc (e : E' g₁ g₂) : PolygonalArc :=
  if h : IsNew e.1 then
    (if nu h ∈ g₁.1 then piece x (K₁ D g₁ hx₁) (D.vertexPlacement (nu h))
      else piece x (K₂ D g₂ hx₂) (D.vertexPlacement (nu h)))
  else D.edgeArc (oldE h)

variable {g₁ g₂}

lemma x_not_old (hx₁ : x ∈ (D.edgeArc g₁).relativeInterior)
    (hx₂ : x ∈ (D.edgeArc g₂).relativeInterior) (h12 : g₁ ≠ g₂) (f : H.edgeFinset) (h1 : f.1 ≠ g₁.1) (h2 : f.1 ≠ g₂.1) :
    x ∉ (D.edgeArc f).relativeInterior := fun hf =>
  D.no_three_edge_interiors_meet h12 (fun h => h1 (by rw [h])) (fun h => h2 (by rw [h])) hx₁ hx₂ hf

lemma arc_relint (h12 : g₁ ≠ g₂) (e : E' g₁ g₂) :
    (arc D g₁ g₂ hx₁ hx₂ e).relativeInterior ⊆
      (D.edgeArc (owner g₁ g₂ e)).relativeInterior \ {x} := by
  unfold arc owner
  split_ifs with h hg
  · exact piece_relint _ hx₁ _
  · exact piece_relint _ hx₂ _
  · intro p hp
    obtain ⟨h1, h2, -⟩ := oldE_spec h
    exact ⟨hp, fun hpx => x_not_old D hx₁ hx₂ h12 _ h1 h2 (by rw [Set.mem_singleton_iff.mp hpx] at hp; exact hp)⟩

lemma arc_seg (e : E' g₁ g₂) (j : ℕ) (hj : j + 1 < (arc D g₁ g₂ hx₁ hx₂ e).vertices.length) :
    ∃ i, ∃ hi : i + 1 < (D.edgeArc (owner g₁ g₂ e)).vertices.length,
      segment ℝ (arc D g₁ g₂ hx₁ hx₂ e).vertices[j] (arc D g₁ g₂ hx₁ hx₂ e).vertices[j + 1] ⊆
        segment ℝ (D.edgeArc (owner g₁ g₂ e)).vertices[i]
          (D.edgeArc (owner g₁ g₂ e)).vertices[i + 1] := by
  unfold arc owner at *
  split_ifs at hj ⊢ with h hg
  · exact piece_seg _ _ j hj
  · exact piece_seg _ _ j hj
  · exact ⟨j, hj, subset_rfl⟩

lemma arc_carrier (e : E' g₁ g₂) :
    (arc D g₁ g₂ hx₁ hx₂ e).carrier ⊆ (D.edgeArc (owner g₁ g₂ e)).carrier := by
  unfold arc owner
  split_ifs with h hg
  · exact piece_carrier _ _
  · exact piece_carrier _ _
  · exact subset_rfl

lemma end_of_mem (f : H.edgeFinset) {w : W} (hw : w ∈ f.1) :
    D.vertexPlacement w = (D.edgeArc f).source ∨ D.vertexPlacement w = (D.edgeArc f).target := by
  obtain ⟨u, v, -, hf, hs, ht⟩ := ends D f
  rw [hf, Sym2.mem_iff] at hw
  rcases hw with rfl | rfl
  · exact Or.inl hs.symm
  · exact Or.inr ht.symm

lemma same_owner (h12 : g₁ ≠ g₂) {e₁ e₂ : E' g₁ g₂} (hne : e₁ ≠ e₂)
    (ho : owner g₁ g₂ e₁ = owner g₁ g₂ e₂) :
    (arc D g₁ g₂ hx₁ hx₂ e₁).carrier ∩ (arc D g₁ g₂ hx₁ hx₂ e₂).carrier ⊆ {x} ∧
      Disjoint (arc D g₁ g₂ hx₁ hx₂ e₁).relativeInterior
        (arc D g₁ g₂ hx₁ hx₂ e₂).relativeInterior := by
  unfold owner at ho
  unfold arc
  by_cases n1 : IsNew e₁.1 <;> by_cases n2 : IsNew e₂.1
  · rw [dif_pos n1, dif_pos n2]
    rw [dif_pos n1, dif_pos n2] at ho
    have hnu : nu n1 ≠ nu n2 := by
      intro h; apply hne; apply Subtype.ext; rw [nu_spec n1, nu_spec n2, h]
    have hy : D.vertexPlacement (nu n1) ≠ D.vertexPlacement (nu n2) :=
      fun h => hnu (D.vertexPlacement_injective h)
    by_cases a1 : nu n1 ∈ g₁.1 <;> by_cases a2 : nu n2 ∈ g₁.1 <;>
      simp only [a1, a2, if_true, if_false] at ho ⊢
    · exact piece_inter _ (end_of_mem D g₁ a1) (end_of_mem D g₁ a2) hy
    · exact absurd ho h12
    · exact absurd ho.symm h12
    · have b1 := (nu_mem n1).resolve_left a1
      have b2 := (nu_mem n2).resolve_left a2
      exact piece_inter _ (end_of_mem D g₂ b1) (end_of_mem D g₂ b2) hy
  · rw [dif_pos n1, dif_neg n2] at ho
    obtain ⟨h1, h2, -⟩ := oldE_spec n2
    split_ifs at ho
    · exact absurd (congrArg Subtype.val ho).symm h1
    · exact absurd (congrArg Subtype.val ho).symm h2
  · rw [dif_neg n1, dif_pos n2] at ho
    obtain ⟨h1, h2, -⟩ := oldE_spec n1
    split_ifs at ho
    · exact absurd (congrArg Subtype.val ho) h1
    · exact absurd (congrArg Subtype.val ho) h2
  · rw [dif_neg n1, dif_neg n2] at ho
    exfalso; apply hne; apply Subtype.ext
    rw [(oldE_spec n1).2.2, (oldE_spec n2).2.2, ho]

lemma mem_new {u : W} (hu : u ∈ g₁.1 ∨ u ∈ g₂.1) :
    (s(none, some u) : Sym2 (Option W)) ∈ E' g₁ g₂ :=
  SimpleGraph.mem_edgeFinset.mpr hu

lemma lift (h12 : g₁ ≠ g₂) (hdisj : ∀ v, v ∈ g₁.1 → v ∉ g₂.1) (f : H.edgeFinset) {p : P2}
    (hp : p ∈ (D.edgeArc f).relativeInterior) (hpx : p ≠ x) :
    ∃ e : E' g₁ g₂, owner g₁ g₂ e = f ∧ p ∈ (arc D g₁ g₂ hx₁ hx₂ e).relativeInterior := by
  obtain ⟨u, v, huv, hf, hs, ht⟩ := ends D f
  have hpQ := hp
  rw [(D.edgeArc f).relativeInterior_eq] at hpQ
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hpQ
  have hvne : D.vertexPlacement u ≠ D.vertexPlacement v :=
    fun h => huv (D.vertexPlacement_injective h)
  by_cases f1 : f = g₁
  · subst f1
    have hu : u ∈ f.1 := by rw [hf]; exact Sym2.mem_mk_left _ _
    have hv : v ∈ f.1 := by rw [hf]; exact Sym2.mem_mk_right _ _
    have hdec := hpQ.1
    rw [(K₁ D f hx₁).carrier_decomposition] at hdec
    rcases hdec with hpre | hsuf
    · have hN : IsNew ((⟨_, mem_new (Or.inl hu)⟩ : E' f g₂).1) := ⟨u, rfl⟩
      have hnu : nu hN = u := nu_eq' hN rfl
      refine ⟨⟨_, mem_new (Or.inl hu)⟩, ?_, ?_⟩
      · unfold owner; rw [dif_pos hN, hnu, if_pos hu]
      · unfold arc; rw [dif_pos hN, hnu, if_pos hu]
        unfold piece; rw [if_pos hs]
        rw [PolygonalArc.relativeInterior_eq, (K₁ D f hx₁).prefix_source, (K₁ D f hx₁).prefix_target]
        simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hpre, hpQ.2.1, hpx⟩
    · have hN : IsNew ((⟨_, mem_new (Or.inl hv)⟩ : E' f g₂).1) := ⟨v, rfl⟩
      have hnu : nu hN = v := nu_eq' hN rfl
      refine ⟨⟨_, mem_new (Or.inl hv)⟩, ?_, ?_⟩
      · unfold owner; rw [dif_pos hN, hnu, if_pos hv]
      · unfold arc; rw [dif_pos hN, hnu, if_pos hv]
        unfold piece; rw [if_neg (by rw [hs]; exact hvne)]
        rw [PolygonalArc.relativeInterior_eq, (K₁ D f hx₁).suffix_source, (K₁ D f hx₁).suffix_target]
        simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hsuf, hpx, hpQ.2.2⟩
  by_cases f2 : f = g₂
  · subst f2
    have hu : u ∈ f.1 := by rw [hf]; exact Sym2.mem_mk_left _ _
    have hv : v ∈ f.1 := by rw [hf]; exact Sym2.mem_mk_right _ _
    have hu1 : u ∉ g₁.1 := fun h => hdisj u h hu
    have hv1 : v ∉ g₁.1 := fun h => hdisj v h hv
    have hdec := hpQ.1
    rw [(K₂ D f hx₂).carrier_decomposition] at hdec
    rcases hdec with hpre | hsuf
    · have hN : IsNew ((⟨_, mem_new (Or.inr hu)⟩ : E' g₁ f).1) := ⟨u, rfl⟩
      have hnu : nu hN = u := nu_eq' hN rfl
      refine ⟨⟨_, mem_new (Or.inr hu)⟩, ?_, ?_⟩
      · unfold owner; rw [dif_pos hN, hnu, if_neg hu1]
      · unfold arc; rw [dif_pos hN, hnu, if_neg hu1]
        unfold piece; rw [if_pos hs]
        rw [PolygonalArc.relativeInterior_eq, (K₂ D f hx₂).prefix_source, (K₂ D f hx₂).prefix_target]
        simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hpre, hpQ.2.1, hpx⟩
    · have hN : IsNew ((⟨_, mem_new (Or.inr hv)⟩ : E' g₁ f).1) := ⟨v, rfl⟩
      have hnu : nu hN = v := nu_eq' hN rfl
      refine ⟨⟨_, mem_new (Or.inr hv)⟩, ?_, ?_⟩
      · unfold owner; rw [dif_pos hN, hnu, if_neg hv1]
      · unfold arc; rw [dif_pos hN, hnu, if_neg hv1]
        unfold piece; rw [if_neg (by rw [hs]; exact hvne)]
        rw [PolygonalArc.relativeInterior_eq, (K₂ D f hx₂).suffix_source, (K₂ D f hx₂).suffix_target]
        simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hsuf, hpx, hpQ.2.2⟩
  · have n1 : f.1 ≠ g₁.1 := fun h => f1 (Subtype.ext h)
    have n2 : f.1 ≠ g₂.1 := fun h => f2 (Subtype.ext h)
    have hadj : H.Adj u v := by
      have := SimpleGraph.mem_edgeFinset.mp f.2; rw [hf] at this; exact this
    have hmem : (s(some u, some v) : Sym2 (Option W)) ∈ E' g₁ g₂ :=
      SimpleGraph.mem_edgeFinset.mpr ⟨hadj, hf ▸ n1, hf ▸ n2⟩
    have hn : ¬ IsNew (⟨_, hmem⟩ : E' g₁ g₂).1 := by
      rintro ⟨w, hw⟩
      rw [Sym2.eq_iff] at hw
      rcases hw with ⟨h, -⟩ | ⟨-, h⟩ <;> exact absurd h (by simp)
    have hold : oldE hn = f := by
      apply Subtype.ext
      have := (oldE_spec hn).2.2
      rw [hf]
      have hinj := Sym2.map.injective (Option.some_injective W)
      apply hinj
      rw [← this]; simp
    refine ⟨⟨_, hmem⟩, ?_, ?_⟩
    · unfold owner; rw [dif_neg hn, hold]
    · unfold arc; rw [dif_neg hn, hold]; exact hp

/-- The resolved ordinary polygonal drawing. -/
def drawing (h12 : g₁ ≠ g₂) (hdisj : ∀ v, v ∈ g₁.1 → v ∉ g₂.1) :
    OrdinaryPolygonalDrawing (H' H g₁.1 g₂.1) where
  vertexPlacement := vpt' D x
  vertexPlacement_injective := by
    intro a b hab
    have hxv : ∀ w, D.vertexPlacement w ≠ x := fun w h =>
      D.no_vertex_in_edge_interior w g₁ (h ▸ hx₁)
    rcases a with _ | a <;> rcases b with _ | b <;> simp only [vpt'] at hab
    · rfl
    · exact absurd hab.symm (hxv b)
    · exact absurd hab (hxv a)
    · rw [D.vertexPlacement_injective hab]
  edgeArc := arc D g₁ g₂ hx₁ hx₂
  edgeArc_endpoints := by
    intro e
    unfold arc
    by_cases n : IsNew e.1
    · rw [dif_pos n]
      have hm := nu_mem n
      have hadj : (H' H g₁.1 g₂.1).Adj (some (nu n)) none :=
        (show (H' H g₁.1 g₂.1).Adj none (some (nu n)) from hm).symm
      by_cases a : nu n ∈ g₁.1
      · rw [if_pos a]
        rcases piece_ends (K₁ D g₁ hx₁) (end_of_mem D g₁ a) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨some (nu n), none, hadj, (nu_spec n).trans Sym2.eq_swap, Or.inl ⟨h1, h2⟩⟩
        · exact ⟨some (nu n), none, hadj, (nu_spec n).trans Sym2.eq_swap, Or.inr ⟨h1, h2⟩⟩
      · rw [if_neg a]
        have b := hm.resolve_left a
        rcases piece_ends (K₂ D g₂ hx₂) (end_of_mem D g₂ b) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨some (nu n), none, hadj, (nu_spec n).trans Sym2.eq_swap, Or.inl ⟨h1, h2⟩⟩
        · exact ⟨some (nu n), none, hadj, (nu_spec n).trans Sym2.eq_swap, Or.inr ⟨h1, h2⟩⟩
    · rw [dif_neg n]
      obtain ⟨n1, n2, he⟩ := oldE_spec n
      obtain ⟨u, v, huv, hf, h⟩ := D.edgeArc_endpoints (oldE n)
      refine ⟨some u, some v, ⟨huv, hf ▸ n1, hf ▸ n2⟩, by rw [he, hf]; simp, ?_⟩
      exact h
  crossingSet := D.crossingSet.erase x
  no_vertex_in_edge_interior := by
    intro w e hw
    have h := arc_relint D hx₁ hx₂ h12 e hw
    rcases w with _ | w
    · exact h.2 rfl
    · exact D.no_vertex_in_edge_interior w _ h.1
  no_three_edge_interiors_meet := by
    intro e₁ e₂ e₃ p h12' h13 h23 p1 p2 p3
    have o : ∀ {a b : E' g₁ g₂}, a ≠ b → p ∈ (arc D g₁ g₂ hx₁ hx₂ a).relativeInterior →
        p ∈ (arc D g₁ g₂ hx₁ hx₂ b).relativeInterior → owner g₁ g₂ a ≠ owner g₁ g₂ b :=
      fun hab pa pb ho => Set.disjoint_left.mp (same_owner D hx₁ hx₂ h12 hab ho).2 pa pb
    exact D.no_three_edge_interiors_meet (o h12' p1 p2) (o h13 p1 p3) (o h23 p2 p3)
      (arc_relint D hx₁ hx₂ h12 _ p1).1 (arc_relint D hx₁ hx₂ h12 _ p2).1
      (arc_relint D hx₁ hx₂ h12 _ p3).1
  transverse_intersections := by
    intro e₁ e₂ p hne p1 p2
    refine PolygonalArcNoSharedSubarcTransverse _ _ ?_ p p1 p2
    rintro ⟨i, j, hi, hj, a, b, hab, hsub⟩
    by_cases ho : owner g₁ g₂ e₁ = owner g₁ g₂ e₂
    · have hc := (same_owner D hx₁ hx₂ h12 hne ho).1
      have ha : a ∈ ({x} : Set P2) := hc ⟨seg_sub_carrier _ i hi (hsub (left_mem_segment ℝ a b)).1,
        seg_sub_carrier _ j hj (hsub (left_mem_segment ℝ a b)).2⟩
      have hb : b ∈ ({x} : Set P2) := hc ⟨seg_sub_carrier _ i hi (hsub (right_mem_segment ℝ a b)).1,
        seg_sub_carrier _ j hj (hsub (right_mem_segment ℝ a b)).2⟩
      exact hab (ha.trans hb.symm)
    · obtain ⟨i', hi', s1⟩ := arc_seg D hx₁ hx₂ e₁ i hi
      obtain ⟨j', hj', s2⟩ := arc_seg D hx₁ hx₂ e₂ j hj
      exact D.no_shared_nondegenerate_subarc ho
        ⟨i', j', hi', hj', a, b, hab, fun z hz => ⟨s1 (hsub hz).1, s2 (hsub hz).2⟩⟩
  no_shared_nondegenerate_subarc := by
    intro e₁ e₂ hne
    rintro ⟨i, j, hi, hj, a, b, hab, hsub⟩
    by_cases ho : owner g₁ g₂ e₁ = owner g₁ g₂ e₂
    · have hc := (same_owner D hx₁ hx₂ h12 hne ho).1
      have ha : a ∈ ({x} : Set P2) := hc ⟨seg_sub_carrier _ i hi (hsub (left_mem_segment ℝ a b)).1,
        seg_sub_carrier _ j hj (hsub (left_mem_segment ℝ a b)).2⟩
      have hb : b ∈ ({x} : Set P2) := hc ⟨seg_sub_carrier _ i hi (hsub (right_mem_segment ℝ a b)).1,
        seg_sub_carrier _ j hj (hsub (right_mem_segment ℝ a b)).2⟩
      exact hab (ha.trans hb.symm)
    · obtain ⟨i', hi', s1⟩ := arc_seg D hx₁ hx₂ e₁ i hi
      obtain ⟨j', hj', s2⟩ := arc_seg D hx₁ hx₂ e₂ j hj
      exact D.no_shared_nondegenerate_subarc ho
        ⟨i', j', hi', hj', a, b, hab, fun z hz => ⟨s1 (hsub hz).1, s2 (hsub hz).2⟩⟩
  crossingSet_spec := by
    intro p
    rw [Finset.mem_erase]
    constructor
    · rintro ⟨hpx, hp⟩
      obtain ⟨f₁, f₂, hf, p1, p2⟩ := (D.crossingSet_spec p).mp hp
      obtain ⟨e₁, o1, q1⟩ := lift D hx₁ hx₂ h12 hdisj f₁ p1 hpx
      obtain ⟨e₂, o2, q2⟩ := lift D hx₁ hx₂ h12 hdisj f₂ p2 hpx
      exact ⟨e₁, e₂, fun h => hf (by rw [← o1, ← o2, h]), q1, q2⟩
    · rintro ⟨e₁, e₂, hne, p1, p2⟩
      have ho : owner g₁ g₂ e₁ ≠ owner g₁ g₂ e₂ := fun ho =>
        Set.disjoint_left.mp (same_owner D hx₁ hx₂ h12 hne ho).2 p1 p2
      have r1 := arc_relint D hx₁ hx₂ h12 _ p1
      have r2 := arc_relint D hx₁ hx₂ h12 _ p2
      exact ⟨r1.2, (D.crossingSet_spec p).mpr ⟨_, _, ho, r1.1, r2.1⟩⟩
  adjacentEdgeCrossingCount := _
  adjacentEdgeCrossingCount_eq := rfl

end Build

end OMA.AlbertsonFoundations.Resolve

#print axioms OMA.AlbertsonFoundations.Resolve.drawing
