import Tablet.CrossingNumber
import Tablet.NoAdjacentMinimalDrawing
import Tablet.InducedSubdrawingBridge
import Tablet.OrdinaryPolygonalDrawingDeleteEdges

/-!
# Module 3: sampling and averaging inequalities for crossing numbers

`crossing_profile` fixes a crossing-minimal ordinary drawing without adjacent crossings
(Pegden's `NoAdjacentMinimalDrawing`) and lists its crossings, each with its two edges, which
have four distinct endpoints.  The crossing number of every spanning subgraph and of every
induced subgraph is at most the number of listed crossings it keeps (via Pegden's
`OrdinaryPolygonalDrawingDeleteEdges` and `InducedSubdrawingBridge`).  The averaging
inequalities (Sadhu's Lemma 2.3, (2.5), Lemma 2.7) follow by double counting.

Everything is stated for Pegden's `CrossingNumber`; `CrossingNumber_le_crossingNumber`
(Bridge.lean) transfers lower bounds to our `crossingNumber`.
-/

set_option linter.unusedSectionVars false

open Finset

noncomputable section

namespace OMA.AlbertsonFoundations.Sampling

/-- The `s`-subsets of a finite type containing a fixed `t`-set number `C(n - t, s - t)`. -/
lemma card_supersets {α : Type*} [Fintype α] [DecidableEq α] (T : Finset α) {s : ℕ}
    (hT : T.card ≤ s) :
    ((univ.powersetCard s).filter (T ⊆ ·)).card = (Fintype.card α - T.card).choose (s - T.card) := by
  rw [← card_univ, ← card_sdiff_of_subset (subset_univ T), ← card_powersetCard]
  refine card_nbij' (fun S => S \ T) (fun R => R ∪ T) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard] at hS
    simp only [mem_coe, mem_powersetCard]
    exact ⟨sdiff_subset_sdiff (subset_univ _) le_rfl, by rw [card_sdiff_of_subset hS.2, hS.1.2]⟩
  · intro R hR
    simp only [mem_coe, mem_powersetCard] at hR
    have hd : Disjoint R T := by
      rw [disjoint_left]; intro a ha haT; have := hR.1 ha; simp at this; exact this haT
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard]
    exact ⟨⟨subset_univ _, by rw [card_union_of_disjoint hd, hR.2]; omega⟩, subset_union_right⟩
  · intro S hS
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard] at hS
    exact sdiff_union_of_subset hS.2
  · intro R hR
    simp only [mem_coe, mem_powersetCard] at hR
    have hd : Disjoint R T := by
      rw [disjoint_left]; intro a ha haT; have := hR.1 ha; simp at this; exact this haT
    exact union_sdiff_cancel_right hd

/-- Edges of an induced subgraph are the edges of `G` inside the vertex set. -/
lemma card_induce_edges {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (S : Finset V) [Fintype (G.induce (S : Set V)).edgeSet] :
    (G.induce (S : Set V)).edgeFinset.card =
      (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card := by
  refine card_bij (fun e _ => Sym2.map Subtype.val e) ?_ ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    rw [mem_filter, SimpleGraph.mem_edgeFinset]
    induction e using Sym2.ind with
    | h x y =>
      refine ⟨by simpa using he, ?_⟩
      intro v hv
      rw [Sym2.map_pair_eq, Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact x.2
      · exact y.2
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective Subtype.val_injective h
  · intro e he
    rw [mem_filter, SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | h x y =>
      have hx : x ∈ S := he.2 x (Sym2.mem_mk_left _ _)
      have hy : y ∈ S := he.2 y (Sym2.mem_mk_right _ _)
      refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_, by simp⟩
      rw [SimpleGraph.mem_edgeFinset]
      exact he.1

lemma crossingNumber_le_card {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (D : OrdinaryPolygonalDrawing G) : CrossingNumber G ≤ D.crossingSet.card := by
  unfold CrossingNumber; exact Nat.sInf_le ⟨D, rfl⟩

lemma cn_congr {V : Type*} [Fintype V] {H H' : SimpleGraph V} (h : H = H') [Fintype H.edgeSet]
    [Fintype H'.edgeSet] : CrossingNumber H = CrossingNumber H' := by
  subst h; congr; exact Subsingleton.elim _ _

open Classical in
/-- **Crossing profile.** A list of the crossings of a crossing-minimal drawing with no
adjacent crossings, each carrying its two (vertex-disjoint) edges, such that every spanning
or induced subgraph has crossing number at most the number of listed crossings it keeps. -/
theorem crossing_profile {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    ∃ (C : Finset (EuclideanSpace ℝ (Fin 2))) (e f : EuclideanSpace ℝ (Fin 2) → Sym2 V),
      C.card = CrossingNumber G ∧
      (∀ p ∈ C, e p ∈ G.edgeSet ∧ f p ∈ G.edgeSet ∧ ∀ v, v ∈ e p → v ∉ f p) ∧
      (∀ (H : SimpleGraph V) [Fintype H.edgeSet], H ≤ G →
        CrossingNumber H ≤ (C.filter fun p => e p ∈ H.edgeSet ∧ f p ∈ H.edgeSet).card) ∧
      (∀ S : Finset V, CrossingNumber (G.induce (S : Set V)) ≤
        (C.filter fun p => ∀ v, (v ∈ e p ∨ v ∈ f p) → v ∈ S).card) := by
  obtain ⟨v0⟩ := ‹Nonempty V›
  obtain ⟨D, hD, hadj⟩ := NoAdjacentMinimalDrawing G
  have hspec := D.crossingSet_spec
  let E1 : ∀ p, p ∈ D.crossingSet → G.edgeFinset := fun p hp => ((hspec p).mp hp).choose
  let E2 : ∀ p, p ∈ D.crossingSet → G.edgeFinset := fun p hp =>
    ((hspec p).mp hp).choose_spec.choose
  have hE : ∀ p (hp : p ∈ D.crossingSet), E1 p hp ≠ E2 p hp ∧
      p ∈ (D.edgeArc (E1 p hp)).relativeInterior ∧ p ∈ (D.edgeArc (E2 p hp)).relativeInterior :=
    fun p hp => ((hspec p).mp hp).choose_spec.choose_spec
  let e : EuclideanSpace ℝ (Fin 2) → Sym2 V := fun p =>
    if hp : p ∈ D.crossingSet then (E1 p hp).1 else s(v0, v0)
  let f : EuclideanSpace ℝ (Fin 2) → Sym2 V := fun p =>
    if hp : p ∈ D.crossingSet then (E2 p hp).1 else s(v0, v0)
  have he : ∀ p (hp : p ∈ D.crossingSet), e p = (E1 p hp).1 := fun p hp => dif_pos hp
  have hf : ∀ p (hp : p ∈ D.crossingSet), f p = (E2 p hp).1 := fun p hp => dif_pos hp
  have huniq : ∀ p (hp : p ∈ D.crossingSet) (g : G.edgeFinset),
      p ∈ (D.edgeArc g).relativeInterior → g = E1 p hp ∨ g = E2 p hp := by
    intro p hp g hg
    obtain ⟨hne, h1, h2⟩ := hE p hp
    by_contra hc
    push Not at hc
    exact D.no_three_edge_interiors_meet hne hc.1.symm hc.2.symm h1 h2 hg
  -- the listed pair is the pair of any two edges through the crossing
  have hpair : ∀ p (hp : p ∈ D.crossingSet) (g₁ g₂ : G.edgeFinset), g₁ ≠ g₂ →
      p ∈ (D.edgeArc g₁).relativeInterior → p ∈ (D.edgeArc g₂).relativeInterior →
      (E1 p hp = g₁ ∨ E1 p hp = g₂) ∧ (E2 p hp = g₁ ∨ E2 p hp = g₂) := by
    intro p hp g₁ g₂ hne h1 h2
    have hne' := (hE p hp).1
    rcases huniq p hp g₁ h1 with a | a <;> rcases huniq p hp g₂ h2 with b | b
    · exact absurd (a.trans b.symm) hne
    · exact ⟨Or.inl a.symm, Or.inr b.symm⟩
    · exact ⟨Or.inr b.symm, Or.inl a.symm⟩
    · exact absurd (a.trans b.symm) hne
  have hnoadj : ∀ p (hp : p ∈ D.crossingSet), ∀ v, v ∈ (E1 p hp).1 → v ∉ (E2 p hp).1 := by
    intro p hp v hv1 hv2
    obtain ⟨hne, h1, h2⟩ := hE p hp
    have h0 := D.adjacentEdgeCrossingCount_eq
    rw [hadj] at h0
    have hmem : p ∈ D.crossingSet.filter (fun p =>
        ∃ e₁ e₂ : G.edgeFinset, e₁ ≠ e₂ ∧ (∃ v : V, v ∈ e₁.1 ∧ v ∈ e₂.1) ∧
          p ∈ (D.edgeArc e₁).relativeInterior ∧ p ∈ (D.edgeArc e₂).relativeInterior) :=
      mem_filter.mpr ⟨hp, _, _, hne, ⟨v, hv1, hv2⟩, h1, h2⟩
    rw [eq_comm, card_eq_zero] at h0
    rw [h0] at hmem
    exact absurd hmem (notMem_empty _)
  refine ⟨D.crossingSet, e, f, hD, ?_, ?_, ?_⟩
  · intro p hp
    rw [he p hp, hf p hp]
    exact ⟨SimpleGraph.mem_edgeFinset.mp (E1 p hp).2, SimpleGraph.mem_edgeFinset.mp (E2 p hp).2,
      hnoadj p hp⟩
  · intro H _ hHG
    let S : Finset (Sym2 V) := G.edgeFinset \ H.edgeFinset
    have hHeq : H = G.deleteEdges (S : Set (Sym2 V)) := by
      ext u v
      simp only [SimpleGraph.deleteEdges_adj, S, coe_sdiff, Set.mem_sdiff, mem_coe,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, not_and, not_not]
      exact ⟨fun h => ⟨hHG h, fun _ => h⟩, fun h => h.2 h.1⟩
    obtain ⟨D', hD', -⟩ := OrdinaryPolygonalDrawingDeleteEdges G D S
    rw [cn_congr hHeq]
    refine (crossingNumber_le_card D').trans (hD' ▸ card_le_card ?_)
    intro p hp
    rw [mem_filter] at hp ⊢
    obtain ⟨hp, e₁, e₂, hne, he₁, he₂, h1, h2⟩ := hp
    refine ⟨hp, ?_⟩
    have keep : ∀ g : G.edgeFinset, g.1 ∉ S → g.1 ∈ H.edgeSet := by
      intro g hg
      simp only [S, mem_sdiff, not_and, not_not, SimpleGraph.mem_edgeFinset] at hg
      exact hg (SimpleGraph.mem_edgeFinset.mp g.2)
    obtain ⟨a, b⟩ := hpair p hp e₁ e₂ hne h1 h2
    rw [he p hp, hf p hp]
    constructor
    · rcases a with a | a <;> rw [a]
      · exact keep _ he₁
      · exact keep _ he₂
    · rcases b with b | b <;> rw [b]
      · exact keep _ he₁
      · exact keep _ he₂
  · intro S
    obtain ⟨DX, -, -, hX, -⟩ := InducedSubdrawingBridge G D (S : Set V)
    refine (crossingNumber_le_card DX).trans (card_le_card ?_)
    intro p hp
    obtain ⟨e₁, e₂, hne, he₁, he₂, h1, h2⟩ := (hX p).mp hp
    have hpD : p ∈ D.crossingSet := (hspec p).mpr ⟨e₁, e₂, hne, h1, h2⟩
    rw [mem_filter]
    refine ⟨hpD, ?_⟩
    obtain ⟨a, b⟩ := hpair p hpD e₁ e₂ hne h1 h2
    rw [he p hpD, hf p hpD]
    intro v hv
    rcases hv with hv | hv
    · rcases a with a | a <;> rw [a] at hv
      · exact he₁ v hv
      · exact he₂ v hv
    · rcases b with b | b <;> rw [b] at hv
      · exact he₁ v hv
      · exact he₂ v hv

lemma choose_id2 (N σ : ℕ) :
    ((N + 2).choose (σ + 2) : ℝ) * ((σ + 2) * (σ + 1)) = (N + 2) * (N + 1) * (N.choose σ) := by
  have h1 := Nat.add_one_mul_choose_eq N σ
  have h2 := Nat.add_one_mul_choose_eq (N + 1) (σ + 1)
  have h1' : ((N + 1 : ℕ) : ℝ) * (N.choose σ) = ((N + 1).choose (σ + 1)) * ((σ + 1 : ℕ) : ℝ) := by
    exact_mod_cast h1
  have h2' : ((N + 1 + 1 : ℕ) : ℝ) * ((N + 1).choose (σ + 1)) =
      ((N + 1 + 1).choose (σ + 1 + 1)) * ((σ + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at h1' h2'
  have e1 : N + 1 + 1 = N + 2 := rfl
  have e2 : σ + 1 + 1 = σ + 2 := rfl
  rw [e1, e2] at h2'
  linear_combination (-(σ + 1 : ℝ)) * h2' - (N + 2 : ℝ) * h1'

open Classical in
/-- Combinatorial heart of the sampling lemma: `cr(G) · C(n-4, s-4)` bounds the sum over
`s`-sets of the crossing numbers of the induced subgraphs. -/
lemma sum_induced_le {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {s : ℕ} (hs : 4 ≤ s) :
    ∑ S ∈ (univ : Finset V).powersetCard s, (CrossingNumber (G.induce (S : Set V)) : ℝ) ≤
      (CrossingNumber G : ℝ) * ((Fintype.card V - 4).choose (s - 4) : ℕ) := by
  classical
  obtain ⟨C, e, f, hC, hef, -, hind⟩ := crossing_profile G
  let vs : EuclideanSpace ℝ (Fin 2) → Finset V := fun p => (e p).toFinset ∪ (f p).toFinset
  have hvs : ∀ p ∈ C, (vs p).card = 4 := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hef p hp
    have hd : Disjoint (e p).toFinset (f p).toFinset := by
      rw [disjoint_left]; intro v hv hv'
      exact h3 v (Sym2.mem_toFinset.mp hv) (Sym2.mem_toFinset.mp hv')
    simp only [vs]
    rw [card_union_of_disjoint hd, Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet h1),
      Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet h2)]
  have hfilt : ∀ S : Finset V, (C.filter fun p => ∀ v, (v ∈ e p ∨ v ∈ f p) → v ∈ S) =
      C.filter fun p => vs p ⊆ S := by
    intro S
    refine filter_congr fun p _ => ?_
    simp only [vs, union_subset_iff]
    constructor
    · intro h
      exact ⟨fun v hv => h v (Or.inl (Sym2.mem_toFinset.mp hv)),
        fun v hv => h v (Or.inr (Sym2.mem_toFinset.mp hv))⟩
    · rintro ⟨h1, h2⟩ v (hv | hv)
      · exact h1 (Sym2.mem_toFinset.mpr hv)
      · exact h2 (Sym2.mem_toFinset.mpr hv)
  calc ∑ S ∈ (univ : Finset V).powersetCard s, (CrossingNumber (G.induce (S : Set V)) : ℝ)
      ≤ ∑ S ∈ (univ : Finset V).powersetCard s, ((C.filter fun p => vs p ⊆ S).card : ℝ) := by
        refine sum_le_sum fun S _ => ?_
        have h := hind S
        rw [← hfilt S]; norm_cast; convert h
    _ = ∑ p ∈ C, ((((univ : Finset V).powersetCard s).filter fun S => vs p ⊆ S).card : ℝ) := by
        simp only [card_filter, Nat.cast_sum]
        exact sum_comm
    _ = ∑ p ∈ C, (((Fintype.card V - 4).choose (s - 4) : ℕ) : ℝ) := by
        refine sum_congr rfl fun p hp => ?_
        rw [card_supersets (vs p) (by rw [hvs p hp]; exact hs), hvs p hp]
    _ = (CrossingNumber G : ℝ) * ((Fintype.card V - 4).choose (s - 4) : ℕ) := by
        rw [sum_const, nsmul_eq_mul, hC, mul_comm]

/-- Edge double count: the induced subgraphs on `s`-sets have `m · C(n-2, s-2)` edges in total. -/
lemma sum_induced_edges {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {s : ℕ} (hs : 2 ≤ s) [∀ S : Finset V, Fintype (G.induce (S : Set V)).edgeSet] :
    ∑ S ∈ (univ : Finset V).powersetCard s, ((G.induce (S : Set V)).edgeFinset.card : ℝ) =
      G.edgeFinset.card * ((Fintype.card V - 2).choose (s - 2) : ℕ) := by
  have h2 : ∀ x ∈ G.edgeFinset, x.toFinset.card = 2 := fun x hx =>
    Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp hx))
  calc ∑ S ∈ (univ : Finset V).powersetCard s, ((G.induce (S : Set V)).edgeFinset.card : ℝ)
      = ∑ S ∈ (univ : Finset V).powersetCard s, ((G.edgeFinset.filter fun x => x.toFinset ⊆ S).card : ℝ) := by
        refine sum_congr rfl fun S _ => ?_
        rw [card_induce_edges]
        congr 2
        refine filter_congr fun x _ => ?_
        constructor
        · intro h v hv; exact h v (Sym2.mem_toFinset.mp hv)
        · intro h v hv; exact h (Sym2.mem_toFinset.mpr hv)
    _ = ∑ x ∈ G.edgeFinset, ((((univ : Finset V).powersetCard s).filter fun S => x.toFinset ⊆ S).card : ℝ) := by
        simp only [card_filter, Nat.cast_sum]
        exact sum_comm
    _ = ∑ x ∈ G.edgeFinset, (((Fintype.card V - 2).choose (s - 2) : ℕ) : ℝ) := by
        refine sum_congr rfl fun x hx => ?_
        rw [card_supersets x.toFinset (by rw [h2 x hx]; exact hs), h2 x hx]
    _ = _ := by rw [sum_const, nsmul_eq_mul]

open Classical in
/-- **Sampling lemma** (Sadhu, Lemma 2.3).  If every induced subgraph on `s` vertices satisfies
`cr ≥ a·m − b(s−2)`, then
`cr(G) ≥ a·m·(n−2)(n−3)/((s−2)(s−3)) − b·n(n−1)(n−2)(n−3)/(s(s−1)(s−3))`. -/
theorem sampling_lemma {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [Fintype G.edgeSet]
    {s : ℕ} (hs : 4 ≤ s) (hsn : s ≤ Fintype.card V) (a b : ℝ)
    (hyp : ∀ S : Finset V, S.card = s →
      a * ((G.induce (S : Set V)).edgeFinset.card : ℝ) - b * ((s : ℝ) - 2) ≤
        CrossingNumber (G.induce (S : Set V))) :
    a * G.edgeFinset.card * (((Fintype.card V : ℝ) - 2) * ((Fintype.card V : ℝ) - 3)) /
        (((s : ℝ) - 2) * ((s : ℝ) - 3)) -
      b * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) *
        ((Fintype.card V : ℝ) - 3)) / ((s : ℝ) * ((s : ℝ) - 1) * ((s : ℝ) - 3)) ≤
      CrossingNumber G := by
  have hsum := sum_induced_le G hs
  have hedges := sum_induced_edges G (s := s) (by omega)
  have hlow : ∑ S ∈ (univ : Finset V).powersetCard s,
      (a * ((G.induce (S : Set V)).edgeFinset.card : ℝ) - b * ((s : ℝ) - 2)) ≤
      ∑ S ∈ (univ : Finset V).powersetCard s, (CrossingNumber (G.induce (S : Set V)) : ℝ) :=
    sum_le_sum fun S hS => hyp S (mem_powersetCard.mp hS).2
  rw [sum_sub_distrib, ← mul_sum, hedges, sum_const, card_powersetCard, card_univ,
    nsmul_eq_mul] at hlow
  obtain ⟨σ, rfl⟩ : ∃ σ, s = σ + 4 := ⟨s - 4, by omega⟩
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card V = N + 4 := ⟨Fintype.card V - 4, by omega⟩
  rw [hN] at hlow hsum ⊢
  simp only [show N + 4 - 2 = N + 2 by omega, show σ + 4 - 2 = σ + 2 by omega,
    show N + 4 - 4 = N by omega, show σ + 4 - 4 = σ by omega] at hlow hsum
  have I1 := choose_id2 N σ
  have I2 := choose_id2 (N + 2) (σ + 2)
  have hpos : (0 : ℝ) < N.choose σ := by exact_mod_cast Nat.choose_pos (by omega)
  push_cast at hlow hsum I2 ⊢
  have hA : a * (G.edgeFinset.card : ℝ) * (((N : ℝ) + 4 - 2) * ((N : ℝ) + 4 - 3)) /
      (((σ : ℝ) + 4 - 2) * ((σ : ℝ) + 4 - 3)) =
      a * G.edgeFinset.card * ((N + 2).choose (σ + 2) : ℝ) / (N.choose σ) := by
    have hσ : (0 : ℝ) ≤ σ := σ.cast_nonneg
    rw [div_eq_div_iff (mul_pos (by linarith) (by linarith)).ne' hpos.ne']
    have : ((N : ℝ) + 4 - 2) * ((N : ℝ) + 4 - 3) = (N + 2) * (N + 1) := by ring
    rw [this, show ((σ : ℝ) + 4 - 2) * ((σ : ℝ) + 4 - 3) = (σ + 2) * (σ + 1) by ring]
    linear_combination (-(a * G.edgeFinset.card)) * I1
  have hB : b * (((N : ℝ) + 4) * ((N : ℝ) + 4 - 1) * ((N : ℝ) + 4 - 2) * ((N : ℝ) + 4 - 3)) /
      (((σ : ℝ) + 4) * ((σ : ℝ) + 4 - 1) * ((σ : ℝ) + 4 - 3)) =
      b * ((σ : ℝ) + 4 - 2) * ((N + 4).choose (σ + 4) : ℝ) / (N.choose σ) := by
    have hσ : (0 : ℝ) ≤ σ := σ.cast_nonneg
    rw [div_eq_div_iff (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)).ne' hpos.ne']
    have I2' : ((N + 2 + 2).choose (σ + 2 + 2) : ℝ) * ((σ + 2 + 2) * (σ + 2 + 1)) =
        (N + 2 + 2) * (N + 2 + 1) * ((N + 2).choose (σ + 2)) := by exact_mod_cast I2
    have e1 : N + 2 + 2 = N + 4 := rfl
    have e2 : σ + 2 + 2 = σ + 4 := rfl
    rw [e1, e2] at I2'
    linear_combination (-b * (σ + 2) * (σ + 1)) * I2' - b * (N + 4) * (N + 3) * I1
  rw [hA, hB, ← sub_div, div_le_iff₀ hpos]
  linarith

/-- `k`-subsets of `X` containing `T` and avoiding `U` (disjoint subsets of `X`). -/
lemma card_TU {α : Type*} [DecidableEq α] (X T U : Finset α) (hT : T ⊆ X) (hU : U ⊆ X)
    (hTU : Disjoint T U) {k : ℕ} (hk : T.card ≤ k) :
    ((X.powersetCard k).filter fun S => T ⊆ S ∧ Disjoint U S).card =
      (X.card - T.card - U.card).choose (k - T.card) := by
  have hc : (X \ (T ∪ U)).card = X.card - T.card - U.card := by
    rw [card_sdiff_of_subset (union_subset hT hU), card_union_of_disjoint hTU]; omega
  rw [← hc, ← card_powersetCard]
  refine card_nbij' (fun S => S \ T) (fun R => R ∪ T) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard] at hS
    simp only [mem_coe, mem_powersetCard]
    refine ⟨?_, by rw [card_sdiff_of_subset hS.2.1, hS.1.2]⟩
    intro a ha
    rw [mem_sdiff] at ha ⊢
    refine ⟨hS.1.1 ha.1, ?_⟩
    rw [mem_union, not_or]
    exact ⟨ha.2, fun hu => disjoint_left.mp hS.2.2 hu ha.1⟩
  · intro R hR
    simp only [mem_coe, mem_powersetCard] at hR
    have hd : Disjoint R T := by
      rw [disjoint_left]; intro a ha haT
      have := hR.1 ha; rw [mem_sdiff, mem_union] at this; exact this.2 (Or.inl haT)
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard]
    refine ⟨⟨union_subset (fun a ha => (mem_sdiff.mp (hR.1 ha)).1) hT,
      by rw [card_union_of_disjoint hd, hR.2]; omega⟩, subset_union_right, ?_⟩
    rw [disjoint_left]
    intro a ha hm
    rcases mem_union.mp hm with h | h
    · have := hR.1 h; rw [mem_sdiff, mem_union] at this; exact this.2 (Or.inr ha)
    · exact disjoint_left.mp hTU h ha
  · intro S hS
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard] at hS
    exact sdiff_union_of_subset hS.2.1
  · intro R hR
    simp only [mem_coe, mem_powersetCard] at hR
    have hd : Disjoint R T := by
      rw [disjoint_left]; intro a ha haT
      have := hR.1 ha; rw [mem_sdiff, mem_union] at this; exact this.2 (Or.inl haT)
    exact union_sdiff_cancel_right hd

/-- The complete bipartite graph between two vertex sets (spanning, other vertices isolated). -/
def bip {V : Type*} (A B : Finset V) : SimpleGraph V := SimpleGraph.fromRel fun u v => u ∈ A ∧ v ∈ B

lemma bip_adj {V : Type*} {A B : Finset V} {u v : V} :
    (bip A B).Adj u v ↔ u ≠ v ∧ ((u ∈ A ∧ v ∈ B) ∨ (v ∈ A ∧ u ∈ B)) := by
  simp [bip, SimpleGraph.fromRel_adj]

/-- Zarankiewicz's number for `K_{5,t}`: `4 ⌊t/2⌋ ⌊(t-1)/2⌋`. -/
def Z5 (t : ℕ) : ℕ := 4 * (t / 2) * ((t - 1) / 2)

open Classical in
/-- **Kleitman's theorem** for `K_{5,t}`, as an explicit hypothesis (not proved here):
every complete bipartite graph between a 5-set and a disjoint `t`-set has crossing number
at least `Z5 t`. -/
def KleitmanHyp (V : Type*) [Fintype V] : Prop :=
  ∀ A B : Finset V, Disjoint A B → A.card = 5 → (Z5 B.card : ℝ) ≤ CrossingNumber (bip A B)

lemma Z5_ge (t : ℕ) (ht : 2 ≤ t) : (t : ℝ) * ((t : ℝ) - 2) ≤ Z5 t := by
  unfold Z5
  rcases Nat.even_or_odd' t with ⟨u, rfl | rfl⟩
  · have h1 : 2 * u / 2 = u := by omega
    have h2 : (2 * u - 1) / 2 = u - 1 := by omega
    rw [h1, h2]
    have : 1 ≤ u := by omega
    push_cast [this]
    nlinarith
  · have h1 : (2 * u + 1) / 2 = u := by omega
    have h2 : (2 * u + 1 - 1) / 2 = u := by omega
    rw [h1, h2]
    push_cast
    nlinarith

open Classical in
/-- Averaging over a family of spanning subgraphs: if no pair of vertex-disjoint edges of `G`
lies in more than `w` members, the members' crossing numbers sum to at most `w · cr(G)`. -/
lemma sum_spanning_le {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [Fintype G.edgeSet]
    {ι : Type*} (I : Finset ι) (H : ι → SimpleGraph V) (hH : ∀ i, H i ≤ G) (w : ℕ)
    (hw : ∀ x y : Sym2 V, x ∈ G.edgeSet → y ∈ G.edgeSet → (∀ v, v ∈ x → v ∉ y) →
      (I.filter fun i => x ∈ (H i).edgeSet ∧ y ∈ (H i).edgeSet).card ≤ w) :
    ∑ i ∈ I, (CrossingNumber (H i) : ℝ) ≤ (CrossingNumber G : ℝ) * w := by
  obtain ⟨C, e, f, hC, hef, hsp, -⟩ := crossing_profile G
  calc ∑ i ∈ I, (CrossingNumber (H i) : ℝ)
      ≤ ∑ i ∈ I, ((C.filter fun p => e p ∈ (H i).edgeSet ∧ f p ∈ (H i).edgeSet).card : ℝ) := by
        refine sum_le_sum fun i _ => ?_
        have h := hsp (H i) (hH i)
        norm_cast
    _ = ∑ p ∈ C, ((I.filter fun i => e p ∈ (H i).edgeSet ∧ f p ∈ (H i).edgeSet).card : ℝ) := by
        simp only [card_filter, Nat.cast_sum]
        exact sum_comm
    _ ≤ ∑ p ∈ C, (w : ℝ) := by
        refine sum_le_sum fun p hp => ?_
        obtain ⟨h1, h2, h3⟩ := hef p hp
        exact_mod_cast hw _ _ h1 h2 h3
    _ = (CrossingNumber G : ℝ) * w := by rw [sum_const, nsmul_eq_mul, hC]

lemma choose5 (Q : ℕ) : ((Q + 5).choose 5 : ℝ) * 120 = (Q + 5) * (Q + 4) * (Q + 3) * (Q + 2) * (Q + 1) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (Q + 5) 5
  have h' : ((Q + 5).descFactorial 5 : ℝ) = (Nat.factorial 5 : ℕ) * ((Q + 5).choose 5 : ℕ) := by exact_mod_cast h
  simp [Nat.descFactorial, Nat.factorial] at h'
  push_cast at h'
  linear_combination -h'

lemma choose3 (Q : ℕ) : ((Q + 3).choose 3 : ℝ) * 6 = (Q + 3) * (Q + 2) * (Q + 1) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (Q + 3) 3
  have h' : ((Q + 3).descFactorial 3 : ℝ) = (Nat.factorial 3 : ℕ) * ((Q + 3).choose 3 : ℕ) := by exact_mod_cast h
  simp [Nat.descFactorial, Nat.factorial] at h'
  push_cast at h'
  linear_combination -h'

lemma mem_bip_edgeSet {V : Type*} {A B : Finset V} {a b : V} :
    s(a, b) ∈ (bip A B).edgeSet ↔ a ≠ b ∧ ((a ∈ A ∧ b ∈ B) ∨ (b ∈ A ∧ a ∈ B)) := by
  rw [SimpleGraph.mem_edgeSet, bip_adj]

open Classical in
/-- **(2.5)** From Kleitman's bound by sampling 5-sets: for `q ≥ 7`,
`cr(K_q) ≥ q(q−1)(q−2)(q−3)(q−7) / (80 (q−6))`. -/
theorem cq_bound {V : Type*} [Fintype V] [Nonempty V] (hK : KleitmanHyp V)
    (hq : 7 ≤ Fintype.card V) :
    (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) *
        ((Fintype.card V : ℝ) - 3) * ((Fintype.card V : ℝ) - 7) / (80 * ((Fintype.card V : ℝ) - 6)) ≤
      CrossingNumber (⊤ : SimpleGraph V) := by
  set q := Fintype.card V with hqdef
  let I := (univ : Finset V).powersetCard 5
  let H : Finset V → SimpleGraph V := fun A => bip A Aᶜ
  have hsum := sum_spanning_le (⊤ : SimpleGraph V) I H (fun _ => le_top) (4 * (q - 4).choose 3) ?_
  swap
  · intro x y hx hy hxy
    induction x using Sym2.ind with
    | h x1 y1 =>
    induction y using Sym2.ind with
    | h x2 y2 =>
    have n1 : x1 ≠ y1 := by simpa using hx
    have d1 : x1 ≠ x2 := fun h => hxy x1 (Sym2.mem_mk_left _ _) (h ▸ Sym2.mem_mk_left _ _)
    have d2 : x1 ≠ y2 := fun h => hxy x1 (Sym2.mem_mk_left _ _) (h ▸ Sym2.mem_mk_right _ _)
    have d3 : y1 ≠ x2 := fun h => hxy y1 (Sym2.mem_mk_right _ _) (h ▸ Sym2.mem_mk_left _ _)
    have d4 : y1 ≠ y2 := fun h => hxy y1 (Sym2.mem_mk_right _ _) (h ▸ Sym2.mem_mk_right _ _)
    have n2 : x2 ≠ y2 := by simpa using hy
    let cls : V → V → V → V → Finset (Finset V) := fun a b c d =>
      I.filter fun A => ({a, c} : Finset V) ⊆ A ∧ Disjoint ({b, d} : Finset V) A
    have hcls : ∀ a b c d : V, a ≠ c → b ≠ d → a ≠ b → a ≠ d → c ≠ b → c ≠ d →
        (cls a b c d).card = (q - 4).choose 3 := by
      intro a b c d hac hbd hab had hcb hcd
      have hT : ({a, c} : Finset V).card = 2 := card_pair hac
      have hU : ({b, d} : Finset V).card = 2 := card_pair hbd
      have hTU : Disjoint ({a, c} : Finset V) {b, d} := by
        simp [disjoint_left, hab, had, hcb, hcd]
      have := card_TU univ {a, c} {b, d} (subset_univ _) (subset_univ _) hTU (k := 5) (by omega)
      rw [hT, hU, card_univ] at this
      exact this
    have hsub : (I.filter fun A => s(x1, y1) ∈ (H A).edgeSet ∧ s(x2, y2) ∈ (H A).edgeSet) ⊆
        cls x1 y1 x2 y2 ∪ cls x1 y1 y2 x2 ∪ cls y1 x1 x2 y2 ∪ cls y1 x1 y2 x2 := by
      intro A hA
      rw [mem_filter] at hA
      obtain ⟨hAI, h1, h2⟩ := hA
      simp only [H, mem_bip_edgeSet, mem_compl] at h1 h2
      have mk : ∀ a b c d : V, a ∈ A → c ∈ A → b ∉ A → d ∉ A → A ∈ cls a b c d := by
        intro a b c d ha hc hb hd
        refine mem_filter.mpr ⟨hAI, ?_, ?_⟩
        · intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption
        · rw [disjoint_left]; intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption
      simp only [mem_union]
      rcases h1.2 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h2.2 with ⟨a2, b2⟩ | ⟨a2, b2⟩
      · exact Or.inl (Or.inl (Or.inl (mk _ _ _ _ a1 a2 b1 b2)))
      · exact Or.inl (Or.inl (Or.inr (mk _ _ _ _ a1 a2 b1 b2)))
      · exact Or.inl (Or.inr (mk _ _ _ _ a1 a2 b1 b2))
      · exact Or.inr (mk _ _ _ _ a1 a2 b1 b2)
    refine (card_le_card hsub).trans ?_
    refine (card_union_le _ _).trans ?_
    have e1 := hcls x1 y1 x2 y2 d1 d4 n1 d2 d3.symm n2
    have e2 := hcls x1 y1 y2 x2 d2 d3 n1 d1 d4.symm n2.symm
    have e3 := hcls y1 x1 x2 y2 d3 d2 n1.symm d4 d1.symm n2
    have e4 := hcls y1 x1 y2 x2 d4 d1 n1.symm d3 d2.symm n2.symm
    have := card_union_le (cls x1 y1 x2 y2 ∪ cls x1 y1 y2 x2) (cls y1 x1 x2 y2)
    have := card_union_le (cls x1 y1 x2 y2) (cls x1 y1 y2 x2)
    omega
  have hlow : ∀ A ∈ I, ((q : ℝ) - 5) * ((q : ℝ) - 7) ≤ CrossingNumber (H A) := by
    intro A hA
    have hA5 := (mem_powersetCard.mp hA).2
    have hc : (Aᶜ).card = q - 5 := by rw [card_compl, hA5]
    have hk := hK A Aᶜ disjoint_compl_right hA5
    rw [hc] at hk
    have hz := Z5_ge (q - 5) (by omega)
    push_cast [show 5 ≤ q by omega] at hz
    have e : ((q : ℝ) - 5 - 2) = (q : ℝ) - 7 := by ring
    rw [e] at hz
    exact hz.trans hk
  have hsum2 : ((q.choose 5 : ℕ) : ℝ) * (((q : ℝ) - 5) * ((q : ℝ) - 7)) ≤
      (CrossingNumber (⊤ : SimpleGraph V) : ℝ) * ((4 * (q - 4).choose 3 : ℕ) : ℝ) := by
    refine le_trans ?_ hsum
    have := sum_le_sum hlow
    rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul] at this
    exact this
  obtain ⟨Q, hQ⟩ : ∃ Q, q = Q + 7 := ⟨q - 7, by omega⟩
  rw [hQ] at hsum2 ⊢
  have c5 := choose5 (Q + 2)
  have c3 := choose3 Q
  rw [show Q + 2 + 5 = Q + 7 by ring] at c5
  rw [show Q + 7 - 4 = Q + 3 by omega] at hsum2
  push_cast at hsum2 c5 c3 ⊢
  have hQ0 : (0 : ℝ) ≤ Q := Q.cast_nonneg
  rw [div_le_iff₀ (by linarith)]
  have key : ((Q : ℝ) + 3) * (Q + 2) * ((CrossingNumber (⊤ : SimpleGraph V) : ℝ) * (80 * ((Q : ℝ) + 7 - 6))) ≥
      ((Q : ℝ) + 3) * (Q + 2) * (((Q : ℝ) + 7) * ((Q : ℝ) + 7 - 1) * ((Q : ℝ) + 7 - 2) *
        ((Q : ℝ) + 7 - 3) * ((Q : ℝ) + 7 - 7)) := by
    set CN := (CrossingNumber (⊤ : SimpleGraph V) : ℝ)
    set C5 := ((Q + 7).choose 5 : ℝ)
    set C3 := ((Q + 3).choose 3 : ℝ)
    calc ((Q : ℝ) + 3) * (Q + 2) * (((Q : ℝ) + 7) * ((Q : ℝ) + 7 - 1) * ((Q : ℝ) + 7 - 2) *
          ((Q : ℝ) + 7 - 3) * ((Q : ℝ) + 7 - 7))
        = 120 * (C5 * (((Q : ℝ) + 7 - 5) * ((Q : ℝ) + 7 - 7))) := by
          rw [show 120 * (C5 * (((Q : ℝ) + 7 - 5) * ((Q : ℝ) + 7 - 7))) =
            (C5 * 120) * (((Q : ℝ) + 7 - 5) * ((Q : ℝ) + 7 - 7)) by ring, c5]; ring
      _ ≤ 120 * (CN * (4 * C3)) := by linarith
      _ = 80 * CN * (C3 * 6) := by ring
      _ = _ := by rw [c3]; ring
  exact le_of_mul_le_mul_left key (by positivity)

lemma bip_mono {V : Type*} {S A B : Finset V} (h : S ⊆ A) : bip S B ≤ bip A B := by
  intro u v huv
  rw [bip_adj] at huv ⊢
  rcases huv with ⟨hne, ⟨a, b⟩ | ⟨a, b⟩⟩
  · exact ⟨hne, Or.inl ⟨h a, b⟩⟩
  · exact ⟨hne, Or.inr ⟨h a, b⟩⟩

lemma bip_endpoint {V : Type*} {A B : Finset V} (hAB : Disjoint A B) {e : Sym2 V}
    (he : e ∈ (bip A B).edgeSet) :
    ∃ a ∈ e, a ∈ A ∧ ∀ S ⊆ A, e ∈ (bip S B).edgeSet → a ∈ S := by
  induction e using Sym2.ind with
  | h x y =>
  rw [mem_bip_edgeSet] at he
  rcases he with ⟨hne, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩
  · refine ⟨x, Sym2.mem_mk_left _ _, hx, fun S hS h => ?_⟩
    rw [mem_bip_edgeSet] at h
    rcases h.2 with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1
    · exact absurd hy (disjoint_left.mp hAB (hS h1))
  · refine ⟨y, Sym2.mem_mk_right _ _, hy, fun S hS h => ?_⟩
    rw [mem_bip_edgeSet] at h
    rcases h.2 with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd hx (disjoint_left.mp hAB (hS h1))
    · exact h1

open Classical in
/-- **Lemma 2.7** From Kleitman's bound by sampling 5-subsets of the larger side:
`cr(K_{c,t}) ≥ (c(c−1)/5) ⌊t/2⌋ ⌊(t−1)/2⌋` for `c ≥ 5`. -/
theorem kct_bound {V : Type*} [Fintype V] [Nonempty V] (hK : KleitmanHyp V)
    (A B : Finset V) (hAB : Disjoint A B) (hc : 5 ≤ A.card) :
    (A.card : ℝ) * ((A.card : ℝ) - 1) / 5 * ((B.card / 2 : ℕ) : ℝ) * (((B.card - 1) / 2 : ℕ) : ℝ) ≤
      CrossingNumber (bip A B) := by
  let I := A.powersetCard 5
  let H : Finset V → SimpleGraph V := fun S => bip (S ∩ A) B
  have hsum := sum_spanning_le (bip A B) I H (fun S => bip_mono inter_subset_right)
    ((A.card - 2).choose 3) ?_
  swap
  · intro x y hx hy hxy
    obtain ⟨a1, ha1x, ha1, h1⟩ := bip_endpoint hAB hx
    obtain ⟨a2, ha2y, ha2, h2⟩ := bip_endpoint hAB hy
    have hne : a1 ≠ a2 := fun h => hxy a1 ha1x (h ▸ ha2y)
    have hsub : (I.filter fun S => x ∈ (H S).edgeSet ∧ y ∈ (H S).edgeSet) ⊆
        (A.powersetCard 5).filter fun S => ({a1, a2} : Finset V) ⊆ S ∧ Disjoint (∅ : Finset V) S := by
      intro S hS
      rw [mem_filter] at hS ⊢
      obtain ⟨hSI, hxS, hyS⟩ := hS
      refine ⟨hSI, ?_, disjoint_empty_left _⟩
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact (mem_inter.mp (h1 _ inter_subset_right hxS)).1
      · exact (mem_inter.mp (h2 _ inter_subset_right hyS)).1
    refine (card_le_card hsub).trans (le_of_eq ?_)
    have := card_TU A {a1, a2} ∅ (by
      intro v hv; simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> assumption)
      (empty_subset _) (disjoint_empty_right _) (k := 5) (by rw [card_pair hne]; omega)
    rw [card_pair hne, card_empty] at this
    simpa using this
  have hlow : ∀ S ∈ I, ((Z5 B.card : ℕ) : ℝ) ≤ CrossingNumber (H S) := by
    intro S hS
    obtain ⟨hSA, hS5⟩ := mem_powersetCard.mp hS
    have e : S ∩ A = S := inter_eq_left.mpr hSA
    have := hK S B (disjoint_of_subset_left hSA hAB) hS5
    show _ ≤ ((CrossingNumber (bip (S ∩ A) B) : ℕ) : ℝ)
    rw [cn_congr (congrArg (fun T => bip T B) e)]
    exact this
  have hsum2 : ((A.card.choose 5 : ℕ) : ℝ) * ((Z5 B.card : ℕ) : ℝ) ≤
      (CrossingNumber (bip A B) : ℝ) * (((A.card - 2).choose 3 : ℕ) : ℝ) := by
    refine le_trans ?_ hsum
    have := sum_le_sum hlow
    rw [sum_const, card_powersetCard, nsmul_eq_mul] at this
    exact this
  obtain ⟨c, hcd⟩ : ∃ c, A.card = c + 5 := ⟨A.card - 5, by omega⟩
  rw [hcd] at hsum2 ⊢
  rw [show c + 5 - 2 = c + 3 by omega] at hsum2
  have c5 := choose5 c
  have c3 := choose3 c
  simp only [Z5] at hsum2
  push_cast at hsum2 c5 c3 ⊢
  set CN := (CrossingNumber (bip A B) : ℝ)
  set C5 := ((c + 5).choose 5 : ℝ)
  set C3 := ((c + 3).choose 3 : ℝ)
  set F := ((B.card / 2 : ℕ) : ℝ) * (((B.card - 1) / 2 : ℕ) : ℝ)
  have hC3 : 0 < C3 := by
    have : (0 : ℝ) < ((c : ℝ) + 3) * (c + 2) * (c + 1) := by positivity
    nlinarith
  have hc0 : (0 : ℝ) ≤ c := c.cast_nonneg
  have key : C3 * (((c : ℝ) + 5) * ((c : ℝ) + 5 - 1) / 5 * F) ≤ C3 * CN := by
    have : C3 * (((c : ℝ) + 5) * ((c : ℝ) + 5 - 1) / 5 * F) = (C5 * 120) * F / 30 := by
      rw [c5, show C3 = (C3 * 6) / 6 by ring, c3]; ring
    rw [this]
    have h4 : C5 * (4 * F) ≤ CN * C3 := by
      simpa [F, mul_assoc] using hsum2
    nlinarith
  have := le_of_mul_le_mul_left key hC3
  simpa [F, mul_assoc] using this

end OMA.AlbertsonFoundations.Sampling

#print axioms OMA.AlbertsonFoundations.Sampling.cq_bound
#print axioms OMA.AlbertsonFoundations.Sampling.kct_bound
#print axioms OMA.AlbertsonFoundations.Sampling.sampling_lemma
