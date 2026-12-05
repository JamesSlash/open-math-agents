/-
# Two-part (maximum-clique) sampling (Sadhu, §5.1, Lemma 5.1)

Fix a vertex set `Q` (later: a maximum clique, `|Q| = w`) and its complement `O = Qᶜ`
(`|O| = t`). Sample `A ⊆ O` with `|A| = u` and `B ⊆ Q` with `|B| = v`. If every sample `A ∪ B`
satisfies `cr ≥ 5 e − I`, then summing over the `C(t,u) C(w,v)` samples (double counting
edges by their number `k ≤ 2` of endpoints in `O`, and the crossings of a crossing-minimal
drawing without adjacent crossings by their number `j ≤ 4` of endpoints in `O`):

`5 Σ_k a_k C(t−k, u−k) C(w−2+k, v−2+k) − I C(t,u) C(w,v) ≤ Σ_j c_j C(t−j, u−j) C(w−4+j, v−4+j)`,

where `a_k` counts edges and `c_j` crossings by type; `Σ c_j = cr(G)` and `c_0 ≥ cr(G[Q])`.
This is the counting behind Sadhu's (5.4)–(5.6), in the form of the foundations'
`sampling_lemma` (`Albertson.Sampling`, `crossing_profile`).
-/
import Albertson.Sampling

open Finset OMA.AlbertsonFoundations.Sampling

namespace AlbertsonA

/-- The `u`-subsets of `S` containing `T ⊆ S` number `C(|S| − |T|, u − |T|)`. -/
lemma card_supersets_in {α : Type*} [DecidableEq α] (S T : Finset α) {u : ℕ} (hTS : T ⊆ S)
    (hT : #T ≤ u) :
    #((S.powersetCard u).filter (T ⊆ ·)) = (#S - #T).choose (u - #T) := by
  rw [← card_sdiff_of_subset hTS, ← card_powersetCard]
  refine card_nbij' (fun A => A \ T) (fun B => B ∪ T) ?_ ?_ ?_ ?_
  · intro A hA
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard] at hA
    simp only [mem_coe, mem_powersetCard]
    exact ⟨sdiff_subset_sdiff hA.1.1 le_rfl, by rw [card_sdiff_of_subset hA.2, hA.1.2]⟩
  · intro B hB
    simp only [mem_coe, mem_powersetCard] at hB
    have hd : Disjoint B T := by
      rw [disjoint_left]; intro a ha haT; exact (mem_sdiff.mp (hB.1 ha)).2 haT
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard]
    refine ⟨⟨union_subset (hB.1.trans sdiff_subset) hTS, ?_⟩, subset_union_right⟩
    rw [card_union_of_disjoint hd, hB.2]; omega
  · intro A hA
    simp only [coe_filter, Set.mem_ofPred_eq, mem_powersetCard] at hA
    exact sdiff_union_of_subset hA.2
  · intro B hB
    simp only [mem_coe, mem_powersetCard] at hB
    have hd : Disjoint B T := by
      rw [disjoint_left]; intro a ha haT; exact (mem_sdiff.mp (hB.1 ha)).2 haT
    exact union_sdiff_cancel_right hd

/-- Two-part samples containing `T`: the outside and inside parts of `T` are chosen
independently. -/
lemma card_pairs_supersets {α : Type*} [DecidableEq α] (O Q T : Finset α) (hOQ : Disjoint O Q)
    (hT : T ⊆ O ∪ Q) {u v : ℕ} (hu : #(T ∩ O) ≤ u) (hv : #(T ∩ Q) ≤ v) :
    #((O.powersetCard u ×ˢ Q.powersetCard v).filter (fun AB => T ⊆ AB.1 ∪ AB.2)) =
      (#O - #(T ∩ O)).choose (u - #(T ∩ O)) * (#Q - #(T ∩ Q)).choose (v - #(T ∩ Q)) := by
  have e : (O.powersetCard u ×ˢ Q.powersetCard v).filter (fun AB => T ⊆ AB.1 ∪ AB.2) =
      ((O.powersetCard u).filter (T ∩ O ⊆ ·)) ×ˢ ((Q.powersetCard v).filter (T ∩ Q ⊆ ·)) := by
    ext ⟨A, B⟩
    simp only [mem_filter, mem_product, mem_powersetCard]
    constructor
    · rintro ⟨⟨⟨hA, hAc⟩, hB, hBc⟩, hT'⟩
      refine ⟨⟨⟨hA, hAc⟩, fun x hx => ?_⟩, ⟨hB, hBc⟩, fun x hx => ?_⟩
      · rw [mem_inter] at hx
        rcases mem_union.mp (hT' hx.1) with h | h
        · exact h
        · exact absurd (hB h) (disjoint_left.mp hOQ hx.2)
      · rw [mem_inter] at hx
        rcases mem_union.mp (hT' hx.1) with h | h
        · exact absurd hx.2 (disjoint_left.mp hOQ (hA h))
        · exact h
    · rintro ⟨⟨⟨hA, hAc⟩, h1⟩, ⟨hB, hBc⟩, h2⟩
      refine ⟨⟨⟨hA, hAc⟩, hB, hBc⟩, fun x hx => ?_⟩
      rcases mem_union.mp (hT hx) with h | h
      · exact mem_union_left _ (h1 (mem_inter.mpr ⟨hx, h⟩))
      · exact mem_union_right _ (h2 (mem_inter.mpr ⟨hx, h⟩))
  rw [e, card_product, card_supersets_in _ _ inter_subset_right hu,
    card_supersets_in _ _ inter_subset_right hv]

/-- Regrouping a sum by the values of a bounded statistic. -/
lemma sum_by_value {ι : Type*} [DecidableEq ι] (s : Finset ι) (k : ι → ℕ) (N : ℕ)
    (hk : ∀ i ∈ s, k i < N) (g : ℕ → ℝ) :
    ∑ i ∈ s, g (k i) = ∑ j ∈ range N, (#(s.filter (k · = j)) : ℝ) * g j := by
  rw [← sum_fiberwise_of_maps_to (g := k) (t := range N) (fun i hi => mem_range.mpr (hk i hi))]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2] : ∀ i ∈ s.filter (k · = j),
    g (k i) = g j), sum_const, nsmul_eq_mul]

/-- `|T ∩ Q| = |T| − |T ∩ Qᶜ|`. -/
lemma card_inter_compl {α : Type*} [Fintype α] [DecidableEq α] (T Q : Finset α) :
    #(T ∩ Q) + #(T ∩ Qᶜ) = #T := by
  rw [← card_union_of_disjoint]
  · congr 1; ext x; by_cases h : x ∈ Q <;> simp [h]
  · rw [disjoint_left]; intro x hx hx'
    exact (mem_compl.mp (mem_inter.mp hx').2) (mem_inter.mp hx).2

open Classical in
/-- **Two-part sampling** (counting form of Sadhu's maximum-clique sample). -/
theorem clique_sampling {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (Q : Finset V) {u v : ℕ} (hu : 4 ≤ u) (hv : 4 ≤ v) (I : ℝ)
    (hyp : ∀ A ∈ Qᶜ.powersetCard u, ∀ B ∈ Q.powersetCard v,
      5 * ((G.induce ((A ∪ B : Finset V) : Set V)).edgeFinset.card : ℝ) - I ≤
        CrossingNumber (G.induce ((A ∪ B : Finset V) : Set V))) :
    ∃ c : ℕ → ℕ, ∑ j ∈ range 5, c j = CrossingNumber G ∧
      CrossingNumber (G.induce (Q : Set V)) ≤ c 0 ∧
      5 * ∑ k ∈ range 3, (#(G.edgeFinset.filter fun e => #(e.toFinset ∩ Qᶜ) = k) : ℝ) *
          ((#Qᶜ - k).choose (u - k) * (#Q - (2 - k)).choose (v - (2 - k)) : ℕ) -
        I * ((#Qᶜ).choose u * (#Q).choose v : ℕ) ≤
      ∑ j ∈ range 5, (c j : ℝ) *
        ((#Qᶜ - j).choose (u - j) * (#Q - (4 - j)).choose (v - (4 - j)) : ℕ) := by
  classical
  obtain ⟨C, e, f, hC, hef, -, hind⟩ := crossing_profile G
  set P := Qᶜ.powersetCard u ×ˢ Q.powersetCard v with hP
  have hdisj : Disjoint Qᶜ Q := by
    rw [disjoint_left]; intro x hx hx'; exact (mem_compl.mp hx) hx'
  have hcov : ∀ T : Finset V, T ⊆ Qᶜ ∪ Q := fun T x _ => by
    by_cases h : x ∈ Q <;> simp [h]
  -- the vertex sets of the crossings
  let vs : EuclideanSpace ℝ (Fin 2) → Finset V := fun p => (e p).toFinset ∪ (f p).toFinset
  have hvs : ∀ p ∈ C, #(vs p) = 4 := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hef p hp
    have hd : Disjoint (e p).toFinset (f p).toFinset := by
      rw [disjoint_left]; intro x hx hx'
      exact h3 x (Sym2.mem_toFinset.mp hx) (Sym2.mem_toFinset.mp hx')
    simp only [vs]
    rw [card_union_of_disjoint hd, Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet h1),
      Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet h2)]
  let jv : EuclideanSpace ℝ (Fin 2) → ℕ := fun p => #(vs p ∩ Qᶜ)
  have hjv : ∀ p ∈ C, jv p < 5 ∧ #(vs p ∩ Q) = 4 - jv p := by
    intro p hp
    have h1 := card_inter_compl (vs p) Q
    have h2 := hvs p hp
    simp only [jv]; omega
  -- the edges
  let ke : Sym2 V → ℕ := fun x => #(x.toFinset ∩ Qᶜ)
  have hke : ∀ x ∈ G.edgeFinset, ke x < 3 ∧ #(x.toFinset ∩ Q) = 2 - ke x := by
    intro x hx
    have h2 : #x.toFinset = 2 :=
      Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp hx))
    have h1 := card_inter_compl x.toFinset Q
    simp only [ke]; omega
  -- crossings of a sample
  have hcr : ∀ AB ∈ P, (CrossingNumber (G.induce ((AB.1 ∪ AB.2 : Finset V) : Set V)) : ℝ) ≤
      #(C.filter fun p => vs p ⊆ AB.1 ∪ AB.2) := by
    intro AB _
    have h := hind (AB.1 ∪ AB.2)
    have hf : (C.filter fun p => ∀ x, (x ∈ e p ∨ x ∈ f p) → x ∈ AB.1 ∪ AB.2) =
        C.filter fun p => vs p ⊆ AB.1 ∪ AB.2 := by
      refine filter_congr fun p _ => ?_
      simp only [vs, union_subset_iff]
      constructor
      · intro h
        exact ⟨fun x hx => h x (Or.inl (Sym2.mem_toFinset.mp hx)),
          fun x hx => h x (Or.inr (Sym2.mem_toFinset.mp hx))⟩
      · rintro ⟨h1, h2⟩ x (hx | hx)
        · exact h1 (Sym2.mem_toFinset.mpr hx)
        · exact h2 (Sym2.mem_toFinset.mpr hx)
    rw [← hf]; norm_cast
  -- edges of a sample
  have hed : ∀ AB ∈ P, ((G.induce ((AB.1 ∪ AB.2 : Finset V) : Set V)).edgeFinset.card : ℝ) =
      #(G.edgeFinset.filter fun x => x.toFinset ⊆ AB.1 ∪ AB.2) := by
    intro AB _
    rw [card_induce_edges]
    congr 2
    refine filter_congr fun x _ => ?_
    constructor
    · intro h y hy; exact h y (Sym2.mem_toFinset.mp hy)
    · intro h y hy; exact h (Sym2.mem_toFinset.mpr hy)
  -- the sum of the hypothesis over all samples
  have hsum : ∑ AB ∈ P, (5 * ((G.induce ((AB.1 ∪ AB.2 : Finset V) : Set V)).edgeFinset.card : ℝ) - I)
      ≤ ∑ AB ∈ P, (CrossingNumber (G.induce ((AB.1 ∪ AB.2 : Finset V) : Set V)) : ℝ) :=
    sum_le_sum fun AB hAB => by
      obtain ⟨hA, hB⟩ := mem_product.mp hAB
      exact hyp AB.1 hA AB.2 hB
  -- edge double count
  have hE : ∑ AB ∈ P, ((G.induce ((AB.1 ∪ AB.2 : Finset V) : Set V)).edgeFinset.card : ℝ) =
      ∑ k ∈ range 3, (#(G.edgeFinset.filter fun x => #(x.toFinset ∩ Qᶜ) = k) : ℝ) *
        ((#Qᶜ - k).choose (u - k) * (#Q - (2 - k)).choose (v - (2 - k)) : ℕ) := by
    rw [sum_congr rfl hed]
    have hswap : ∑ AB ∈ P, (#(G.edgeFinset.filter fun x => x.toFinset ⊆ AB.1 ∪ AB.2) : ℝ) =
        ∑ x ∈ G.edgeFinset, (#(P.filter fun AB => x.toFinset ⊆ AB.1 ∪ AB.2) : ℝ) := by
      simp only [card_filter, Nat.cast_sum]
      exact sum_comm
    rw [hswap]
    rw [sum_congr rfl (fun x hx => by
      rw [hP, card_pairs_supersets Qᶜ Q x.toFinset hdisj (hcov _)
        (by have := (hke x hx).1; simp only [ke] at this; omega)
        (by rw [(hke x hx).2]; omega), (hke x hx).2] :
      ∀ x ∈ G.edgeFinset, (#(P.filter fun AB => x.toFinset ⊆ AB.1 ∪ AB.2) : ℝ) =
        (((#Qᶜ - ke x).choose (u - ke x) * (#Q - (2 - ke x)).choose (v - (2 - ke x)) : ℕ) : ℝ))]
    exact sum_by_value G.edgeFinset ke 3 (fun x hx => (hke x hx).1)
      (fun k => (((#Qᶜ - k).choose (u - k) * (#Q - (2 - k)).choose (v - (2 - k)) : ℕ) : ℝ))
  -- crossing double count
  have hX : ∑ AB ∈ P, (CrossingNumber (G.induce ((AB.1 ∪ AB.2 : Finset V) : Set V)) : ℝ) ≤
      ∑ j ∈ range 5, (#(C.filter (jv · = j)) : ℝ) *
        ((#Qᶜ - j).choose (u - j) * (#Q - (4 - j)).choose (v - (4 - j)) : ℕ) := by
    refine (sum_le_sum hcr).trans (le_of_eq ?_)
    have hswap : ∑ AB ∈ P, (#(C.filter fun p => vs p ⊆ AB.1 ∪ AB.2) : ℝ) =
        ∑ p ∈ C, (#(P.filter fun AB => vs p ⊆ AB.1 ∪ AB.2) : ℝ) := by
      simp only [card_filter, Nat.cast_sum]
      exact sum_comm
    rw [hswap]
    rw [sum_congr rfl (fun p hp => by
      rw [hP, card_pairs_supersets Qᶜ Q (vs p) hdisj (hcov _)
        (by have := (hjv p hp).1; simp only [jv] at this; omega)
        (by rw [(hjv p hp).2]; omega), (hjv p hp).2] :
      ∀ p ∈ C, (#(P.filter fun AB => vs p ⊆ AB.1 ∪ AB.2) : ℝ) =
        (((#Qᶜ - jv p).choose (u - jv p) * (#Q - (4 - jv p)).choose (v - (4 - jv p)) : ℕ) : ℝ))]
    exact sum_by_value C jv 5 (fun p hp => (hjv p hp).1)
      (fun j => (((#Qᶜ - j).choose (u - j) * (#Q - (4 - j)).choose (v - (4 - j)) : ℕ) : ℝ))
  refine ⟨fun j => #(C.filter (jv · = j)), ?_, ?_, ?_⟩
  · rw [← hC]
    exact (card_eq_sum_card_fiberwise (fun p hp => mem_range.mpr (hjv p hp).1)).symm
  · refine (hind Q).trans (card_le_card fun p hp => ?_)
    rw [mem_filter] at hp ⊢
    refine ⟨hp.1, ?_⟩
    simp only [jv, card_eq_zero, eq_empty_iff_forall_notMem, mem_inter, mem_compl, not_and,
      not_not]
    intro x hx
    simp only [vs, mem_union, Sym2.mem_toFinset] at hx
    exact hp.2 x hx
  · have hcard : (#P : ℝ) = (((#Qᶜ).choose u * (#Q).choose v : ℕ) : ℝ) := by
      rw [hP, card_product, card_powersetCard, card_powersetCard]
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hE, hcard] at hsum
    linarith

end AlbertsonA

#print axioms AlbertsonA.clique_sampling
