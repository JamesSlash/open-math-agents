/-
# Terminal factors II (Sadhu, Lemma 3.3)

`H` `k`-critical, `α(H) ≤ 2`, `ω(H) ≤ c`, `ℓ` = number of components of `Hᶜ`. Then `ℓ ≤ c`,
`|H| = 2k - ℓ` and `m(H) ≥ C(2k-ℓ, 2) - (k-ℓ)(c-ℓ+1) - ⌊(c-ℓ+1)/2⌋`.
-/
import AlbertsonComb.Terminal1

open Finset

set_option linter.unusedSectionVars false

namespace AlbertsonComb

/-- The superadditivity estimate behind Sadhu's `ψ`-argument. -/
lemma terminal_arith {ι : Type*} [DecidableEq ι] (s : Finset ι) (K A : ι → ℕ)
    (hK : ∀ i, 1 ≤ K i) (hA : ∀ i, 1 ≤ A i) (hKA : ∀ i, 2 ≤ K i → 2 ≤ A i) :
    ∑ i ∈ s, (2 * K i - 1) * (if K i = 1 then 0 else A i) +
        (if ∑ i ∈ s, (K i - 1) = 0 then 1 else 0) ≤
      (2 * ∑ i ∈ s, (K i - 1) + 1) * (∑ i ∈ s, (A i - 1) + 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [sum_insert hj, sum_insert hj, sum_insert hj]
    generalize ∑ i ∈ s, (2 * K i - 1) * (if K i = 1 then 0 else A i) = T at ih ⊢
    generalize ∑ i ∈ s, (K i - 1) = M at ih ⊢
    generalize ∑ i ∈ s, (A i - 1) = P at ih ⊢
    obtain ⟨m, hm⟩ : ∃ m, K j = m + 1 := ⟨K j - 1, by have := hK j; omega⟩
    obtain ⟨p, hp⟩ : ∃ p, A j = p + 1 := ⟨A j - 1, by have := hA j; omega⟩
    have hKA' := hKA j
    rw [hm, hp]
    rw [hm, hp] at hKA'
    simp only [Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp only [if_true, mul_zero, zero_add] at *
      split_ifs at ih ⊢ <;> nlinarith
    · have hp0 : 1 ≤ p := by have := hKA' (by omega); omega
      have h1 : m + 1 ≠ 1 := by omega
      have h2 : m + M ≠ 0 := by omega
      simp only [h1, h2, if_false, add_zero]
      have h3 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [h3]
      rcases Nat.eq_zero_or_pos M with rfl | hM0
      · simp only [if_true] at ih; nlinarith
      · simp only [show M ≠ 0 by omega, if_false, add_zero] at ih; nlinarith

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ}

open Classical in
lemma card_filter_part (i : Hᶜ.ConnectedComponent) :
    (univ.filter (fun x => Hᶜ.connectedComponentMk x = i)).card = Fintype.card (part H i) := by
  rw [← Fintype.card_subtype]; exact Fintype.card_congr (Equiv.refl _)

/-- **Sadhu, Lemma 3.3 (terminal factors).** -/
theorem terminal (h : IsCritical H k) (hα : NoIndep3 H) {c : ℕ}
    (hω : ∀ s : Finset V, H.IsClique (s : Set V) → s.card ≤ c) :
    Fintype.card Hᶜ.ConnectedComponent ≤ c ∧
    Fintype.card V = 2 * k - Fintype.card Hᶜ.ConnectedComponent ∧
    (2 * k - Fintype.card Hᶜ.ConnectedComponent).choose 2 -
        ((k - Fintype.card Hᶜ.ConnectedComponent) * (c - Fintype.card Hᶜ.ConnectedComponent + 1) +
          (c - Fintype.card Hᶜ.ConnectedComponent + 1) / 2) ≤ #H.edgeFinset := by
  classical
  -- maximum cliques inside each factor
  have hmax : ∀ i, ∃ s : Finset V, (∀ x ∈ s, Hᶜ.connectedComponentMk x = i) ∧
      H.IsClique (s : Set V) ∧ ∀ t : Finset V, (∀ x ∈ t, Hᶜ.connectedComponentMk x = i) →
        H.IsClique (t : Set V) → t.card ≤ s.card := by
    intro i
    let T : Finset (Finset V) := (univ : Finset V).powerset.filter
      (fun s => (∀ x ∈ s, Hᶜ.connectedComponentMk x = i) ∧ H.IsClique (s : Set V))
    have hT : T.Nonempty := ⟨∅, by simp [T]⟩
    obtain ⟨s, hs, hmx⟩ := T.exists_max_image card hT
    simp only [T, mem_filter, mem_powerset] at hs
    exact ⟨s, hs.2.1, hs.2.2, fun t ht1 ht2 => hmx t (by simp only [T, mem_filter, mem_powerset]; exact ⟨subset_univ _, ht1, ht2⟩)⟩
  choose s hs1 hs2 hs3 using hmax
  have ha1 : ∀ i, 1 ≤ (s i).card := by
    intro i
    obtain ⟨x, hx⟩ := part_nonempty (H := H) i
    have := hs3 i {x} (by intro y hy; rw [mem_singleton.mp hy]; exact hx) (by simp)
    simpa using this
  have ha2 : ∀ i, 2 ≤ kf H i → 2 ≤ (s i).card := by
    intro i hk2
    by_contra hlt
    have hno : ∀ x y : V, Hᶜ.connectedComponentMk x = i → Hᶜ.connectedComponentMk y = i →
        ¬ H.Adj x y := by
      intro x y hx hy hxy
      have := hs3 i {x, y}
        (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
        (by rw [coe_pair]; exact SimpleGraph.isClique_pair.mpr (fun _ => hxy))
      rw [card_pair hxy.ne] at this; omega
    obtain ⟨hc, -, -⟩ := h.part_critical i
    exact hc.2.1 ((SimpleGraph.Coloring.mk (G := H.induce (part H i)) (fun _ => (0 : Fin 1))
      (fun {a b} hab _ => hno a b a.2 b.2 hab)).colorable.mono (by simp; omega))
  have hsa : ∑ i, (s i).card ≤ c := by
    have hU : H.IsClique ((univ.biUnion s : Finset V) : Set V) := by
      intro x hx y hy hxy
      simp only [coe_biUnion, coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion,
        mem_coe] at hx hy
      obtain ⟨i, hi⟩ := hx
      obtain ⟨j, hj⟩ := hy
      by_cases hij : i = j
      · subst hij; exact hs2 i hi hj hxy
      · exact cross (by rw [hs1 i x hi, hs1 j y hj]; exact hij)
    have hdisj : ∀ i ∈ (univ : Finset Hᶜ.ConnectedComponent), ∀ j ∈ univ, i ≠ j →
        Disjoint (s i) (s j) := fun i _ j _ hij =>
      disjoint_left.mpr (fun {x} hi hj => hij ((hs1 i x hi).symm.trans (hs1 j x hj)))
    rw [← card_biUnion hdisj]; exact hω _ hU
  let bnd : Hᶜ.ConnectedComponent → ℕ := fun i => if kf H i = 1 then 0 else (s i).card
  -- degrees in the complement
  have hdeg : ∀ x, Hᶜ.degree x ≤ bnd (Hᶜ.connectedComponentMk x) := by
    intro x
    have hN : ∀ y ∈ Hᶜ.neighborFinset x, Hᶜ.connectedComponentMk y = Hᶜ.connectedComponentMk x :=
      fun y hy => (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
        ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)).symm
    simp only [bnd]
    split_ifs with h1
    · have hc1 : Fintype.card (part H (Hᶜ.connectedComponentMk x)) = 1 := by
        rw [h.card_part hα]; omega
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Nat.le_zero, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro y hy
      have hy' := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
      have : (⟨y, hN y hy⟩ : part H (Hᶜ.connectedComponentMk x)) = ⟨x, rfl⟩ :=
        Fintype.card_le_one_iff.mp hc1.le _ _
      exact hy'.ne (congrArg Subtype.val this).symm
    · have hcl : H.IsClique ((Hᶜ.neighborFinset x : Finset V) : Set V) := by
        intro y hy z hz hyz
        rw [mem_coe, SimpleGraph.mem_neighborFinset] at hy hz
        rcases hα x y z hy.ne hyz hz.ne with h2 | h2 | h2
        · exact absurd h2 ((SimpleGraph.compl_adj _ _ _).mp hy).2
        · exact h2
        · exact absurd h2 ((SimpleGraph.compl_adj _ _ _).mp hz).2
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact hs3 _ _ hN hcl
  have hsumb : ∑ x, bnd (Hᶜ.connectedComponentMk x) =
      ∑ i, (2 * kf H i - 1) * (if kf H i = 1 then 0 else (s i).card) := by
    rw [← Finset.sum_fiberwise univ (Hᶜ.connectedComponentMk) (fun x => bnd (Hᶜ.connectedComponentMk x))]
    refine sum_congr rfl (fun i _ => ?_)
    rw [sum_congr rfl (fun x hx => show bnd (Hᶜ.connectedComponentMk x) = bnd i by
      rw [(mem_filter.mp hx).2]), sum_const, smul_eq_mul, card_filter_part, h.card_part hα]
  have harith := terminal_arith univ (kf H) (fun i => (s i).card)
    (fun i => (h.part_critical i).2.1) ha1 ha2
  -- bookkeeping sums
  set ℓ := Fintype.card Hᶜ.ConnectedComponent with hℓ
  have hM : ∑ i, (kf H i - 1) + ℓ = k := by
    rw [← h.sum_kf, hℓ, ← card_univ, card_eq_sum_ones, ← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by have := (h.part_critical i).2.1; omega)
  have hP : ∑ i, ((s i).card - 1) + ℓ ≤ c := by
    rw [hℓ, ← card_univ, card_eq_sum_ones, ← sum_add_distrib]
    refine le_trans (le_of_eq (sum_congr rfl (fun i _ => ?_))) hsa
    have := ha1 i; omega
  have hn : Fintype.card V = 2 * ∑ i, (kf H i - 1) + ℓ := by
    have : Fintype.card V = ∑ i, Fintype.card (part H i) := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv (Hᶜ.connectedComponentMk)).symm
    rw [this, hℓ, ← card_univ, card_eq_sum_ones, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by
      rw [h.card_part hα]; have := (h.part_critical i).2.1; omega)
  -- the complement degree sum
  have hD : ∑ x, Hᶜ.degree x ≤ (2 * (k - ℓ) + 1) * (c - ℓ + 1) := by
    calc ∑ x, Hᶜ.degree x ≤ ∑ x, bnd (Hᶜ.connectedComponentMk x) := sum_le_sum (fun x _ => hdeg x)
      _ ≤ _ := by
        rw [hsumb]
        refine le_trans (Nat.le_of_add_right_le harith) ?_
        apply Nat.mul_le_mul <;> omega
  have hsum : ∑ x, Hᶜ.degree x + ∑ x, H.degree x = Fintype.card V * (Fintype.card V - 1) := by
    rw [← sum_add_distrib, sum_congr rfl (fun x _ => show Hᶜ.degree x + H.degree x =
      Fintype.card V - 1 by rw [SimpleGraph.degree_compl]; have := H.degree_lt_card_verts x; omega)]
    simp
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges (G := H)] at hsum
  have hnn : Fintype.card V = 2 * k - ℓ := by omega
  refine ⟨by omega, hnn, ?_⟩
  rw [Nat.choose_two_right, ← hnn]
  have e1 : (2 * (k - ℓ) + 1) * (c - ℓ + 1) = 2 * ((k - ℓ) * (c - ℓ + 1)) + (c - ℓ + 1) := by ring
  rw [e1] at hD
  generalize Fintype.card V * (Fintype.card V - 1) = N at hsum ⊢
  generalize (k - ℓ) * (c - ℓ + 1) = X at hD ⊢
  omega

end AlbertsonComb

#print axioms AlbertsonComb.terminal
