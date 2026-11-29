/-
# Gallai's edge bound (Satz E 2.3), Sadhu (2.2)/(eq:Gallai-edge)

For a `k`-critical graph on `n` vertices the complement has at most `(n-k)² + 1` edges, i.e.
`2m ≥ n(n-1) - 2(n-k)² - 2`, equivalently `2m ≥ (k-1)n + (n-k)(2k-n) - 2`.
Proof: split along the components of the complement (`Terminal1`); an indecomposable factor
with index `k_C` has `n_C ≥ 2k_C - 1` (Gallai, `gallai`); the minimum degree bound handles
`n_C ≠ 2k_C - 1`, Dirac's theorem (`dirac_aux`) handles `n_C = 2k_C - 1`, `k_C ≥ 4`.
(Cf. Stiebitz–Storch–Toft, J. Comb. 7 (2016), Thm 8.2/8.5.)
-/
import AlbertsonComb.Dirac3

open Finset

set_option linter.unusedSectionVars false

namespace AlbertsonComb

universe u

lemma e6_factor_arith (n kk Sd : ℕ) (hk1 : 1 ≤ kk) (hg : 2 * kk - 1 ≤ n) (hmin : (kk - 1) * n ≤ Sd)
    (hdir : 4 ≤ kk → kk < n → (kk - 1) * n + (kk - 3) ≤ Sd) (hmax : Sd ≤ n * (n - 1)) :
    n * (n - 1) - Sd ≤ 2 * (n - kk) ^ 2 + (if kk < n then 2 else 0) := by
  have hkn : kk ≤ n := by omega
  obtain ⟨p, rfl⟩ : ∃ p, n = kk + p := ⟨n - kk, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, kk = c + 1 := ⟨kk - 1, by omega⟩
  simp only [Nat.add_sub_cancel_left, show c + 1 + p - 1 = c + p by omega, Nat.add_sub_cancel] at *
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [add_zero, lt_irrefl, if_false] at *
    have : (c + 1) * c ≤ Sd := by nlinarith
    rw [Nat.sub_eq_zero_of_le (by nlinarith)]
    exact Nat.zero_le _
  · rw [if_pos (by omega)]
    rcases Nat.lt_or_ge p (c + 1) with hlt | hge
    · -- tight case `n = 2k - 1`, i.e. `p = c`
      have hpc : p = c := by omega
      subst hpc
      rcases Nat.lt_or_ge p 3 with h3 | h3
      · interval_cases p <;> omega
      · have := hdir (by omega) (by omega)
        have e1 : (p + 1 + p) * (p + p) = 2 * p ^ 2 + 2 + (p * (p + 1 + p) + (p + 1 - 3)) := by
          rw [show p + 1 - 3 = p - 2 by omega]
          zify [show 2 ≤ p by omega]
          ring
        omega
    · -- `n ≥ 2k`: minimum degree suffices
      have e1 : (c + 1 + p) * (c + p) = c * (c + 1 + p) + p * (c + 1 + p) := by ring
      have e2 : p * (c + 1 + p) ≤ 2 * p ^ 2 := by nlinarith
      omega

lemma e6_sum_arith {ι : Type*} [DecidableEq ι] (s : Finset ι) (p : ι → ℕ) :
    ∑ i ∈ s, (p i ^ 2 + (if 0 < p i then 1 else 0)) + (if ∑ i ∈ s, p i = 0 then 1 else 0) ≤
      (∑ i ∈ s, p i) ^ 2 + 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [sum_insert hj, sum_insert hj]
    generalize ∑ i ∈ s, (p i ^ 2 + (if 0 < p i then 1 else 0)) = T at ih ⊢
    generalize ∑ i ∈ s, p i = P at ih ⊢
    rcases Nat.eq_zero_or_pos (p j) with h0 | h0
    · rw [h0]; simp only [lt_irrefl, if_false, zero_add, add_zero] at *; nlinarith
    · rw [if_pos h0, if_neg (by omega)]
      rcases Nat.eq_zero_or_pos P with hP | hP
      · subst hP; simp only [if_true] at ih; nlinarith
      · rw [if_neg (by omega)] at ih; nlinarith

variable {V : Type u} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ}

open Classical in
lemma induce_degree_eq (S : Set V) (x : S) [Fintype ((H.induce S).neighborSet x)] :
    (H.induce S).degree x = ((H.neighborFinset x.1).filter (· ∈ S)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine card_bij (fun a _ => a.1) (fun a ha => ?_) (fun a _ b _ e => Subtype.ext e) (fun b hb => ?_)
  · have := (SimpleGraph.mem_neighborFinset _ _ _).mp ha
    exact mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr this, a.2⟩
  · obtain ⟨hb1, hb2⟩ := mem_filter.mp hb
    exact ⟨⟨b, hb2⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr
      ((H.mem_neighborFinset _ _).mp hb1), rfl⟩

/-- **Gallai's edge bound**, complement form: `2·m(Hᶜ) ≤ 2(n-k)² + 2`. -/
theorem compl_edges_le (h : IsCritical H k) :
    ∑ x, Hᶜ.degree x ≤ 2 * (Fintype.card V - k) ^ 2 + 2 := by
  classical
  let comp := Hᶜ.connectedComponentMk
  let nC : Hᶜ.ConnectedComponent → ℕ := fun i => Fintype.card (part H i)
  let Sd : Hᶜ.ConnectedComponent → ℕ := fun i =>
    ∑ x : part H i, (H.induce (part H i)).degree x
  have hT : ∀ i, (univ.filter (fun x => comp x = i)).card = nC i := fun i => card_filter_part i
  -- per-vertex identity inside a factor
  have hvert : ∀ i (x : part H i), Hᶜ.degree x.1 + (H.induce (part H i)).degree x = nC i - 1 := by
    intro i x
    rw [induce_degree_eq, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hx : comp x.1 = i := x.2
    have e1 : Hᶜ.neighborFinset x.1 =
        ((univ.filter (fun y => comp y = i)).erase x.1).filter (fun y => ¬ H.Adj x.1 y) := by
      ext y
      simp only [mem_filter, mem_erase, mem_univ, true_and, SimpleGraph.mem_neighborFinset,
        SimpleGraph.compl_adj]
      constructor
      · rintro ⟨hne, hna⟩
        refine ⟨⟨Ne.symm hne, ?_⟩, hna⟩
        rw [← hx]
        exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
          (by simp [SimpleGraph.compl_adj, hne, hna] : Hᶜ.Adj x.1 y)).symm
      · rintro ⟨⟨hne, -⟩, hna⟩; exact ⟨Ne.symm hne, hna⟩
    have e2 : (H.neighborFinset x.1).filter (· ∈ part H i) =
        ((univ.filter (fun y => comp y = i)).erase x.1).filter (fun y => H.Adj x.1 y) := by
      ext y
      simp only [mem_filter, mem_erase, mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨ha, hy⟩; exact ⟨⟨ha.ne.symm, hy⟩, ha⟩
      · rintro ⟨⟨-, hy⟩, ha⟩; exact ⟨ha, hy⟩
    rw [e1, e2, add_comm, card_filter_add_card_filter_not,
      card_erase_of_mem (s := univ.filter (fun y => comp y = i)) (by simp [hx]), hT]
  -- the factor sums
  have hD : ∀ i, ∑ x ∈ univ.filter (fun x => comp x = i), Hᶜ.degree x + Sd i = nC i * (nC i - 1) := by
    intro i
    rw [Finset.sum_subtype (univ.filter (fun x => comp x = i)) (p := (· ∈ part H i))
      (fun x => by simp [part, comp])]
    simp only [Sd, nC]
    rw [← sum_add_distrib, sum_congr rfl (fun x _ => hvert i x), sum_const, card_univ, smul_eq_mul]
  have hfac : ∀ i, ∑ x ∈ univ.filter (fun x => comp x = i), Hᶜ.degree x ≤
      2 * (nC i - kf H i) ^ 2 + (if kf H i < nC i then 2 else 0) := by
    intro i
    obtain ⟨hc, hk0, -⟩ := h.part_critical i
    have hg := gallai hc (induce_part_connected i)
    have hmin : (kf H i - 1) * nC i ≤ Sd i := by
      simp only [Sd, nC]
      rw [mul_comm, ← card_univ, ← smul_eq_mul]
      exact card_nsmul_le_sum _ _ _ (fun x _ => hc.le_degree x)
    have hdir : 4 ≤ kf H i → kf H i < nC i → (kf H i - 1) * nC i + (kf H i - 3) ≤ Sd i := by
      intro h4 hlt
      have := dirac_aux h4 (nC i) (part H i) (H.induce (part H i)) rfl hc hlt
      convert this using 1
    have hmax : Sd i ≤ nC i * (nC i - 1) := by have := hD i; omega
    have := e6_factor_arith (nC i) (kf H i) (Sd i) hk0 hg hmin hdir hmax
    have := hD i
    omega
  -- assemble
  have hn : Fintype.card V = ∑ i, nC i := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv comp).symm
  have hk := h.sum_kf
  have hpk : ∀ i, kf H i ≤ nC i := fun i => by
    have := gallai (h.part_critical i).1 (induce_part_connected i)
    have := (h.part_critical i).2.1
    simp only [nC]; omega
  have hsp : ∑ i, (nC i - kf H i) = Fintype.card V - k := by
    rw [hn, ← hk]
    have := sum_tsub_distrib (s := univ) (f := nC) (g := kf H) (fun i _ => hpk i)
    exact this
  have hfib : ∑ x, Hᶜ.degree x = ∑ i, ∑ x ∈ univ.filter (fun x => comp x = i), Hᶜ.degree x :=
    (sum_fiberwise univ comp _).symm
  have hA := e6_sum_arith univ (fun i => nC i - kf H i)
  rw [hfib]
  calc ∑ i, ∑ x ∈ univ.filter (fun x => comp x = i), Hᶜ.degree x
      ≤ ∑ i, 2 * ((nC i - kf H i) ^ 2 + (if 0 < nC i - kf H i then 1 else 0)) := by
        refine sum_le_sum (fun i _ => (hfac i).trans ?_)
        split_ifs with h1 h2 h2 <;> omega
    _ = 2 * ∑ i, ((nC i - kf H i) ^ 2 + (if 0 < nC i - kf H i then 1 else 0)) := by
        rw [mul_sum]
    _ ≤ 2 * (Fintype.card V - k) ^ 2 + 2 := by
        rw [← hsp]; omega

/-- **Gallai's edge bound** (Satz E 2.3; Sadhu eq. (Gallai-edge)): for a `k`-critical graph on
`n` vertices, `2m ≥ n(n-1) - 2(n-k)² - 2`. -/
theorem gallai_edge (h : IsCritical H k) :
    (Fintype.card V : ℤ) * (Fintype.card V - 1) - 2 * (Fintype.card V - k) ^ 2 - 2 ≤
      2 * #H.edgeFinset := by
  have hc := compl_edges_le h
  have hkn := h.card_ge
  have hsum : ∑ x, Hᶜ.degree x + ∑ x, H.degree x = Fintype.card V * (Fintype.card V - 1) := by
    rw [← sum_add_distrib, sum_congr rfl (fun x _ => show Hᶜ.degree x + H.degree x =
      Fintype.card V - 1 by rw [SimpleGraph.degree_compl]; have := H.degree_lt_card_verts x; omega)]
    simp
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges (G := H)] at hsum
  have h1 : 1 ≤ Fintype.card V := by have := h.1; omega
  have hz : ((Fintype.card V - k : ℕ) : ℤ) = (Fintype.card V : ℤ) - k := by push_cast [hkn]; ring
  have hz2 : ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℤ) =
      (Fintype.card V : ℤ) * (Fintype.card V - 1) := by push_cast [h1]; ring
  have hc' : ((∑ x, Hᶜ.degree x : ℕ) : ℤ) ≤ 2 * ((Fintype.card V - k : ℕ) : ℤ) ^ 2 + 2 := by
    exact_mod_cast hc
  have hs' : ((∑ x, Hᶜ.degree x : ℕ) : ℤ) + 2 * (#H.edgeFinset : ℤ) =
      ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℤ) := by exact_mod_cast hsum
  rw [hz] at hc'
  rw [hz2] at hs'
  linarith

/-- Sadhu's form of Gallai's bound: `2m ≥ (k-1)n + (n-k)(2k-n) - 2`. -/
theorem gallai_edge' (h : IsCritical H k) :
    ((k : ℤ) - 1) * Fintype.card V + ((Fintype.card V : ℤ) - k) * (2 * k - Fintype.card V) - 2 ≤
      2 * #H.edgeFinset := by
  have := gallai_edge h
  nlinarith

end AlbertsonComb

#print axioms AlbertsonComb.gallai_edge
#print axioms AlbertsonComb.gallai_edge'
