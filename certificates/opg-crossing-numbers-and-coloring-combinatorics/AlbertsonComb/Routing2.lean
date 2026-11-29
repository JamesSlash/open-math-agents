/-
# Near range II: factors, branch sets, private entrance maps (Sadhu §4.1–4.2)

Factors of the Gallai decomposition are the components `i` of `Gᶜ` (`part G i`), each
`k_i`-critical (`kf G i`); `c_i = |part i| - k_i`. In each factor we choose a branch set `U i`
by `avg_branch`. Branch vertices `br`, non-branch vertices `W = brᶜ`. For a branch vertex `u`
we choose an injective entrance map `F u` from its non-neighbours in its branch set into its
neighbours in `W` (Sadhu, "private entrance edges").
-/
import AlbertsonComb.Routing1

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace AlbertsonComb

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : ℕ}

abbrev cmp (G : SimpleGraph V) (v : V) : Gᶜ.ConnectedComponent := Gᶜ.connectedComponentMk v

def partF (G : SimpleGraph V) (i : Gᶜ.ConnectedComponent) : Finset V :=
  univ.filter (fun v => cmp G v = i)

lemma mem_partF {i : Gᶜ.ConnectedComponent} {v : V} : v ∈ partF G i ↔ cmp G v = i := by
  simp [partF]

lemma card_partF (i : Gᶜ.ConnectedComponent) : #(partF G i) = Fintype.card (part G i) := by
  rw [← card_filter_part (H := G) i]; rfl

/-- `c_i`, the excess of factor `i`. -/
def cs (G : SimpleGraph V) (i : Gᶜ.ConnectedComponent) : ℕ := #(partF G i) - kf G i

theorem factor_facts (h : IsCritical G r) (i : Gᶜ.ConnectedComponent) :
    1 ≤ kf G i ∧ 2 * kf G i - 1 ≤ #(partF G i) ∧ (2 ≤ #(partF G i) → 3 ≤ kf G i) := by
  obtain ⟨hc, hk0, -⟩ := h.part_critical i
  have hg := gallai hc (induce_part_connected i)
  rw [← card_partF] at hg
  refine ⟨hk0, hg, fun h2 => ?_⟩
  by_contra hlt
  rw [card_partF] at h2
  obtain ⟨a⟩ := hc.nonempty
  interval_cases hk : kf G i
  · -- `k = 1`: a single vertex is a clique of size `k`
    have := hc.clique_eq_univ {a} (by simp) (by simp)
    have h1 := congrArg Finset.card this
    rw [card_singleton, card_univ] at h1; omega
  · -- `k = 2`: an edge is a clique of size `k`
    have hedge : ∃ x y, (G.induce (part G i)).Adj x y := by
      by_contra hno
      push Not at hno
      exact hc.2.1 ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 1)) (fun hxy => absurd hxy (hno _ _))⟩
    obtain ⟨x, y, hxy⟩ := hedge
    have := hc.clique_eq_univ {x, y} (by
      rw [coe_pair]; exact SimpleGraph.isClique_pair.mpr fun _ => hxy) (by
      rw [card_pair (SimpleGraph.Adj.ne hxy)])
    have h1 := congrArg Finset.card this
    rw [card_pair (SimpleGraph.Adj.ne hxy), card_univ] at h1
    rw [← card_partF] at h1; omega

lemma om_map (i : Gᶜ.ConnectedComponent) (U' : Finset (part G i)) :
    om (G.induce (part G i)) U' = om G (U'.map (Function.Embedding.subtype _)) := by
  unfold om
  refine card_bij (fun p _ => (p.1.1, p.2.1)) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product] at hp ⊢
    refine ⟨⟨mem_map_of_mem _ hp.1.1, mem_map_of_mem _ hp.1.2⟩,
      fun e => hp.2.1 (Subtype.ext e), hp.2.2⟩
  · intro p _ q _ e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (Subtype.ext e.1) (Subtype.ext e.2)
  · rintro ⟨q1, q2⟩ hq
    simp only [mem_filter, mem_product, mem_map, Function.Embedding.coe_subtype] at hq
    obtain ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, hne, hadj⟩ := hq
    exact ⟨(a, b), by
      simp only [mem_filter, mem_product]
      exact ⟨⟨ha, hb⟩, fun e => hne (congrArg Subtype.val e), hadj⟩, rfl⟩

/-- Branch set in factor `i` (Sadhu, Lemma 4.1 for one factor). -/
theorem exists_U (h : IsCritical G r) (i : Gᶜ.ConnectedComponent) :
    ∃ U : Finset V, U ⊆ partF G i ∧ #U = kf G i ∧ 2 * om G U ≤ cs G i * (cs G i + 1) := by
  obtain ⟨hc, -, -⟩ := h.part_critical i
  obtain ⟨hk1, hg, -⟩ := factor_facts h i
  rw [card_partF] at hg
  obtain ⟨U', hU'k, hU'om⟩ := avg_branch (G.induce (part G i)) hk1 hg (fun a => by
    have := hc.le_degree a; convert this)
  refine ⟨U'.map (Function.Embedding.subtype _), ?_, by rw [card_map, hU'k], ?_⟩
  · intro v hv
    obtain ⟨a, -, rfl⟩ := mem_map.mp hv
    exact mem_partF.mpr a.2
  · rw [← om_map, cs, card_partF]; exact hU'om

section branch
variable (h : IsCritical G r)

/-- The chosen branch set of factor `i`. -/
def Ub (i : Gᶜ.ConnectedComponent) : Finset V := (exists_U h i).choose

lemma Ub_sub (i) : Ub h i ⊆ partF G i := (exists_U h i).choose_spec.1
lemma card_Ub (i) : #(Ub h i) = kf G i := (exists_U h i).choose_spec.2.1
lemma om_Ub (i) : 2 * om G (Ub h i) ≤ cs G i * (cs G i + 1) := (exists_U h i).choose_spec.2.2

/-- Branch vertices. -/
def br : Finset V := univ.filter (fun v => v ∈ Ub h (cmp G v))

lemma mem_br {v : V} : v ∈ br h ↔ v ∈ Ub h (cmp G v) := by simp [br]

lemma cmp_of_mem_Ub {i} {v : V} (hv : v ∈ Ub h i) : cmp G v = i := mem_partF.mp (Ub_sub h i hv)

lemma br_fiber (i : Gᶜ.ConnectedComponent) : (br h).filter (fun v => cmp G v = i) = Ub h i := by
  ext v; simp only [mem_filter, mem_br]
  constructor
  · rintro ⟨hv, rfl⟩; exact hv
  · intro hv; have := cmp_of_mem_Ub h hv; subst this; exact ⟨hv, rfl⟩

lemma card_br : #(br h) = r := by
  rw [card_eq_sum_card_fiberwise (f := cmp G) (t := univ) (fun _ _ => mem_univ _)]
  simp_rw [br_fiber h, card_Ub]
  exact h.sum_kf

include h in
lemma kf_le_part (i) : kf G i ≤ #(partF G i) := by
  rw [← card_Ub h i]; exact card_le_card (Ub_sub h i)

lemma sum_part : ∑ i, #(partF G i) = Fintype.card V := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := cmp G) (t := univ) (fun _ _ => mem_univ _)]
  rfl

include h in
lemma sum_cs : ∑ i, cs G i = Fintype.card V - r := by
  unfold cs
  rw [sum_tsub_distrib _ (fun i _ => kf_le_part h i), sum_part, h.sum_kf]

lemma card_W : #(br h)ᶜ = Fintype.card V - r := by rw [card_compl, card_br]

/-- A vertex of a singleton factor is a branch vertex. -/
lemma mem_br_of_single {v : V} (hv : #(partF G (cmp G v)) = 1) : v ∈ br h := by
  rw [mem_br]
  have h1 : #(Ub h (cmp G v)) = 1 := by
    have := (factor_facts h (cmp G v)).1
    have := kf_le_part h (cmp G v); rw [card_Ub]; omega
  have := eq_of_subset_of_card_le (Ub_sub h (cmp G v)) (by omega)
  rw [this]; exact mem_partF.mpr rfl

lemma part_ge_two_of_W {v : V} (hv : v ∉ br h) : 2 ≤ #(partF G (cmp G v)) := by
  have : 0 < #(partF G (cmp G v)) := card_pos.mpr ⟨v, mem_partF.mpr rfl⟩
  by_contra hlt
  exact hv (mem_br_of_single h (by omega))

lemma cmp_eq_of_not_adj {u v : V} (_hne : u ≠ v) (hn : ¬ G.Adj u v) : cmp G u = cmp G v := by
  by_contra hc; exact hn (cross hc)

/-- Non-neighbours of `u` in its branch set. -/
def A (u : V) : Finset V := (Ub h (cmp G u)).filter (fun a => a ≠ u ∧ ¬ G.Adj u a)
/-- Neighbours of `u` among the non-branch vertices of its factor. -/
def N (u : V) : Finset V := (partF G (cmp G u) \ Ub h (cmp G u)).filter (G.Adj u)

lemma card_A_le_N {u : V} (hu : u ∈ br h) : #(A h u) ≤ #(N h u) := by
  rw [mem_br] at hu
  set i := cmp G u
  obtain ⟨hc, -, -⟩ := h.part_critical i
  have hdeg := hc.le_degree ⟨u, (mem_partF.mp (Ub_sub h i hu) : _)⟩
  rw [induce_degree_eq] at hdeg
  -- neighbours inside the factor
  have hsplit : ((G.neighborFinset u).filter (· ∈ part G i)) =
      (Ub h i).filter (G.Adj u) ∪ N h u := by
    ext a
    simp only [mem_filter, SimpleGraph.mem_neighborFinset, mem_union, N, mem_sdiff]
    constructor
    · rintro ⟨hadj, ha⟩
      by_cases haU : a ∈ Ub h i
      · exact Or.inl ⟨haU, hadj⟩
      · exact Or.inr ⟨⟨mem_partF.mpr ha, haU⟩, hadj⟩
    · rintro (⟨haU, hadj⟩ | ⟨⟨ha, -⟩, hadj⟩)
      · exact ⟨hadj, (mem_partF.mp (Ub_sub h i haU) : _)⟩
      · exact ⟨hadj, (mem_partF.mp ha : _)⟩
  have hdisj : Disjoint ((Ub h i).filter (G.Adj u)) (N h u) :=
    disjoint_left.mpr fun a ha hb => (mem_sdiff.mp (mem_filter.mp hb).1).2 (mem_filter.mp ha).1
  rw [hsplit, card_union_of_disjoint hdisj] at hdeg
  have hU := card_filter_add_card_filter_not (s := Ub h i) (G.Adj u)
  have hA : (Ub h i).filter (fun a => ¬ G.Adj u a) = insert u (A h u) := by
    ext a; simp only [mem_filter, mem_insert, A]
    constructor
    · rintro ⟨ha, hn⟩
      by_cases hau : a = u
      · exact Or.inl hau
      · exact Or.inr ⟨ha, hau, hn⟩
    · rintro (rfl | ⟨ha, -, hn⟩)
      · exact ⟨hu, G.irrefl⟩
      · exact ⟨ha, hn⟩
  rw [hA, card_insert_of_notMem (by simp [A]), card_Ub] at hU
  omega

end branch

lemma exists_inj (s t : Finset V) (hst : #s ≤ #t) :
    ∃ f : V → V, (∀ a ∈ s, f a ∈ t) ∧ Set.InjOn f s := by
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le (α := s) (β := t) (by simpa using hst)
  refine ⟨fun a => if ha : a ∈ s then (emb ⟨a, ha⟩).1 else a, fun a ha => ?_, fun a ha b hb e => ?_⟩
  · simp only [ha, dif_pos]; exact (emb ⟨a, ha⟩).2
  · simp only [mem_coe] at ha hb
    simp only [ha, hb, dif_pos] at e
    exact congrArg Subtype.val (emb.injective (Subtype.ext e))

end AlbertsonComb
