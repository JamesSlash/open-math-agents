/-
# Dirac's excess theorem, part 1: basic facts on critical graphs

* induced subgraphs on proper vertex sets are `(k-1)`-colourable;
* **Dirac's edge-connectivity lemma**: a `k`-critical graph is `(k-1)`-edge-connected
  (proof: recolour one side by a cyclic shift of the colours, which avoids `≤ k-2` cut edges);
* a clique of size `≥ k` in a `k`-critical graph is the whole vertex set;
* a `k`-critical graph on `k` vertices is complete.
-/
import AlbertsonComb.Terminal2

open Finset

set_option linter.unusedSectionVars false

namespace AlbertsonComb

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

theorem IsCritical.induce_colorable (h : IsCritical G k) {S : Set V} (hS : ∃ v, v ∉ S) :
    (G.induce S).Colorable (k - 1) := by
  rw [SimpleGraph.induce_eq_coe_induce_top]
  apply h.2.2
  intro heq
  obtain ⟨v, hv⟩ := hS
  have : v ∈ ((⊤ : G.Subgraph).induce S).verts := by rw [heq]; trivial
  exact hv this

/-- **Dirac's edge-connectivity lemma.** For a nonempty proper vertex set `U` of a `k`-critical
graph, at least `k - 1` edges leave `U` (counted from the outside). -/
theorem IsCritical.cut_ge [DecidableRel G.Adj] (h : IsCritical G k) (U : Finset V)
    (hU : U.Nonempty) (hU' : ∃ v, v ∉ U) :
    k - 1 ≤ ∑ v ∈ univ.filter (· ∉ U), (G.neighborFinset v ∩ U).card := by
  by_contra hlt
  push Not at hlt
  have hk0 : 0 < k - 1 := lt_of_le_of_lt (Nat.zero_le _) hlt
  have : NeZero (k - 1) := ⟨by omega⟩
  obtain ⟨c1⟩ := h.induce_colorable (S := (U : Set V))
    (by obtain ⟨v, hv⟩ := hU'; exact ⟨v, by simpa using hv⟩)
  obtain ⟨c2⟩ := h.induce_colorable (S := ((U : Set V)ᶜ))
    (by obtain ⟨u, hu⟩ := hU; exact ⟨u, by simpa using hu⟩)
  let g1 : V → Fin (k - 1) := fun v => if hv : v ∈ U then c1 ⟨v, by simpa using hv⟩ else 0
  let g2 : V → Fin (k - 1) := fun v => if hv : v ∈ U then 0 else c2 ⟨v, by simpa using hv⟩
  let bad : Finset (Fin (k - 1)) := (univ.filter (· ∉ U)).biUnion
    (fun v => (G.neighborFinset v ∩ U).image (fun u => g1 u - g2 v))
  have hbad : bad.card < (univ : Finset (Fin (k - 1))).card := by
    calc bad.card ≤ ∑ v ∈ univ.filter (· ∉ U), ((G.neighborFinset v ∩ U).image
          (fun u => g1 u - g2 v)).card := card_biUnion_le
      _ ≤ ∑ v ∈ univ.filter (· ∉ U), (G.neighborFinset v ∩ U).card :=
          sum_le_sum (fun _ _ => card_image_le)
      _ < k - 1 := hlt
      _ = _ := by simp
  obtain ⟨r, -, hr⟩ := exists_mem_notMem_of_card_lt_card hbad
  have key : ∀ u v, u ∈ U → v ∉ U → G.Adj u v → g1 u ≠ g2 v + r := by
    intro u v hu hv huv heq
    apply hr
    refine mem_biUnion.mpr ⟨v, by simpa using hv, mem_image.mpr ⟨u, ?_, ?_⟩⟩
    · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr huv.symm, hu⟩
    · rw [heq]; abel
  let f : V → Fin (k - 1) := fun v => if v ∈ U then g1 v else g2 v + r
  refine h.2.1 ⟨SimpleGraph.Coloring.mk f (fun {a b} hab => ?_)⟩
  by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
  · simp only [f, g1, ha, hb, if_true, dif_pos]
    exact c1.valid (show (G.induce (U : Set V)).Adj ⟨a, _⟩ ⟨b, _⟩ from hab)
  · simp only [f, ha, hb, if_true, if_false]
    exact key a b ha hb hab
  · simp only [f, ha, hb, if_true, if_false]
    exact fun e => key b a hb ha hab.symm e.symm
  · simp only [f, g2, ha, hb, if_false, dif_neg, not_false_eq_true]
    intro e
    exact c2.valid (show (G.induce ((U : Set V)ᶜ)).Adj ⟨a, by simpa using ha⟩ ⟨b, by simpa using hb⟩
      from hab) (add_right_cancel e)

/-- A clique with at least `k` vertices in a `k`-critical graph is everything. -/
theorem IsCritical.clique_eq_univ (h : IsCritical G k) (Q : Finset V)
    (hQ : G.IsClique (Q : Set V)) (hQk : k ≤ Q.card) : Q = univ := by
  by_contra hne
  obtain ⟨v, hv⟩ : ∃ v, v ∉ Q := by
    by_contra hall; push Not at hall; exact hne (eq_univ_iff_forall.mpr hall)
  obtain ⟨c⟩ := h.induce_colorable (S := (Q : Set V)) ⟨v, by simpa using hv⟩
  have hinj : Function.Injective c := by
    intro a b hab
    by_contra hne'
    exact c.valid (show (G.induce (Q : Set V)).Adj a b from
      hQ a.2 b.2 (fun e => hne' (Subtype.ext e))) hab
  have h1 := Fintype.card_le_of_injective c hinj
  simp only [Finset.coe_sort_coe, Fintype.card_coe, Fintype.card_fin] at h1
  have := h.1
  omega

/-- A `k`-critical graph on exactly `k` vertices is complete. -/
theorem IsCritical.adj_of_card_eq [DecidableRel G.Adj] (h : IsCritical G k)
    (hn : Fintype.card V = k) {v w : V} (hvw : v ≠ w) : G.Adj v w := by
  by_contra hna
  have hd := h.le_degree v
  have hsub : G.neighborFinset v ⊆ (univ.erase v).erase w := by
    intro u hu
    have hu' := (G.mem_neighborFinset _ _).mp hu
    refine mem_erase.mpr ⟨fun e => hna (e ▸ hu'), mem_erase.mpr ⟨hu'.ne.symm, mem_univ _⟩⟩
  have h1 := card_le_card hsub
  rw [card_erase_of_mem (mem_erase.mpr ⟨hvw.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _),
    card_univ, G.card_neighborFinset_eq_degree] at h1
  have := h.1
  have h2 : k - 1 ≤ Fintype.card V - 1 - 1 := hd.trans h1
  have h3 := card_le_univ ({v, w} : Finset V)
  rw [card_pair hvw] at h3
  omega

end AlbertsonComb

#print axioms AlbertsonComb.IsCritical.cut_ge
#print axioms AlbertsonComb.IsCritical.clique_eq_univ
#print axioms AlbertsonComb.IsCritical.adj_of_card_eq
