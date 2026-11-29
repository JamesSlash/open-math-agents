/-
# Superadditivity over edge-disjoint subgraphs

`cr(G) ≥ cr(G') + cr(R)` for edge-disjoint `G', R ≤ G` (Pegden's `CrossingNumber`), from
`crossing_profile` (Sampling.lean): the crossings of an optimal drawing of `G` kept by `G'` and by `R`
are disjoint sets.
-/
import Albertson.Sampling

open Finset Classical OMA.AlbertsonFoundations.Sampling

set_option linter.unusedSectionVars false

noncomputable section

namespace AlbertsonK

theorem cr_superadd {V : Type*} [Fintype V] (G G' R : SimpleGraph V) (h1 : G' ≤ G) (h2 : R ≤ G)
    (hd : Disjoint G'.edgeSet R.edgeSet) :
    CrossingNumber G' + CrossingNumber R ≤ CrossingNumber G := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have h0 : ∀ H : SimpleGraph V, CrossingNumber H = 0 := by
      intro H
      obtain ⟨D, hD, -⟩ := NoAdjacentMinimalDrawing H
      rw [← hD, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨e, -⟩ := (D.crossingSet_spec p).mp hp
      obtain ⟨u, -, -, he, -⟩ := D.edgeArc_endpoints e
      exact hV.false u
    rw [h0, h0, h0]
  obtain ⟨C, e, f, hC, -, hsp, -⟩ := crossing_profile G
  have a := hsp G' h1
  have b := hsp R h2
  have hdisj : Disjoint (C.filter fun p => e p ∈ G'.edgeSet ∧ f p ∈ G'.edgeSet)
      (C.filter fun p => e p ∈ R.edgeSet ∧ f p ∈ R.edgeSet) := by
    rw [disjoint_filter]; intro p _ hp hq
    exact Set.disjoint_left.mp hd hp.1 hq.1
  have := card_union_of_disjoint hdisj
  have := card_le_card (union_subset (filter_subset (fun p => e p ∈ G'.edgeSet ∧ f p ∈ G'.edgeSet) C)
    (filter_subset (fun p => e p ∈ R.edgeSet ∧ f p ∈ R.edgeSet) C))
  omega

end AlbertsonK

#print axioms AlbertsonK.cr_superadd
