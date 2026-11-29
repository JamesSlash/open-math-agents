import Tablet.PolygonalArcPointCutDataExists

/-!
# Cutting a polygonal arc at an interior point

This file collects facts about Pegden's `PolygonalArcPointCutData`: each segment of the
prefix or suffix lies in a segment of the original arc, and the relative interiors of both
pieces avoid the cut point.
-/

set_option linter.unusedSectionVars false

namespace OMA.AlbertsonFoundations.CutPiece

abbrev P2 := EuclideanSpace ℝ (Fin 2)

variable {Q : PolygonalArc} {c : P2} (K : PolygonalArcPointCutData Q c)

lemma seg_sub_carrier (R : PolygonalArc) (j : ℕ) (hj : j + 1 < R.vertices.length) :
    segment ℝ R.vertices[j] R.vertices[j + 1] ⊆ R.carrier := by
  intro z hz; rw [R.carrier_eq]; exact ⟨j, hj, hz⟩

lemma source_mem (R : PolygonalArc) : R.source ∈ R.carrier := by
  have h := R.source_eq_head
  have hl := R.length_ge_two
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
  rw [← Option.some.inj h]
  exact seg_sub_carrier R 0 (by omega) (left_mem_segment ℝ _ _)

lemma target_mem (R : PolygonalArc) : R.target ∈ R.carrier := by
  have h := R.target_eq_last
  have hl := R.length_ge_two
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
  rw [← Option.some.inj h]
  have := seg_sub_carrier R (R.vertices.length - 2) (by omega) (right_mem_segment ℝ _ _)
  simpa [show R.vertices.length - 2 + 1 = R.vertices.length - 1 by omega] using this

lemma c_mem_relint_of (hc : c ∈ Q.relativeInterior) : c ≠ Q.source ∧ c ≠ Q.target := by
  rw [Q.relativeInterior_eq] at hc
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
  exact hc.2

lemma prefix_relint_sub (hc : c ∈ Q.relativeInterior) :
    K.prefixArc.relativeInterior ⊆ Q.relativeInterior \ {c} := by
  intro z hz
  rw [K.prefixArc.relativeInterior_eq, K.prefix_source, K.prefix_target] at hz
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
  refine ⟨?_, hz.2.2⟩
  rw [Q.relativeInterior_eq]
  refine ⟨K.prefix_carrier_subset hz.1, ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  refine ⟨hz.2.1, fun h => ?_⟩
  have h1 : z ∈ K.prefixArc.carrier ∩ K.suffixArc.carrier :=
    ⟨hz.1, by rw [h, ← K.suffix_target]; exact target_mem _⟩
  rw [K.carrier_intersection] at h1
  exact hz.2.2 h1

lemma suffix_relint_sub (hc : c ∈ Q.relativeInterior) :
    K.suffixArc.relativeInterior ⊆ Q.relativeInterior \ {c} := by
  intro z hz
  rw [K.suffixArc.relativeInterior_eq, K.suffix_source, K.suffix_target] at hz
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
  refine ⟨?_, hz.2.1⟩
  rw [Q.relativeInterior_eq]
  refine ⟨K.suffix_carrier_subset hz.1, ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  refine ⟨fun h => ?_, hz.2.2⟩
  have h1 : z ∈ K.prefixArc.carrier ∩ K.suffixArc.carrier :=
    ⟨by rw [h, ← K.prefix_source]; exact source_mem _, hz.1⟩
  rw [K.carrier_intersection] at h1
  exact hz.2.1 h1

lemma prefix_suffix_relint_disjoint :
    Disjoint K.prefixArc.relativeInterior K.suffixArc.relativeInterior := by
  rw [Set.disjoint_left]
  intro z h1 h2
  rw [K.prefixArc.relativeInterior_eq, K.prefix_target] at h1
  rw [K.suffixArc.relativeInterior_eq] at h2
  have : z ∈ K.prefixArc.carrier ∩ K.suffixArc.carrier := ⟨h1.1, h2.1⟩
  rw [K.carrier_intersection] at this
  exact h1.2 (Or.inr this)

lemma seg_in_seg {a b x : P2} (hx : x ∈ segment ℝ a b) : segment ℝ a x ⊆ segment ℝ a b :=
  (convex_segment a b).segment_subset (left_mem_segment ℝ a b) hx

lemma seg_in_seg' {a b x : P2} (hx : x ∈ segment ℝ a b) : segment ℝ x b ⊆ segment ℝ a b :=
  (convex_segment a b).segment_subset hx (right_mem_segment ℝ a b)

lemma prefix_seg_sub (j : ℕ) (hj : j + 1 < K.prefixArc.vertices.length) :
    ∃ i, ∃ hi : i + 1 < Q.vertices.length,
      segment ℝ K.prefixArc.vertices[j] K.prefixArc.vertices[j + 1] ⊆
        segment ℝ Q.vertices[i] Q.vertices[i + 1] := by
  have hci := K.cutIndex_valid
  have hv := K.prefix_vertices_exact
  have hlen : K.prefixArc.vertices.length = K.cutIndex + 2 := by
    rw [hv]; simp; omega
  have g1 : ∀ k (hk : k < K.cutIndex + 1), K.prefixArc.vertices[k]'(by omega) =
      Q.vertices[k]'(by omega) := by
    intro k hk
    simp only [hv]
    rw [List.getElem_append_left (by simp; omega), List.getElem_take]
  by_cases hjc : j < K.cutIndex
  · refine ⟨j, by omega, ?_⟩
    rw [g1 j (by omega), g1 (j + 1) (by omega)]
  · have hj' : j = K.cutIndex := by omega
    subst hj'
    refine ⟨K.cutIndex, hci, ?_⟩
    have hlast : K.prefixArc.vertices[K.cutIndex + 1]'(by omega) = c := by
      simp only [hv]
      rw [List.getElem_append_right (by simp <;> omega)]
      simp
    rw [g1 K.cutIndex (by omega), hlast]
    exact seg_in_seg K.cut_mem_segment

lemma suffix_seg_sub (j : ℕ) (hj : j + 1 < K.suffixArc.vertices.length) :
    ∃ i, ∃ hi : i + 1 < Q.vertices.length,
      segment ℝ K.suffixArc.vertices[j] K.suffixArc.vertices[j + 1] ⊆
        segment ℝ Q.vertices[i] Q.vertices[i + 1] := by
  have hci := K.cutIndex_valid
  have hv := K.suffix_vertices_exact
  have hlen : K.suffixArc.vertices.length = Q.vertices.length - K.suffixDropIndex + 1 := by
    rw [hv]; simp
  have hd := K.suffix_drop_index_spec
  have g1 : ∀ k (hk : k + 1 < K.suffixArc.vertices.length),
      K.suffixArc.vertices[k + 1] = Q.vertices[K.suffixDropIndex + k]'(by omega) := by
    intro k hk
    simp only [hv, List.getElem_cons_succ, List.getElem_drop]
  rcases j with _ | j
  · rcases hd with ⟨hd1, -⟩ | ⟨hd1, hd2⟩
    · refine ⟨K.cutIndex, hci, ?_⟩
      simp only [hv, List.getElem_cons_zero, Nat.zero_add, List.getElem_cons_succ,
        List.getElem_drop, hd1, Nat.add_zero]
      exact seg_in_seg' K.cut_mem_segment
    · refine ⟨K.cutIndex + 1, by omega, ?_⟩
      simp only [hv, List.getElem_cons_zero, Nat.zero_add, List.getElem_cons_succ,
        List.getElem_drop, hd1, Nat.add_zero]
      have e : K.cutIndex + 1 + 1 = K.cutIndex + 2 := rfl
      simp only [e]
      exact subset_of_eq (congrArg (fun t => segment ℝ t (Q.vertices[K.cutIndex + 2]'(by omega))) hd2)
  · refine ⟨K.suffixDropIndex + j, by omega, ?_⟩
    simp only [hv, List.getElem_cons_succ, List.getElem_drop]
    rfl

end OMA.AlbertsonFoundations.CutPiece
