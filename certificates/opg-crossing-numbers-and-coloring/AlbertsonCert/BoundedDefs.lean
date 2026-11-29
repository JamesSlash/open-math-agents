/-
The bounded range of Sadhu (arXiv:2609.01682v3, Section 5.2): root box and list helpers.
-/
import AlbertsonCert.Boxes

namespace AlbertsonCert

/-- The root box `[5/4, 3] × [0, 1] × [0, 1/19]` in `(ρ, β, x)`. -/
def rootBox : Box := ⟨⟨5, 7, 4⟩, ⟨0, 1, 1⟩, ⟨0, 1, 19⟩⟩

lemma rootBox_mem (ρ β x : ℝ) :
    rootBox.Mem ρ β x ↔ 5 / 4 ≤ ρ ∧ ρ ≤ 3 ∧ 0 ≤ β ∧ β ≤ 1 ∧ 0 ≤ x ∧ x ≤ 1 / 19 := by
  simp only [rootBox, Box.Mem, Ival.Mem, Ival.lo, Ival.hi]
  norm_num
  tauto

/-- A default leaf (only used for out-of-range indices). -/
def dfltLeaf : Box × Witness := (rootBox, ⟨.F, 0, 0, .D⟩)

lemma all_of_index (f : Box × Witness → Bool) (L : List (Box × Witness)) (n : ℕ)
    (hlen : L.length ≤ n) (h : ∀ i < n, f (L.getD i dfltLeaf) = true) : L.all f = true := by
  rw [List.all_eq_true]
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have := h i (by omega)
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using this

end AlbertsonCert
