/-
# Loop removal: a chain of arcs contains a simple arc between its ends

`join_arcs`: arcs `A` (a→b) and `B` (b→c), `a ≠ c`, contain an arc a→c inside `A ∪ B` (cut `B` at
its last contact with `A`, via Begué's `exists_first_mem_Icc`). `Reach S a b` (an arc inside `S`, or
`a = b`) is then closed under appending arcs.
-/
import Schoenflies.Graph.VertexSquares
import Schoenflies.Concatenate

open Set Schoenflies

noncomputable section

namespace AlbertsonK

theorem join_arcs {A B : Set Plane} {a b c : Plane} (hA : IsArcBetween A a b)
    (hB : IsArcBetween B b c) (hac : a ≠ c) : ∃ C ⊆ A ∪ B, IsArcBetween C a c := by
  obtain ⟨g, hgc, hgi, hgim, hg0, hg1⟩ := hB.reverse
  have hAc : IsClosed A := hA.isArc.isClosed
  obtain ⟨s, hs, -, hsA, hfirst⟩ := exists_first_mem_Icc (α := 0) (β := 1) hgc hAc
    (t₀ := 1) ⟨zero_le_one, le_rfl⟩ (by rw [hg1]; exact hA.right_mem)
  by_cases hs0 : s = 0
  · have hcA : c ∈ A := by rw [← hg0, ← hs0]; exact hsA
    obtain ⟨C, hCA, hC⟩ := hA.isArc.exists_isArcBetween_subset hA.left_mem hcA hac
    exact ⟨C, hCA.trans subset_union_left, hC⟩
  · have hB' : IsArcBetween (g '' uIcc 0 s) c (g s) := by
      have := isArcBetween_subarc_of_injOn_I hgc hgi (a := 0) (b := s) zero_mem_I hs (Ne.symm hs0)
      rwa [hg0] at this
    have hB'sub : g '' uIcc 0 s ⊆ B := hgim ▸ image_mono (uIcc_subset_I zero_mem_I hs)
    by_cases hza : g s = a
    · exact ⟨g '' uIcc 0 s, hB'sub.trans subset_union_right, (hza ▸ hB').reverse⟩
    · obtain ⟨A', hA'A, hA'⟩ := hA.isArc.exists_isArcBetween_subset hA.left_mem hsA (Ne.symm hza)
      refine ⟨A' ∪ g '' uIcc 0 s, union_subset_union hA'A hB'sub, hA'.concatenate hB'.reverse ?_⟩
      intro w hwA' hwB
      obtain ⟨t, ht, rfl⟩ := hwB
      rw [uIcc_of_le hs.1] at ht
      rcases eq_or_lt_of_le ht.2 with h | h
      · rw [h]
      · exact absurd (hA'A hwA') (hfirst t ⟨ht.1, ht.2.trans hs.2⟩ h)

/-- `a = b`, or an arc from `a` to `b` inside `S`. -/
def Reach (S : Set Plane) (a b : Plane) : Prop := a = b ∨ ∃ C ⊆ S, IsArcBetween C a b

lemma Reach.refl (S : Set Plane) (a : Plane) : Reach S a a := Or.inl rfl

lemma Reach.mono {S T : Set Plane} {a b : Plane} (h : Reach S a b) (hST : S ⊆ T) : Reach T a b := by
  rcases h with h | ⟨C, hC, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨C, hC.trans hST, h⟩

lemma Reach.arc {S B : Set Plane} {a b c : Plane} (h : Reach S a b) (hB : IsArcBetween B b c) :
    Reach (S ∪ B) a c := by
  by_cases hac : a = c
  · exact Or.inl hac
  rcases h with rfl | ⟨C, hC, h⟩
  · exact Or.inr ⟨B, subset_union_right, hB⟩
  · obtain ⟨C', hC', h'⟩ := join_arcs h hB hac
    exact Or.inr ⟨C', hC'.trans (union_subset_union hC subset_rfl), h'⟩

lemma Reach.trans {S T : Set Plane} {a b c : Plane} (h : Reach S a b) (h' : Reach T b c) :
    Reach (S ∪ T) a c := by
  rcases h' with rfl | ⟨C, hC, h'⟩
  · exact h.mono subset_union_left
  · exact (h.arc h').mono (union_subset_union subset_rfl hC)

lemma Reach.isArc {S : Set Plane} {a b : Plane} (h : Reach S a b) (hab : a ≠ b) :
    ∃ C ⊆ S, IsArcBetween C a b := h.resolve_left hab

end AlbertsonK

#print axioms AlbertsonK.join_arcs
