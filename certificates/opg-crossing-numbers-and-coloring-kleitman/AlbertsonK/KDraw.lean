/-
# Drawing layer: edge vertex lists of an ordinary polygonal drawing without adjacent crossings
-/
import AlbertsonK.KK23G
import AlbertsonK.Local

open Set Filter Topology Schoenflies OMA.S_opg_crossing_numbers_and_coloring

set_option linter.unusedSectionVars false

noncomputable section

namespace AlbertsonK

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [Fintype H.edgeSet]
  (D : OrdinaryPolygonalDrawing H)

/-- Vertex list of `g`, read from its end `w`. -/
def vl (g : H.edgeFinset) (w : V) : List Plane := (ori D g w).vertices

lemma poly_vl (g : H.edgeFinset) (w : V) : poly (vl D g w) = (D.edgeArc g).carrier := by
  rw [vl, ← carrier_poly, ori_carrier]

lemma arc_vl (g : H.edgeFinset) (w : V) : IsArcList (vl D g w) := arcList _

lemma vl_shape (g : H.edgeFinset) {w : V} (hw : w ∈ (g : Sym2 V)) :
    ∃ rest, vl D g w = D.vertexPlacement w :: sec D g w :: rest := shape' g hw

lemma vl_rev (g : H.edgeFinset) {w w' : V} (hw : w ∈ (g : Sym2 V)) (hw' : w' ∈ (g : Sym2 V))
    (hne : w ≠ w') : (vl D g w).reverse = vl D g w' := (ori_rev D g hw hw' hne).symm

lemma vl_last (g : H.edgeFinset) {w w' : V} (hw : w ∈ (g : Sym2 V)) (hw' : w' ∈ (g : Sym2 V))
    (hne : w ≠ w') : (vl D g w).getLast? = some (D.vertexPlacement w') := by
  rw [← List.head?_reverse, vl_rev D g hw hw' hne]
  obtain ⟨rest, h⟩ := vl_shape D g hw'
  rw [h]; rfl

lemma vplace_mem (g : H.edgeFinset) {w : V} (hw : w ∈ (g : Sym2 V)) :
    D.vertexPlacement w ∈ (D.edgeArc g).carrier := by
  rw [← poly_vl D g w]
  obtain ⟨rest, h⟩ := vl_shape D g hw
  rw [h]; exact mem_poly_of_mem (by simp)

lemma far_end {g : H.edgeFinset} {v : V} (hv : v ∉ (g : Sym2 V)) :
    D.vertexPlacement v ∉ (D.edgeArc g).carrier := fun h => hv (mem_carrier_vertex D h)

open Classical in
/-- Without adjacent crossings, adjacent edges meet only at their common vertex. -/
theorem adj_meet (hadj : D.adjacentEdgeCrossingCount = 0) {g g' : H.edgeFinset} (hne : g ≠ g')
    {w : V} (hw : w ∈ (g : Sym2 V)) (hw' : w ∈ (g' : Sym2 V)) :
    (D.edgeArc g).carrier ∩ (D.edgeArc g').carrier = {D.vertexPlacement w} := by
  have hinj := D.vertexPlacement_injective
  ext z
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hv : ∃ v ∈ (g : Sym2 V), z = D.vertexPlacement v
    · obtain ⟨v, hv, rfl⟩ := hv
      have hv' := mem_carrier_vertex D h2
      by_contra hvw
      have hvw : v ≠ w := fun h => hvw (by rw [h])
      apply hne
      apply Subtype.ext
      rw [(Sym2.mem_and_mem_iff hvw).1 ⟨hv, hw⟩, (Sym2.mem_and_mem_iff hvw).1 ⟨hv', hw'⟩]
    · push_neg at hv
      exfalso
      have r1 := mem_relint D h1 hv
      have r2 := mem_relint D h2 (fun v hv' e => by
        rw [e] at h1; exact hv v (mem_carrier_vertex D h1) e)
      have hc : z ∈ D.crossingSet := (D.crossingSet_spec z).2 ⟨g, g', hne, r1, r2⟩
      have h0 := D.adjacentEdgeCrossingCount_eq
      rw [hadj, eq_comm, Finset.card_eq_zero] at h0
      have h3 : ∀ x, x ∉ D.crossingSet.filter (fun p => ∃ e₁ e₂ : H.edgeFinset, e₁ ≠ e₂ ∧
          (∃ v : V, v ∈ e₁.1 ∧ v ∈ e₂.1) ∧ p ∈ (D.edgeArc e₁).relativeInterior ∧
            p ∈ (D.edgeArc e₂).relativeInterior) := by
        intro x; convert Finset.notMem_empty x; convert h0
      apply h3 z
      simp only [Finset.mem_filter]
      exact ⟨hc, g, g', hne, ⟨w, hw, hw'⟩, r1, r2⟩
  · rintro rfl; exact ⟨vplace_mem D g hw, vplace_mem D g' hw'⟩

end AlbertsonK

#print axioms AlbertsonK.adj_meet
