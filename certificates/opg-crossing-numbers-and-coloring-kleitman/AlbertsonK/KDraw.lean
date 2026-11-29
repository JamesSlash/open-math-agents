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

/-! ### Symmetry and reversal of translated counts -/

lemma R_R (S : List (Plane × Plane)) : R (R S) = S := by
  unfold R; simp [List.map_reverse, List.map_map]

lemma PX_symm {e f : List Plane} {e0 el f0 fl : Plane} (he : ∀ s ∈ sl e, s.1 ≠ s.2)
    (hf : ∀ t ∈ sl f, t.1 ≠ t.2) (he0 : e.head? = some e0) (hel : e.getLast? = some el)
    (hf0 : f.head? = some f0) (hfl : f.getLast? = some fl)
    (h1 : e0 ∉ poly f) (h2 : el ∉ poly f) (h3 : f0 ∉ poly e) (h4 : fl ∉ poly e) :
    Gev (fun δ => ((PX δ f e : ℕ) : ZMod 2) = PX δ e f) :=
  (inv he hf he0 hel hf0 hfl h1 h2 h3 h4).mono fun δ h => by
    rw [h]; unfold PX; rw [IX_sh_comm]

lemma PX_rev {e f : List Plane} (he : ∀ s ∈ sl e, s.1 ≠ s.2) (hf : ∀ t ∈ sl f, t.1 ≠ t.2) :
    Gev (fun δ => PX δ e.reverse f.reverse = PX δ e f) :=
  (Gev.genL (ndL_nd he hf)).mono fun δ g => by
    have h := ND_of_GenL g
    unfold PX
    rw [sl_rev, sl_rev, R_map_sh, IX_RR (ND_RL (by rw [R_R]; exact h)), IX_RL h]

/-! ### The K_{2,3} identity in a drawing -/

theorem k23D (hadj : D.adjacentEdgeCrossingCount = 0) {p q x y z : V}
    (hpq : p ≠ q) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hpx : p ≠ x) (hpy : p ≠ y) (hpz : p ≠ z) (hqx : q ≠ x) (hqy : q ≠ y) (hqz : q ≠ z)
    (gpx gpy gpz gqx gqy gqz : H.edgeFinset)
    (epx : gpx.1 = s(p, x)) (epy : gpy.1 = s(p, y)) (epz : gpz.1 = s(p, z))
    (eqx : gqx.1 = s(q, x)) (eqy : gqy.1 = s(q, y)) (eqz : gqz.1 = s(q, z)) :
    Gev fun δ =>
      ((PX δ (vl D gpy p) (vl D gqz q) + PX δ (vl D gqy q) (vl D gpz p) +
        PX δ (vl D gqx q) (vl D gpy p) + PX δ (vl D gqx q) (vl D gpz p) +
        PX δ (vl D gpx p) (vl D gqy q) + PX δ (vl D gpx p) (vl D gqz q) : ℕ) : ZMod 2) =
        1 + bit (cyc3 (D.vertexPlacement p) (sec D gpx p) (sec D gpy p) (sec D gpz p)) +
          bit (cyc3 (D.vertexPlacement q) (sec D gqx q) (sec D gqy q) (sec D gqz q)) := by
  have m : ∀ {g : H.edgeFinset} {a b : V}, g.1 = s(a, b) → a ∈ (g : Sym2 V) ∧ b ∈ (g : Sym2 V) :=
    fun h => by rw [h]; exact ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
  have ne : ∀ {g g' : H.edgeFinset} {a b c : V}, g.1 = s(a, b) → g'.1 = s(a, c) → b ≠ c → a ≠ b →
      a ≠ c → g ≠ g' := by
    intro g g' a b c h h' hbc hab hac e
    rw [e, h'] at h
    rcases Sym2.eq_iff.1 h with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact hbc h2.symm
    · exact hab h1
  have ne' : ∀ {g g' : H.edgeFinset} {a b c : V}, g.1 = s(b, a) → g'.1 = s(c, a) → b ≠ c → a ≠ b →
      a ≠ c → g ≠ g' := by
    intro g g' a b c h h' hbc hab hac e
    rw [e, h'] at h
    rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact hbc h1.symm
    · exact hab h2
  have meet : ∀ {g g' : H.edgeFinset} {w : V}, g ≠ g' → w ∈ (g : Sym2 V) → w ∈ (g' : Sym2 V) →
      ∀ a b, poly (vl D g a) ∩ poly (vl D g' b) = {D.vertexPlacement w} := by
    intro g g' w hne hw hw' a b
    rw [poly_vl, poly_vl]; exact adj_meet D hadj hne hw hw'
  obtain ⟨rx, hrx⟩ := vl_shape D gpx (m epx).1
  obtain ⟨ry, hry⟩ := vl_shape D gpy (m epy).1
  obtain ⟨rz, hrz⟩ := vl_shape D gpz (m epz).1
  obtain ⟨sx, hsx⟩ := vl_shape D gqx (m eqx).1
  obtain ⟨sy, hsy⟩ := vl_shape D gqy (m eqy).1
  obtain ⟨sz, hsz⟩ := vl_shape D gqz (m eqz).1
  obtain ⟨ty1, hty1⟩ := vl_shape D gpy (m epy).2
  obtain ⟨ty2, hty2⟩ := vl_shape D gqy (m eqy).2
  have ey1 := vl_rev D gpy (m epy).1 (m epy).2 hpy
  have ey2 := vl_rev D gqy (m eqy).1 (m eqy).2 hqy
  have lpx := vl_last D gpx (m epx).1 (m epx).2 hpx
  have lpz := vl_last D gpz (m epz).1 (m epz).2 hpz
  have lqx := vl_last D gqx (m eqx).1 (m eqx).2 hqx
  have lqz := vl_last D gqz (m eqz).1 (m eqz).2 hqz
  have mpxy := meet (ne epx epy hxy hpx hpy) (m epx).1 (m epy).1 p p
  have mpxz := meet (ne epx epz hxz hpx hpz) (m epx).1 (m epz).1 p p
  have mpyz := meet (ne epy epz hyz hpy hpz) (m epy).1 (m epz).1 p p
  have mqxy := meet (ne eqx eqy hxy hqx hqy) (m eqx).1 (m eqy).1 q q
  have mqxz := meet (ne eqx eqz hxz hqx hqz) (m eqx).1 (m eqz).1 q q
  have mqyz := meet (ne eqy eqz hyz hqy hqz) (m eqy).1 (m eqz).1 q q
  have my := meet (g := gpy) (g' := gqy) (w := y)
    (ne' (by rw [epy, Sym2.eq_swap]) (by rw [eqy, Sym2.eq_swap]) hpq (Ne.symm hpy) (Ne.symm hqy))
    (m epy).2 (m eqy).2 y y
  have apx := arc_vl D gpx p
  have apy := arc_vl D gpy p
  have apz := arc_vl D gpz p
  have aqx := arc_vl D gqx q
  have aqy := arc_vl D gqy q
  have aqz := arc_vl D gqz q
  have ay1 := arc_vl D gpy y
  have ay2 := arc_vl D gqy y
  rw [hrx] at apx lpx mpxy mpxz ⊢
  rw [hry] at apy ey1 mpxy mpyz ⊢
  rw [hrz] at apz lpz mpxz mpyz ⊢
  rw [hsx] at aqx lqx mqxy mqxz ⊢
  rw [hsy] at aqy ey2 mqxy mqyz ⊢
  rw [hsz] at aqz lqz mqxz mqyz ⊢
  rw [hty1] at ay1 ey1 my
  rw [hty2] at ay2 ey2 my
  exact k23G apx apy apz aqx aqy aqz ey1 ey2 ay1 ay2 lpx lpz lqx lqz mpxy mpxz mpyz mqxy mqxz mqyz my

end AlbertsonK

#print axioms AlbertsonK.adj_meet
#print axioms AlbertsonK.k23D
