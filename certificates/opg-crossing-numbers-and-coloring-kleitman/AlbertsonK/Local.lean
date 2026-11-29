/-
# Local structure of an ordinary polygonal drawing near its vertices

For an ordinary polygonal drawing there is a radius `R > 0` such that, within distance `2R` of a
vertex `w`, the drawing consists only of the initial segments of the edges at `w`, in pairwise
distinct directions (`dir`). Every edge can be truncated at either end, at distance `R`
(`mpiece`), with control of the truncated arc near its ends.
-/
import AlbertsonK.PolyDraw
import AlbertsonK.Trunc
import Tablet.PolygonalArcReverse

open Set Schoenflies OMA.S_opg_crossing_numbers_and_coloring

set_option linter.unusedSectionVars false

noncomputable section

namespace AlbertsonK

lemma carrier_poly (Γ : PolygonalArc) : Γ.carrier = poly Γ.vertices := by
  rw [Γ.carrier_eq]; ext z; rw [mem_poly_iff _ Γ.length_ge_two]; rfl

lemma arcList (Γ : PolygonalArc) : IsArcList Γ.vertices := isArcList_of _
  (fun i hi e => by have := (List.Nodup.getElem_inj_iff Γ.simple_vertices).mp e; omega)
  (fun i j hi hj hij => Γ.segment_intersections hi hj hij)

lemma shape (Γ : PolygonalArc) : ∃ b rest, Γ.vertices = Γ.source :: b :: rest := by
  have hs := Γ.source_eq_head
  have hl := Γ.length_ge_two
  rcases hv : Γ.vertices with _ | ⟨u, _ | ⟨b, rest⟩⟩
  · rw [hv] at hl; simp at hl
  · rw [hv] at hl; simp at hl
  · rw [hv] at hs; simp only [List.head?_cons, Option.some.injEq] at hs
    exact ⟨b, rest, by rw [hs]⟩

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [Fintype H.edgeSet]
  (D : OrdinaryPolygonalDrawing H)

/-- The arc of `g`, oriented away from `w`. -/
def ori (g : H.edgeFinset) (w : V) : PolygonalArc :=
  if (D.edgeArc g).source = D.vertexPlacement w then D.edgeArc g
  else PolygonalArcReverse (D.edgeArc g)

lemma ori_carrier (g : H.edgeFinset) (w : V) : (ori D g w).carrier = (D.edgeArc g).carrier := by
  unfold ori; split_ifs <;> rfl

lemma ends (g : H.edgeFinset) {w : V} (hw : w ∈ (g : Sym2 V)) :
    ∃ w', w' ≠ w ∧ g.1 = s(w, w') ∧
      (((D.edgeArc g).source = D.vertexPlacement w ∧ (D.edgeArc g).target = D.vertexPlacement w') ∨
       ((D.edgeArc g).source = D.vertexPlacement w' ∧ (D.edgeArc g).target = D.vertexPlacement w)) := by
  obtain ⟨u, v, hadj, he, hor⟩ := D.edgeArc_endpoints g
  have huv : u ≠ v := hadj.ne
  rw [he] at hw
  rcases Sym2.mem_iff.mp hw with rfl | rfl
  · exact ⟨v, huv.symm, he, hor⟩
  · exact ⟨u, huv, by rw [he, Sym2.eq_swap], hor.symm⟩

lemma ori_source (g : H.edgeFinset) {w : V} (hw : w ∈ (g : Sym2 V)) :
    (ori D g w).source = D.vertexPlacement w := by
  unfold ori; split_ifs with h
  · exact h
  · obtain ⟨w', -, -, hor⟩ := ends D g hw
    rcases hor with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact (h h1).elim
    · exact h2

lemma ori_rev (g : H.edgeFinset) {w w' : V} (hw : w ∈ (g : Sym2 V)) (hw' : w' ∈ (g : Sym2 V))
    (hne : w ≠ w') : (ori D g w').vertices = (ori D g w).vertices.reverse := by
  have hinj := D.vertexPlacement_injective
  obtain ⟨x, hx, he, hor⟩ := ends D g hw
  have hxw : w' = x := by
    rw [he] at hw'; rcases Sym2.mem_iff.mp hw' with h | h
    · exact (hne h.symm).elim
    · exact h
  subst hxw
  unfold ori
  rcases hor with ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [if_neg (by rw [h1]; exact fun h => hne (hinj h)), if_pos h1]; rfl
  · rw [if_pos h1, if_neg (by rw [h1]; exact fun h => hne (hinj h).symm)]
    show (D.edgeArc g).vertices = (D.edgeArc g).vertices.reverse.reverse
    rw [List.reverse_reverse]

lemma mem_carrier_vertex {g : H.edgeFinset} {v : V} (h : D.vertexPlacement v ∈ (D.edgeArc g).carrier) :
    v ∈ (g : Sym2 V) := by
  obtain ⟨u, u', -, he, hor⟩ := D.edgeArc_endpoints g
  have hc := (D.edgeArc g).relativeInterior_eq
  have hnv := D.no_vertex_in_edge_interior v g
  rw [hc] at hnv
  have : D.vertexPlacement v = (D.edgeArc g).source ∨ D.vertexPlacement v = (D.edgeArc g).target := by
    by_contra hh; push Not at hh; exact hnv ⟨h, by rintro (h' | h'); exacts [hh.1 h', hh.2 h']⟩
  have hinj := D.vertexPlacement_injective
  rw [he]
  rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at this <;>
    rcases this with h' | h' <;> simp [hinj h']

lemma mem_relint {g : H.edgeFinset} {z : Plane} (hz : z ∈ (D.edgeArc g).carrier)
    (hv : ∀ v ∈ (g : Sym2 V), z ≠ D.vertexPlacement v) : z ∈ (D.edgeArc g).relativeInterior := by
  rw [(D.edgeArc g).relativeInterior_eq]
  obtain ⟨u, u', -, he, hor⟩ := D.edgeArc_endpoints g
  have hu : u ∈ (g : Sym2 V) := by rw [he]; exact Sym2.mem_mk_left _ _
  have hu' : u' ∈ (g : Sym2 V) := by rw [he]; exact Sym2.mem_mk_right _ _
  refine ⟨hz, ?_⟩
  rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;>
    rintro (h | h) <;> first | exact hv _ hu h | exact hv _ hu' h

/-- The set that must stay away from `w`. -/
def bad (w : V) : Set Plane :=
  (⋃ g : H.edgeFinset, if w ∈ (g : Sym2 V) then poly (ori D g w).vertices.tail
    else (D.edgeArc g).carrier) ∪ (D.crossingSet : Set Plane) ∪
    D.vertexPlacement '' {v | v ≠ w}

lemma bad_closed (w : V) : IsClosed (bad D w) := by
  refine IsCompact.isClosed (((isCompact_iUnion fun g => ?_).union
    D.crossingSet.finite_toSet.isCompact).union ((Set.toFinite _).isCompact))
  split_ifs
  · exact isCompact_poly _
  · rw [carrier_poly]; exact isCompact_poly _

lemma not_mem_bad (w : V) : D.vertexPlacement w ∉ bad D w := by
  have hinj := D.vertexPlacement_injective
  rintro ((⟨_, ⟨g, rfl⟩, hz⟩ | hz) | ⟨v, hv, hvw⟩)
  · simp only at hz
    split_ifs at hz with hw
    · obtain ⟨b, rest, hs⟩ := shape (ori D g w)
      have hl := arcList (ori D g w)
      rw [hs, ori_source D g hw] at hl
      rw [hs, ori_source D g hw] at hz
      simp only [List.tail_cons] at hz
      have : D.vertexPlacement w ∈ segment ℝ (D.vertexPlacement w) b ∩ poly (b :: rest) :=
        ⟨left_mem_segment ℝ _ _, hz⟩
      rw [hl.2.1] at this
      exact hl.1 this
    · exact hw (mem_carrier_vertex D hz)
  · obtain ⟨e1, -, -, h1, -⟩ := (D.crossingSet_spec _).mp hz
    exact D.no_vertex_in_edge_interior w e1 h1
  · exact hv (hinj hvw)

theorem exists_R : ∃ R > 0, ∀ w, ∀ z ∈ bad D w, 2 * R < dist z (D.vertexPlacement w) := by
  have hε : ∀ w, ∃ ε > 0, ∀ z ∈ bad D w, ε ≤ dist z (D.vertexPlacement w) := by
    intro w
    rcases (bad D w).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · refine ⟨Metric.infDist (D.vertexPlacement w) (bad D w),
        ((bad_closed D w).notMem_iff_infDist_pos hne).mp (not_mem_bad D w), fun z hz => ?_⟩
      rw [dist_comm]; exact Metric.infDist_le_dist_of_mem hz
  choose ε hεp hεd using hε
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨1, one_pos, fun w => (hV.false w).elim⟩
  · obtain ⟨w0, hw0⟩ := Finite.exists_min ε
    refine ⟨ε w0 / 3, by linarith [hεp w0], fun w z hz => ?_⟩
    have := hεd w z hz
    have := hw0 w
    linarith [hεp w0]

/-- A good radius. -/
structure Rad (R : ℝ) : Prop where
  pos : 0 < R
  far : ∀ w, ∀ z ∈ bad D w, 2 * R < dist z (D.vertexPlacement w)

variable {D} {R : ℝ}

/-- Second vertex of `g` from `w`, and the direction of `g` at `w`. -/
def sec (D : OrdinaryPolygonalDrawing H) (g : H.edgeFinset) (w : V) : Plane :=
  (ori D g w).vertices.getD 1 0
def dir (D : OrdinaryPolygonalDrawing H) (g : H.edgeFinset) (w : V) : Plane :=
  ud (D.vertexPlacement w) (sec D g w)

lemma shape' (g : H.edgeFinset) {w : V} (hw : w ∈ (g : Sym2 V)) :
    ∃ rest, (ori D g w).vertices = D.vertexPlacement w :: sec D g w :: rest := by
  obtain ⟨b, rest, hs⟩ := shape (ori D g w)
  refine ⟨rest, ?_⟩
  rw [hs, ori_source D g hw]; simp [sec, hs]

lemma Rad.tail (hR : Rad D R) {g : H.edgeFinset} {w : V} (hw : w ∈ (g : Sym2 V)) {z : Plane}
    (hz : z ∈ poly (ori D g w).vertices.tail) : 2 * R < dist z (D.vertexPlacement w) :=
  hR.far w z (Or.inl (Or.inl (mem_iUnion.mpr ⟨g, by simp only [if_pos hw]; exact hz⟩)))

lemma Rad.nonincident (hR : Rad D R) {g : H.edgeFinset} {w : V} (hw : w ∉ (g : Sym2 V)) {z : Plane}
    (hz : z ∈ (D.edgeArc g).carrier) : 2 * R < dist z (D.vertexPlacement w) :=
  hR.far w z (Or.inl (Or.inl (mem_iUnion.mpr ⟨g, by simp only [if_neg hw]; exact hz⟩)))

lemma Rad.cross (hR : Rad D R) {z : Plane} (hz : z ∈ D.crossingSet) (w : V) :
    2 * R < dist z (D.vertexPlacement w) := hR.far w z (Or.inl (Or.inr hz))

lemma Rad.vert (hR : Rad D R) {v w : V} (h : v ≠ w) :
    2 * R < dist (D.vertexPlacement v) (D.vertexPlacement w) := hR.far w _ (Or.inr ⟨v, h, rfl⟩)

lemma Rad.len (hR : Rad D R) {g : H.edgeFinset} {w : V} (hw : w ∈ (g : Sym2 V)) :
    2 * R < ‖sec D g w - D.vertexPlacement w‖ := by
  obtain ⟨rest, hs⟩ := shape' (D := D) g hw
  have := hR.tail hw (z := sec D g w) (by rw [hs]; exact mem_poly_of_mem (List.mem_cons_self ..))
  rwa [dist_eq_norm] at this

lemma Rad.sec_ne (hR : Rad D R) {g : H.edgeFinset} {w : V} (hw : w ∈ (g : Sym2 V)) :
    D.vertexPlacement w ≠ sec D g w := by
  intro h; have := hR.len hw; rw [← h, sub_self, norm_zero] at this; linarith [hR.pos]

lemma Rad.norm_dir (hR : Rad D R) {g : H.edgeFinset} {w : V} (hw : w ∈ (g : Sym2 V)) :
    ‖dir D g w‖ = 1 := norm_ud (hR.sec_ne hw)

/-- Near `w`, the arc of an edge at `w` is its initial segment. -/
lemma Rad.near (hR : Rad D R) {g : H.edgeFinset} {w : V} (hw : w ∈ (g : Sym2 V)) {z : Plane}
    (hz : z ∈ (D.edgeArc g).carrier) (hd : dist z (D.vertexPlacement w) ≤ 2 * R) :
    z ∈ segment ℝ (D.vertexPlacement w) (sec D g w) ∧
      z = D.vertexPlacement w + dist z (D.vertexPlacement w) • dir D g w := by
  obtain ⟨rest, hs⟩ := shape' (D := D) g hw
  rw [← ori_carrier D g w, carrier_poly, hs, poly_cons_cons] at hz
  rcases hz with hz | hz
  · refine ⟨hz, ?_⟩
    obtain ⟨t, ht, rfl⟩ := mem_seg_ray (hR.sec_ne hw) hz
    rw [show ud (D.vertexPlacement w) (sec D g w) = dir D g w from rfl,
      dist_ray _ _ (hR.norm_dir hw) ht.1]
  · have := hR.tail hw (z := z) (by rw [hs]; exact hz)
    linarith

lemma Rad.ray_mem (hR : Rad D R) {g : H.edgeFinset} {w : V} (hw : w ∈ (g : Sym2 V)) {t : ℝ}
    (ht : t ∈ Icc 0 (2 * R)) : D.vertexPlacement w + t • dir D g w ∈ (D.edgeArc g).carrier := by
  obtain ⟨rest, hs⟩ := shape' (D := D) g hw
  rw [← ori_carrier D g w, carrier_poly, hs, poly_cons_cons]
  left
  rw [seg_eq_ray (hR.sec_ne hw)]
  exact ray_mem_seg _ _ ⟨ht.1, ht.2.trans (hR.len hw).le⟩

/-- Ray points close to `w` that are not `w` lie in the relative interior. -/
lemma Rad.ray_relint (hR : Rad D R) {g : H.edgeFinset} {w : V} (hw : w ∈ (g : Sym2 V)) {t : ℝ}
    (ht : t ∈ Ioc 0 R) : D.vertexPlacement w + t • dir D g w ∈ (D.edgeArc g).relativeInterior := by
  refine mem_relint D (hR.ray_mem hw ⟨ht.1.le, by linarith [ht.2, hR.pos]⟩) fun v _ h => ?_
  have hd := dist_ray (D.vertexPlacement w) _ (hR.norm_dir hw) ht.1.le
  rw [h] at hd
  by_cases hvw : v = w
  · subst hvw; rw [dist_self] at hd; linarith [ht.1]
  · have := hR.vert hvw; linarith [ht.2, hR.pos]

/-- Distinct edges at `w` leave `w` in distinct directions. -/
lemma Rad.dir_ne (hR : Rad D R) {g g' : H.edgeFinset} {w : V} (hw : w ∈ (g : Sym2 V))
    (hw' : w ∈ (g' : Sym2 V)) (hne : g ≠ g') : dir D g w ≠ dir D g' w := by
  intro h
  have hR1 : R ∈ Ioc 0 R := ⟨hR.pos, le_rfl⟩
  have h1 := hR.ray_relint hw hR1
  have h2 := hR.ray_relint hw' hR1
  rw [← h] at h2
  have hc := hR.cross ((D.crossingSet_spec _).mpr ⟨g, g', hne, h1, h2⟩) w
  rw [dist_ray _ _ (hR.norm_dir hw) hR.pos.le] at hc
  linarith [hR.pos]

lemma ud_swap {a b : Plane} : ud b a = -ud a b := by
  rw [ud, ud, norm_sub_rev, ← smul_neg, neg_sub]

lemma ray_back {a b : Plane} (h : a ≠ b) (s : ℝ) : a + (‖b - a‖ - s) • ud a b = b + s • ud b a := by
  rw [sub_smul, ← add_sub_assoc, ray_end h, ud_swap, smul_neg, sub_eq_add_neg, neg_neg]

lemma Rad.ray_seg (hR : Rad D R) {g : H.edgeFinset} {w : V} (hw : w ∈ (g : Sym2 V)) {s : ℝ}
    (hs : s ∈ Icc 0 R) :
    D.vertexPlacement w + s • dir D g w ∈ segment ℝ (D.vertexPlacement w) (sec D g w) := by
  rw [seg_eq_ray (hR.sec_ne hw)]
  exact ray_mem_seg _ _ ⟨hs.1, hs.2.trans (by linarith [hR.len hw, hR.pos])⟩

lemma Rad.ray_ne_sec (hR : Rad D R) {g : H.edgeFinset} {w : V} (hw : w ∈ (g : Sym2 V)) {s : ℝ}
    (hs : s ∈ Icc 0 R) : D.vertexPlacement w + s • dir D g w ≠ sec D g w := by
  intro h
  have := hR.len hw
  rw [← h, ← dist_eq_norm, dist_ray _ _ (hR.norm_dir hw) hs.1] at this
  linarith [hs.2, hR.pos]

/-- Truncation point: `R` along `g` from `v` (if `t`), else `v` itself. -/
def tp (D : OrdinaryPolygonalDrawing H) (R : ℝ) (g : H.edgeFinset) (v : V) (t : Bool) : Plane :=
  D.vertexPlacement v + (if t then R else 0) • dir D g v

lemma Rad.tsR (hR : Rad D R) (t : Bool) : (if t then R else 0) ∈ Icc 0 R := by
  split_ifs
  · exact ⟨hR.pos.le, le_rfl⟩
  · exact ⟨le_rfl, hR.pos.le⟩

/-- The arc of `g`, truncated at radius `R` at the flagged ends. -/
theorem Rad.mpiece (hR : Rad D R) {g : H.edgeFinset} {v v' : V} (hv : v ∈ (g : Sym2 V))
    (hv' : v' ∈ (g : Sym2 V)) (hne : v ≠ v') (t0 t1 : Bool) :
    ∃ M ⊆ (D.edgeArc g).carrier, IsArcBetween M (tp D R g v t0) (tp D R g v' t1) ∧
      (t0 = true → ∀ z ∈ M, dist z (D.vertexPlacement v) ≤ R →
        z = D.vertexPlacement v + R • dir D g v) ∧
      (t1 = true → ∀ z ∈ M, dist z (D.vertexPlacement v') ≤ R →
        z = D.vertexPlacement v' + R • dir D g v') := by
  obtain ⟨rest, hs⟩ := shape' (D := D) g hv
  obtain ⟨rest', hs'⟩ := shape' (D := D) g hv'
  have hrev := ori_rev D g hv hv' hne
  have hl := arcList (ori D g v)
  rw [hs] at hl
  have hs0R := hR.tsR t0
  have hs1R := hR.tsR t1
  have hnear : ∀ {w : V} (hw : w ∈ (g : Sym2 V)) (t : Bool) {z : Plane},
      z ∈ (D.edgeArc g).carrier → dist z (D.vertexPlacement w) ≤ R →
      (z ∈ segment ℝ (D.vertexPlacement w) (sec D g w) →
        (if t then R else 0) ≤ dist z (D.vertexPlacement w)) →
      t = true → z = D.vertexPlacement w + R • dir D g w := by
    intro w hw t z hz hd hseg ht
    obtain ⟨h1, h2⟩ := hR.near hw hz (by linarith [hR.pos])
    have := hseg h1
    rw [ht, if_pos rfl] at this
    rw [h2, le_antisymm hd this]
  have hcar : (D.edgeArc g).carrier = poly (D.vertexPlacement v :: sec D g v :: rest) := by
    rw [← ori_carrier D g v, carrier_poly, hs]
  rcases rest with _ | ⟨x, r⟩
  · -- a single segment
    rw [hs, hs'] at hrev
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.cons.injEq] at hrev
    obtain ⟨e1, e2, -⟩ := hrev
    have hne' := hR.sec_ne hv
    have hL := hR.len hv
    obtain ⟨M, hM, hsub, hd⟩ := trunc_arc2 hne' hs0R.1
      (s1 := ‖sec D g v - D.vertexPlacement v‖ - (if t1 then R else 0)) (by linarith [hs0R.2, hs1R.2, hR.pos])
      (by linarith [hs1R.1])
    refine ⟨M, ?_, ?_, ?_, ?_⟩
    · rw [hcar, poly_cons_cons, poly_singleton]; exact hsub.trans subset_union_left
    · rw [ray_back hne', ← e1] at hM
      simp only [tp, dir]; rw [e2, ← e1]; exact hM
    · intro ht z hz hdz
      exact hnear hv t0 (hsub.trans (by rw [hcar, poly_cons_cons]; exact subset_union_left) hz)
        hdz (fun _ => (hd z hz).1) ht
    · intro ht z hz hdz
      refine hnear hv' t1 (hsub.trans (by rw [hcar, poly_cons_cons]; exact subset_union_left) hz)
        hdz (fun _ => ?_) ht
      have := (hd z hz).2
      rw [e1]; linarith
  · -- at least two segments
    rw [hs, hs'] at hrev
    have hrev' : D.vertexPlacement v :: sec D g v :: x :: r =
        rest'.reverse ++ [sec D g v', D.vertexPlacement v'] := by
      have := congrArg List.reverse hrev
      simp only [List.reverse_reverse] at this
      rw [← this]; simp
    rcases hr : rest'.reverse with _ | ⟨h0, m⟩
    · rw [hr] at hrev'; simp at hrev'
    rw [hr, List.cons_append, List.cons.injEq] at hrev'
    obtain ⟨-, hm⟩ := hrev'
    have hq0 := hR.ray_seg hv hs0R
    have hq0b := hR.ray_ne_sec hv hs0R
    have hq1 := hR.ray_seg hv' hs1R
    have hq1y := hR.ray_ne_sec hv' hs1R
    rw [segment_symm] at hq1
    obtain ⟨M, hM, hsub, hd⟩ := trunc_arc3 hl hm hq0 hq0b hq1 hq1y
    refine ⟨M, hcar ▸ hsub, hM, ?_, ?_⟩
    · intro ht z hz hdz
      refine hnear hv t0 (hcar ▸ hsub hz) hdz (fun h => ?_) ht
      have := (hd z hz).1 h
      rwa [dist_ray _ _ (hR.norm_dir hv) hs0R.1] at this
    · intro ht z hz hdz
      refine hnear hv' t1 (hcar ▸ hsub hz) hdz (fun h => ?_) ht
      have := (hd z hz).2 (by rw [segment_symm]; exact h)
      rwa [dist_ray _ _ (hR.norm_dir hv') hs1R.1] at this

end AlbertsonK

#print axioms AlbertsonK.exists_R
#print axioms AlbertsonK.Rad.dir_ne
#print axioms AlbertsonK.Rad.mpiece
