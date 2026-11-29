import Albertson.PolyFamily

/-!
# Corner cutting, part A: segment geometry of a polygonal family

For a `PolyFamily` we record how the segments of the arcs meet, and choose a radius `ρ`
small against all distances between arc vertices and from vertices to segments.
-/

open Set Filter Topology Metric OMA.S_opg_crossing_numbers_and_coloring Schoenflies

noncomputable section

namespace OMA.AlbertsonFoundations

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet] {D : Drawing G}

namespace PF

variable (F : PolyFamily D)

/-- The vertex list of the arc of `e`. -/
def L (e : G.edgeFinset) : List P2 := (F.A e).vertices
/-- The number of segments of the arc of `e`. -/
def n (e : G.edgeFinset) : ℕ := (L F e).length - 1
/-- The `k`-th vertex of the arc of `e`. -/
def vx (e : G.edgeFinset) (k : ℕ) : P2 := (L F e).getD k 0
/-- The `k`-th segment of the arc of `e`. -/
def sg (e : G.edgeFinset) (k : ℕ) : Set P2 := segment ℝ (vx F e k) (vx F e (k + 1))

variable {F}

lemma len_eq (e : G.edgeFinset) : (L F e).length = n F e + 1 := by
  have := (F.A e).length_ge_two; unfold n L at *; omega

lemma one_le_n (e : G.edgeFinset) : 1 ≤ n F e := by
  have := (F.A e).length_ge_two; unfold n L at *; omega

lemma vx_eq {e : G.edgeFinset} {k : ℕ} (hk : k < (L F e).length) : vx F e k = (L F e)[k] :=
  List.getD_eq_getElem _ _ hk

lemma vx_mem {e : G.edgeFinset} {k : ℕ} (hk : k ≤ n F e) : vx F e k ∈ L F e := by
  rw [vx_eq (by rw [len_eq]; omega)]; exact List.getElem_mem _

lemma vx_inj {e : G.edgeFinset} {k l : ℕ} (hk : k ≤ n F e) (hl : l ≤ n F e)
    (h : vx F e k = vx F e l) : k = l := by
  rw [vx_eq (by rw [len_eq]; omega), vx_eq (by rw [len_eq]; omega)] at h
  exact (List.Nodup.getElem_inj_iff (F.A e).simple_vertices).mp h

lemma mem_L {e : G.edgeFinset} {p : P2} (hp : p ∈ L F e) : ∃ k ≤ n F e, p = vx F e k := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
  exact ⟨k, by rw [len_eq] at hk; omega, (vx_eq hk).symm⟩

lemma vx_zero (e : G.edgeFinset) : vx F e 0 = vpt D (eu e) := by
  rw [vx_eq (by rw [len_eq]; omega), ← F.src e]; exact PA.first _ _

lemma vx_n (e : G.edgeFinset) : vx F e (n F e) = vpt D (ev e) := by
  rw [vx_eq (by rw [len_eq]; omega), ← F.tgt e]
  have := PA.last (F.A e) (by have := (F.A e).length_ge_two; omega)
  unfold n L; exact this

lemma vx_inner {e : G.edgeFinset} {k : ℕ} (h0 : 0 < k) (hk : k < n F e) :
    vx F e k ∉ range (vpt D) := by
  rw [vx_eq (by rw [len_eq]; omega)]
  exact F.inner e k (by have := len_eq (F := F) e; unfold L at this; omega) h0

lemma vx_ne_succ {e : G.edgeFinset} {k : ℕ} (hk : k < n F e) : vx F e k ≠ vx F e (k + 1) :=
  fun h => by have := vx_inj (by omega) (by omega) h; omega

lemma sg_sub {e : G.edgeFinset} {k : ℕ} (hk : k < n F e) : sg F e k ⊆ (F.A e).carrier := by
  intro p hp
  rw [(F.A e).carrier_eq]
  refine ⟨k, by have := len_eq (F := F) e; unfold L at this; omega, ?_⟩
  have h1 := vx_eq (F := F) (e := e) (k := k) (by rw [len_eq]; omega)
  have h2 := vx_eq (F := F) (e := e) (k := k + 1) (by rw [len_eq]; omega)
  unfold sg at hp; rw [h1, h2] at hp; exact hp

lemma mem_segment_cases {x y p : P2} (hp : p ∈ segment ℝ x y) :
    p = x ∨ p = y ∨ p ∈ openSegment ℝ x y := by
  rw [← insert_endpoints_openSegment] at hp
  rcases hp with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

lemma vert_on_seg {e : G.edgeFinset} {k : ℕ} {p : P2} (hp : p ∈ L F e) (hk : k < n F e)
    (hps : p ∈ sg F e k) : p = vx F e k ∨ p = vx F e (k + 1) := by
  rcases mem_segment_cases hps with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    obtain ⟨m, hm, rfl⟩ := mem_L hp
    have hl := len_eq (F := F) e
    by_cases h1 : m = k
    · subst h1; exact vx_ne_succ hk (left_mem_openSegment_iff.mp h)
    by_cases h2 : m = k + 1
    · subst h2; exact vx_ne_succ hk (right_mem_openSegment_iff.mp h)
    have := (F.A e).vertices_avoid_nonincident_interiors (i := k) (k := m)
      (by unfold L at hl; omega) (by unfold L at hl; omega) h1 h2
    apply this
    rw [vx_eq (by omega), vx_eq (by omega), vx_eq (by omega)] at h
    exact h

lemma not_on_seg {e f : G.edgeFinset} {k : ℕ} {y : P2} (hy : y ∈ L F f) (hk : k < n F e)
    (h1 : y ≠ vx F e k) (h2 : y ≠ vx F e (k + 1)) : y ∉ sg F e k := by
  intro hys
  have hyL : y ∈ L F e := by
    by_cases hef : e = f
    · subst hef; exact hy
    · exact (F.meet e f hef y (sg_sub hk hys)
        (PolygonalArcVertexMemCarrier _ hy)).1
  rcases vert_on_seg hyL hk hys with h | h
  · exact h1 h
  · exact h2 h

lemma seg_inter_mem {e f : G.edgeFinset} {k l : ℕ} (hk : k < n F e) (hl : l < n F f)
    (hne : (e, k) ≠ (f, l)) {p : P2} (h1 : p ∈ sg F e k) (h2 : p ∈ sg F f l) :
    p ∈ L F e ∧ p ∈ L F f := by
  by_cases hef : e = f
  · subst hef
    have hkl : k ≠ l := fun h => hne (by rw [h])
    have hlen : (F.A e).vertices.length = n F e + 1 := len_eq (F := F) e
    have key : ∀ i j, i < j → i < n F e → j < n F e → p ∈ sg F e i → p ∈ sg F e j →
        p ∈ L F e := by
      intro i j hij hi hj hpi hpj
      have hint := (F.A e).segment_intersections (i := i) (j := j)
        (by omega) (by omega) hij
      unfold sg at hpi hpj
      have hl' : (L F e).length = n F e + 1 := hlen
      rw [vx_eq (k := i) (by omega), vx_eq (k := i + 1) (by omega)] at hpi
      rw [vx_eq (k := j) (by omega), vx_eq (k := j + 1) (by omega)] at hpj
      have hp : p ∈ segment ℝ (F.A e).vertices[i] (F.A e).vertices[i + 1] ∩
          segment ℝ (F.A e).vertices[j] (F.A e).vertices[j + 1] := ⟨hpi, hpj⟩
      rw [hint] at hp
      split_ifs at hp
      · rw [Set.mem_singleton_iff.mp hp]; exact List.getElem_mem _
      · exact absurd hp (Set.notMem_empty _)
    rcases lt_or_gt_of_ne hkl with h | h
    · exact ⟨key k l h hk hl h1 h2, key k l h hk hl h1 h2⟩
    · exact ⟨key l k h hl hk h2 h1, key l k h hl hk h2 h1⟩
  · exact F.meet e f hef p (sg_sub hk h1) (sg_sub hl h2)

lemma seg_inter {e f : G.edgeFinset} {k l : ℕ} (hk : k < n F e) (hl : l < n F f)
    (hne : (e, k) ≠ (f, l)) {p : P2} (h1 : p ∈ sg F e k) (h2 : p ∈ sg F f l) :
    (p = vx F e k ∨ p = vx F e (k + 1)) ∧ (p = vx F f l ∨ p = vx F f (l + 1)) :=
  ⟨vert_on_seg (seg_inter_mem hk hl hne h1 h2).1 hk h1,
    vert_on_seg (seg_inter_mem hk hl hne h1 h2).2 hl h2⟩

lemma seg_inter_sub {e f : G.edgeFinset} {k l : ℕ} (hk : k < n F e) (hl : l < n F f)
    (hne : (e, k) ≠ (f, l)) : (sg F e k ∩ sg F f l).Subsingleton := by
  rintro p ⟨hp1, hp2⟩ q ⟨hq1, hq2⟩
  by_contra hpq
  obtain ⟨hpe, hpf⟩ := seg_inter hk hl hne hp1 hp2
  obtain ⟨hqe, hqf⟩ := seg_inter hk hl hne hq1 hq2
  -- both ends of the two segments are p and q, so the midpoint is a common non-end point
  have hm1 : midpoint ℝ p q ∈ sg F e k := by
    have : segment ℝ p q ⊆ sg F e k := (convex_segment _ _).segment_subset hp1 hq1
    exact this (midpoint_mem_segment p q)
  have hm2 : midpoint ℝ p q ∈ sg F f l := by
    have : segment ℝ p q ⊆ sg F f l := (convex_segment _ _).segment_subset hp2 hq2
    exact this (midpoint_mem_segment p q)
  have hmp : midpoint ℝ p q ≠ p := fun h => hpq ((midpoint_eq_left_iff ℝ).mp h)
  have hmq : midpoint ℝ p q ≠ q := fun h => hpq ((midpoint_eq_right_iff ℝ).mp h)
  obtain ⟨hme, -⟩ := seg_inter hk hl hne hm1 hm2
  rcases hpe with hpe | hpe <;> rcases hqe with hqe | hqe <;> rcases hme with hme | hme
  all_goals first
    | exact hpq (hpe.trans hqe.symm)
    | exact hmp (hme.trans hpe.symm)
    | exact hmq (hme.trans hqe.symm)

/-- All arc vertices and all vertex images. -/
def W (F : PolyFamily D) : Finset P2 :=
  (Finset.univ : Finset G.edgeFinset).biUnion (fun e => (L F e).toFinset) ∪
    Finset.univ.image (vpt D)

lemma mem_W {e : G.edgeFinset} {p : P2} (hp : p ∈ L F e) : p ∈ W F :=
  Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, List.mem_toFinset.mpr hp⟩)

lemma vpt_mem_W (v : V) : vpt D v ∈ W F :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))

lemma W_not_on_seg {e : G.edgeFinset} {k : ℕ} {y : P2} (hy : y ∈ W F) (hk : k < n F e)
    (h1 : y ≠ vx F e k) (h2 : y ≠ vx F e (k + 1)) : y ∉ sg F e k := by
  rcases Finset.mem_union.mp hy with hy | hy
  · obtain ⟨f, -, hf⟩ := Finset.mem_biUnion.mp hy
    exact not_on_seg (List.mem_toFinset.mp hf) hk h1 h2
  · obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hy
    intro hys
    have hL : vpt D v ∈ L F e := by
      rcases F.avoid e v (sg_sub hk hys) with h | h
      · rw [h, ← vx_zero]; exact vx_mem (Nat.zero_le _)
      · rw [h, ← vx_n]; exact vx_mem le_rfl
    rcases vert_on_seg hL hk hys with h | h
    · exact h1 h
    · exact h2 h

lemma isClosed_segment' (x y : P2) : IsClosed (segment ℝ x y) := by
  rw [segment_eq_image_lineMap]
  exact (isCompact_Icc.image (AffineMap.lineMap_continuous)).isClosed

/-- A radius small against the geometry of the family. -/
structure Good (F : PolyFamily D) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  sep : ∀ y ∈ W F, ∀ y' ∈ W F, y ≠ y' → 4 * ρ ≤ dist y y'
  far : ∀ y ∈ W F, ∀ e, ∀ k < n F e, y ∉ sg F e k → 4 * ρ ≤ infDist y (sg F e k)

lemma ev_small {d : ℝ} (hd : 0 < d) : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 4 * ρ ≤ d := by
  have h : Tendsto (fun ρ : ℝ => 4 * ρ) (𝓝 0) (𝓝 0) := by
    convert (continuous_mul_left (4 : ℝ)).tendsto 0 using 2
    simp
  exact (h.eventually (eventually_le_nhds hd)).filter_mono nhdsWithin_le_nhds

lemma exists_good (F : PolyFamily D) : ∃ ρ, Good F ρ := by
  have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ y ∈ W F, ∀ y' ∈ W F, y ≠ y' → 4 * ρ ≤ dist y y' := by
    rw [eventually_all_finset]; intro y _
    rw [eventually_all_finset]; intro y' _
    by_cases h : y = y'
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · exact (ev_small (dist_pos.mpr h)).mono fun _ h2 _ => h2
  have h2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ y ∈ W F, ∀ e, ∀ k < n F e, y ∉ sg F e k →
      4 * ρ ≤ infDist y (sg F e k) := by
    rw [eventually_all_finset]; intro y _
    rw [eventually_all]; intro e
    have : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ k ∈ Finset.range (n F e), y ∉ sg F e k →
        4 * ρ ≤ infDist y (sg F e k) := by
      rw [eventually_all_finset]; intro k _
      by_cases h : y ∈ sg F e k
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · exact (ev_small ((isClosed_segment' _ _).notMem_iff_infDist_pos
          ⟨_, left_mem_segment ℝ _ _⟩ |>.mp h)).mono fun _ h2 _ => h2
    exact this.mono fun ρ h k hk => h k (Finset.mem_range.mpr hk)
  obtain ⟨ρ, ⟨ha, hb⟩, hc⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  exact ⟨ρ, ⟨hc, ha, hb⟩⟩

end PF

end OMA.AlbertsonFoundations
