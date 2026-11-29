import Albertson.Clean
import Albertson.PieceTrack
import Tablet.PlaneFaceData
import Tablet.PlanarRot90Decomposition

/-!
# Alternation at dummy vertices

In a plane planarization `S.DH` of a **clean** drawing `D`, the rotation at a dummy vertex
alternates between the two owner edges: the clockwise successor of a dart at a dummy never
has the same owner. This uses Pegden's geometric rotation (exposed through the
`clockwiseNext_antipodal_halfPlane` and `germDirection_ray_distinct` fields of `PlaneFaceData`).
-/

open Classical Finset

universe u

namespace OMA.AlbertsonFoundations.Alternation

open PieceTrack

local notation "P2" => EuclideanSpace ℝ (Fin 2)

/-- Near a point in the interior of one segment of a polygonal arc, the arc is that segment. -/
lemma arc_local (γ : PolygonalArc) (i : ℕ) (hi : i + 1 < γ.vertices.length) {x : P2}
    (hx : x ∈ openSegment ℝ γ.vertices[i] γ.vertices[i + 1]) :
    ∃ ε > 0, ∀ y ∈ γ.carrier, dist y x < ε →
      y ∈ segment ℝ γ.vertices[i] γ.vertices[i + 1] := by
  let segSet : ℕ → Set P2 := fun k =>
    if h : k + 1 < γ.vertices.length ∧ k ≠ i then segment ℝ γ.vertices[k] γ.vertices[k + 1]
    else ∅
  have hC : IsClosed (⋃ k ∈ Finset.range γ.vertices.length, segSet k) := by
    refine (Finset.isCompact_biUnion _ (fun k _ => ?_)).isClosed
    by_cases hk : k + 1 < γ.vertices.length ∧ k ≠ i
    · simp only [segSet, dif_pos hk]; rw [segment_eq_image]
      exact isCompact_Icc.image (by fun_prop)
    · simp only [segSet, dif_neg hk]; exact isCompact_empty
  have hne : γ.vertices[i] ≠ γ.vertices[i + 1] := by
    intro h
    have := (List.Nodup.getElem_inj_iff γ.simple_vertices).mp h
    omega
  have hx0 : x ≠ γ.vertices[i] := fun h => hne (left_mem_openSegment_iff.mp (h ▸ hx))
  have hx1 : x ≠ γ.vertices[i + 1] := fun h => hne (right_mem_openSegment_iff.mp (h ▸ hx))
  have hxi : x ∈ segment ℝ γ.vertices[i] γ.vertices[i + 1] := openSegment_subset_segment _ _ _ hx
  have hxC : x ∉ ⋃ k ∈ Finset.range γ.vertices.length, segSet k := by
    intro hm
    simp only [Set.mem_iUnion] at hm
    obtain ⟨k, -, hk⟩ := hm
    by_cases hk' : k + 1 < γ.vertices.length ∧ k ≠ i
    · simp only [segSet, dif_pos hk'] at hk
      rcases lt_or_gt_of_ne hk'.2 with hlt | hlt
      · have hint := γ.segment_intersections hk'.1 hi hlt
        have hm : x ∈ segment ℝ γ.vertices[k] γ.vertices[k + 1] ∩
            segment ℝ γ.vertices[i] γ.vertices[i + 1] := ⟨hk, hxi⟩
        rw [hint] at hm
        split_ifs at hm with hj
        · exact hx0 hm
        · exact hm
      · have hint := γ.segment_intersections hi hk'.1 hlt
        have hm : x ∈ segment ℝ γ.vertices[i] γ.vertices[i + 1] ∩
            segment ℝ γ.vertices[k] γ.vertices[k + 1] := ⟨hxi, hk⟩
        rw [hint] at hm
        split_ifs at hm with hj
        · subst hj; exact hx1 hm
        · exact hm
    · simp only [segSet, dif_neg hk'] at hk; exact hk
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hC.isOpen_compl x hxC
  refine ⟨ε, hε, fun y hy hd => ?_⟩
  rw [γ.carrier_eq] at hy
  obtain ⟨k, hk, hyk⟩ := hy
  by_cases hki : k = i
  · subst hki; exact hyk
  · exfalso
    refine hball (Metric.mem_ball.mpr hd) (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr
      (by omega), ?_⟩)
    simp only [segSet, dif_pos (And.intro hk hki)]; exact hyk

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
  {D : OrdinaryPolygonalDrawing G}

/-- The germ of a dart at a dummy vertex is parallel to the segment of its owner through the
dummy's position. -/
lemma germ_parallel (S : PState G D) (P : PlaneFaceData S.H S.DH)
    (w : S.W) (d : {d : S.H.Dart // d.toProd.1 = w}) (g : G.edgeFinset)
    (hg : S.own (P.dartEdge d.1) = g)
    (i : ℕ) (hi : i + 1 < (D.edgeArc g).vertices.length)
    (hx : S.DH.vertexPlacement w ∈
      openSegment ℝ (D.edgeArc g).vertices[i] (D.edgeArc g).vertices[i + 1]) :
    ∃ c : ℝ, P.germDirection w d =
      c • ((D.edgeArc g).vertices[i + 1] - (D.edgeArc g).vertices[i]) := by
  set x := S.DH.vertexPlacement w
  set γ := D.edgeArc g
  obtain ⟨ε, hε, hloc⟩ := arc_local γ i hi hx
  obtain ⟨r, hr, -, hgerm⟩ := P.radialGerm_eq_openSegment w d
  set u := P.germDirection w d
  have hu : u ≠ 0 := P.germDirection_ne_zero w d
  set e := P.dartEdge d.1
  obtain ⟨a, b, -, -, hends⟩ := S.DH.edgeArc_endpoints e
  -- a neighbourhood of `x` avoiding the other endpoints
  have hN : Metric.ball x ε ∩ ({S.DH.vertexPlacement a, S.DH.vertexPlacement b} \ {x})ᶜ ∈
      nhds x := by
    refine Filter.inter_mem (Metric.ball_mem_nhds x hε) ?_
    refine IsOpen.mem_nhds (isOpen_compl_iff.mpr (Set.toFinite _).isClosed) ?_
    simp
  have htend : Filter.Tendsto (fun τ : ℝ => x + τ • (r • u)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds x) := by
    have : Filter.Tendsto (fun τ : ℝ => x + τ • (r • u)) (nhds 0) (nhds (x + (0 : ℝ) • (r • u))) :=
      ((continuous_const.add (continuous_id.smul continuous_const)).tendsto 0)
    rw [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨τ, hτN, hτ⟩ := ((htend.eventually_mem hN).and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
  set y := x + τ • (r • u)
  have hyx : y ≠ x := by
    intro h
    have : τ • (r • u) = 0 := by
      have := congrArg (fun q => q - x) h; simpa [y] using this
    rcases smul_eq_zero.mp this with h1 | h1
    · exact hτ.1.ne' h1
    · rcases smul_eq_zero.mp h1 with h2 | h2
      · exact hr.ne' h2
      · exact hu h2
  have hyN := hτN
  simp only [Set.mem_inter_iff, Metric.mem_ball, Set.mem_compl_iff, Set.mem_diff,
    Set.mem_insert_iff, Set.mem_singleton_iff, not_and, not_not] at hyN
  have hya : y ≠ S.DH.vertexPlacement a := fun h => hyx (hyN.2 (Or.inl h))
  have hyb : y ≠ S.DH.vertexPlacement b := fun h => hyx (hyN.2 (Or.inr h))
  have hygerm : y ∈ P.radialGerm w d := by
    rw [hgerm, openSegment_eq_image']
    exact ⟨τ, hτ, by simp [y] <;> rfl⟩
  have hycar : y ∈ (S.DH.edgeArc e).carrier := P.radialGerm_subset_dartArc w d hygerm
  have hyrel : y ∈ (S.DH.edgeArc e).relativeInterior := by
    rw [(S.DH.edgeArc e).relativeInterior_eq]
    refine ⟨hycar, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact ⟨hya, hyb⟩
    · exact ⟨hyb, hya⟩
  have hyγ : y ∈ γ.carrier := by
    have := S.relint_sub e hyrel
    rw [hg, (D.edgeArc g).relativeInterior_eq] at this
    exact this.1
  have hyseg := hloc y hyγ hyN.1
  rw [segment_eq_image'] at hyseg
  obtain ⟨s, -, hs⟩ := hyseg
  have hxseg := openSegment_subset_segment _ _ _ hx
  rw [segment_eq_image'] at hxseg
  obtain ⟨s', -, hs'⟩ := hxseg
  refine ⟨(τ * r)⁻¹ * (s - s'), ?_⟩
  have hτr : τ * r ≠ 0 := mul_ne_zero hτ.1.ne' hr.ne'
  have key : (τ * r) • u = (s - s') • (γ.vertices[i + 1] - γ.vertices[i]) := by
    have h1 : y - x = (τ * r) • u := by simp [y, mul_smul]
    rw [← h1, ← hs, ← hs']; module
  rw [mul_smul, ← key, smul_smul, inv_mul_cancel₀ hτr, one_smul]

/-- A dart at `w` along a given incident edge. -/
lemma dart_of_edge (S : PState G D) (P : PlaneFaceData S.H S.DH) (w : S.W)
    (e : S.H.edgeFinset) (hw : w ∈ e.1) :
    ∃ d : {d : S.H.Dart // d.toProd.1 = w}, P.dartEdge d.1 = e := by
  have hadj : S.H.Adj w (Sym2.Mem.other hw) := by
    have h := e.2
    rw [SimpleGraph.mem_edgeFinset, ← Sym2.other_spec hw] at h
    exact h
  refine ⟨⟨⟨(w, Sym2.Mem.other hw), hadj⟩, rfl⟩, Subtype.ext ?_⟩
  rw [P.dartEdge_eq, SimpleGraph.Dart.edge_mk]
  exact Sym2.other_spec hw

lemma mem_dartEdge (S : PState G D) (P : PlaneFaceData S.H S.DH) (w : S.W)
    (d : {d : S.H.Dart // d.toProd.1 = w}) : w ∈ (P.dartEdge d.1).1 := by
  rw [P.dartEdge_eq]
  obtain ⟨d, hd⟩ := d
  subst hd
  exact Sym2.mem_mk_left _ _

/-- The core of alternation, for one ordering of the two owners. -/
lemma alt_core (S : PState G D) (P : PlaneFaceData S.H S.DH) (w : S.W)
    (d : {d : S.H.Dart // d.toProd.1 = w}) (Δg Δh : P2)
    (hnp : ¬ ∃ c : ℝ, Δh = c • Δg)
    (hd : ∃ c : ℝ, P.germDirection w d = c • Δg)
    (hd' : ∃ c : ℝ, P.germDirection w (P.clockwiseNext w d) = c • Δg)
    (f₁ f₂ : {d : S.H.Dart // d.toProd.1 = w}) (hf : f₁ ≠ f₂)
    (h₁ : ∃ c : ℝ, P.germDirection w f₁ = c • Δh)
    (h₂ : ∃ c : ℝ, P.germDirection w f₂ = c • Δh) : False := by
  set u := P.germDirection w d
  have hu : u ≠ 0 := P.germDirection_ne_zero w d
  obtain ⟨α, hα⟩ := hd
  obtain ⟨β, hβ⟩ := hd'
  have hα0 : α ≠ 0 := by rintro rfl; simp at hα; exact hu hα
  have hβ0 : β ≠ 0 := by
    rintro rfl; simp at hβ; exact P.germDirection_ne_zero w _ hβ
  have hdd' : P.clockwiseNext w d ≠ d := by
    intro h
    have := (P.clockwiseNext_eq_self_iff_isolated w d).mp h
    exact hf ((this f₁).trans (this f₂).symm)
  have hβu : P.germDirection w (P.clockwiseNext w d) = (β / α) • u := by
    rw [hβ, hα, smul_smul, div_mul_cancel₀ _ hα0]
  have hneg : β / α < 0 := by
    rcases lt_trichotomy (β / α) 0 with h | h | h
    · exact h
    · exact absurd h (div_ne_zero hβ0 hα0)
    · exact absurd (P.germDirection_ray_distinct w d _ ⟨β / α, h, hβu⟩).symm hdd'
  have hhalf := P.clockwiseNext_antipodal_halfPlane w d
    ⟨-(β / α), by linarith, by rw [neg_neg]; exact hβu⟩
  have hdec := PlanarRot90Decomposition u Δh hu
  set A := inner ℝ Δh u / ‖u‖ ^ 2
  set B := inner ℝ Δh (PlanarRot90 u) / ‖u‖ ^ 2
  have hB : B ≠ 0 := by
    intro hB0
    apply hnp
    refine ⟨A * α, ?_⟩
    rw [hdec, hB0, zero_smul, add_zero, hα, smul_smul]
  obtain ⟨γ₁, hγ₁⟩ := h₁
  obtain ⟨γ₂, hγ₂⟩ := h₂
  have hγ₁0 : γ₁ ≠ 0 := by rintro rfl; simp at hγ₁; exact P.germDirection_ne_zero w _ hγ₁
  have hγ₂0 : γ₂ ≠ 0 := by rintro rfl; simp at hγ₂; exact P.germDirection_ne_zero w _ hγ₂
  have hb : ∀ (f : {d : S.H.Dart // d.toProd.1 = w}) (γ : ℝ),
      P.germDirection w f = γ • Δh → 0 ≤ γ * B := by
    intro f γ hfγ
    refine hhalf f (γ * A) (γ * B) ?_
    rw [hfγ, hdec, smul_add, smul_smul, smul_smul]
  have hb1 := hb f₁ γ₁ hγ₁
  have hb2 := hb f₂ γ₂ hγ₂
  have hneg2 : γ₂ / γ₁ < 0 := by
    rcases lt_trichotomy (γ₂ / γ₁) 0 with h | h | h
    · exact h
    · exact absurd h (div_ne_zero hγ₂0 hγ₁0)
    · exfalso; apply hf
      refine P.germDirection_ray_distinct w f₁ f₂ ⟨γ₂ / γ₁, h, ?_⟩
      rw [hγ₂, hγ₁, smul_smul, div_mul_cancel₀ _ hγ₁0]
  have hprod : γ₁ * γ₂ < 0 := by
    have : γ₂ / γ₁ * γ₁ ^ 2 = γ₁ * γ₂ := by field_simp
    rw [← this]; exact mul_neg_of_neg_of_pos hneg2 (by positivity)
  have hB2 : 0 < B ^ 2 := by positivity
  nlinarith [mul_nonneg hb1 hb2]

/-- **Alternation at dummy vertices.** In a plane planarization of a clean drawing, the clockwise
successor of a dart at a dummy vertex belongs to the other owner edge. -/
theorem alternation (S : PState G D) (P : PlaneFaceData S.H S.DH) (hcl : Clean.Clean D)
    (w : S.W) (hw : w ∉ Set.range S.ι) (d : {d : S.H.Dart // d.toProd.1 = w}) :
    S.own (P.dartEdge (P.clockwiseNext w d).1) ≠ S.own (P.dartEdge d.1) := by
  intro hsame
  obtain ⟨g, h, hgh, -, hinc, cg, ch⟩ := S.dummy w hw
  obtain ⟨eg₁, heg₁, eg₂, heg₂, hgne⟩ := Finset.one_lt_card.mp (by rw [cg]; norm_num)
  obtain ⟨eh₁, heh₁, eh₂, heh₂, hhne⟩ := Finset.one_lt_card.mp (by rw [ch]; norm_num)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at heg₁ heg₂ heh₁ heh₂
  have hxg : S.DH.vertexPlacement w ∈ (D.edgeArc g).relativeInterior := by
    have := S.dummy_pos w hw eg₁ heg₁.1; rwa [heg₁.2] at this
  have hxh : S.DH.vertexPlacement w ∈ (D.edgeArc h).relativeInterior := by
    have := S.dummy_pos w hw eh₁ heh₁.1; rwa [heh₁.2] at this
  obtain ⟨i, j, hi, hj, hxi, hxj, hnp⟩ := hcl g h _ hgh hxg hxh
  have hΔg : (D.edgeArc g).vertices[i + 1] - (D.edgeArc g).vertices[i] ≠ 0 := by
    intro h0
    have h1 := sub_eq_zero.mp h0
    have := (List.Nodup.getElem_inj_iff (D.edgeArc g).simple_vertices).mp h1
    omega
  have hnp' := Clean.nonparallel_symm hΔg hnp
  obtain ⟨fg₁, hfg₁⟩ := dart_of_edge S P w eg₁ heg₁.1
  obtain ⟨fg₂, hfg₂⟩ := dart_of_edge S P w eg₂ heg₂.1
  obtain ⟨fh₁, hfh₁⟩ := dart_of_edge S P w eh₁ heh₁.1
  obtain ⟨fh₂, hfh₂⟩ := dart_of_edge S P w eh₂ heh₂.1
  have hgerm_g : ∀ f : {d : S.H.Dart // d.toProd.1 = w}, S.own (P.dartEdge f.1) = g →
      ∃ c : ℝ, P.germDirection w f =
        c • ((D.edgeArc g).vertices[i + 1] - (D.edgeArc g).vertices[i]) :=
    fun f hf => germ_parallel S P w f g hf i hi hxi
  have hgerm_h : ∀ f : {d : S.H.Dart // d.toProd.1 = w}, S.own (P.dartEdge f.1) = h →
      ∃ c : ℝ, P.germDirection w f =
        c • ((D.edgeArc h).vertices[j + 1] - (D.edgeArc h).vertices[j]) :=
    fun f hf => germ_parallel S P w f h hf j hj hxj
  rcases hinc _ (mem_dartEdge S P w d) with hdo | hdo
  · refine alt_core S P w d _ _ hnp (hgerm_g d hdo) (hgerm_g _ (hsame.trans hdo)) fh₁ fh₂
      (fun he => hhne (by rw [← hfh₁, ← hfh₂, he])) (hgerm_h fh₁ (by rw [hfh₁]; exact heh₁.2))
      (hgerm_h fh₂ (by rw [hfh₂]; exact heh₂.2))
  · refine alt_core S P w d _ _ hnp' (hgerm_h d hdo) (hgerm_h _ (hsame.trans hdo)) fg₁ fg₂
      (fun he => hgne (by rw [← hfg₁, ← hfg₂, he])) (hgerm_g fg₁ (by rw [hfg₁]; exact heg₁.2))
      (hgerm_g fg₂ (by rw [hfg₂]; exact heg₂.2))

end OMA.AlbertsonFoundations.Alternation

#print axioms OMA.AlbertsonFoundations.Alternation.alternation
