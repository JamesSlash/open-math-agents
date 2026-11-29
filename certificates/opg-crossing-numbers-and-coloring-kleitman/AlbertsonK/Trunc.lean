/-
# Truncating a simple polygonal path at its ends
-/
import Schoenflies.Graph.Redrawing
import AlbertsonK.Geo

open Set Schoenflies

noncomputable section

namespace AlbertsonK

lemma seg_sub {a b q : Plane} (hq : q ∈ segment ℝ a b) : segment ℝ q b ⊆ segment ℝ a b :=
  (convex_segment a b).segment_subset hq (right_mem_segment ℝ a b)

lemma seg_sub' {a b q : Plane} (hq : q ∈ segment ℝ a b) : segment ℝ a q ⊆ segment ℝ a b :=
  (convex_segment a b).segment_subset (left_mem_segment ℝ a b) hq

/-- Replace the head. -/
lemma trunc_head {a b q : Plane} {rest : List Plane} (h : IsArcList (a :: b :: rest))
    (hq : q ∈ segment ℝ a b) (hqb : q ≠ b) :
    IsArcList (q :: b :: rest) ∧ poly (q :: b :: rest) ⊆ poly (a :: b :: rest) := by
  refine ⟨⟨hqb, ?_, h.2.2⟩, ?_⟩
  · apply Subset.antisymm
    · intro z hz
      have : z ∈ segment ℝ a b ∩ poly (b :: rest) := ⟨seg_sub hq hz.1, hz.2⟩
      rwa [h.2.1] at this
    · rintro z rfl
      exact ⟨right_mem_segment ℝ _ _, mem_poly_of_mem (List.mem_cons_self ..)⟩
  · rw [poly_cons_cons, poly_cons_cons]
    exact union_subset_union (seg_sub hq) subset_rfl

lemma poly_append_pair : ∀ (l : List Plane) (a b : Plane),
    poly (l ++ [a, b]) = poly (l ++ [a]) ∪ segment ℝ a b
  | [], a, b => by
    simp only [List.nil_append, poly_cons_cons, poly_singleton]
    ext z; simp only [mem_union, mem_singleton_iff]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inr (by rw [h]; exact right_mem_segment ℝ a b)
    · rintro (h | h)
      · exact Or.inl (by rw [h]; exact left_mem_segment ℝ a b)
      · exact Or.inl h
  | [x], a, b => by
    simp only [List.cons_append, List.nil_append, poly_cons_cons, poly_singleton]
    ext z; simp only [mem_union, mem_singleton_iff]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inr (h ▸ right_mem_segment ℝ a b)
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl (h ▸ left_mem_segment ℝ a b))
      · exact Or.inr (Or.inl h)
  | x :: y :: l, a, b => by
    simp only [List.cons_append]
    rw [poly_cons_cons, poly_cons_cons]
    have := poly_append_pair (y :: l) a b
    simp only [List.cons_append] at this
    rw [this, union_assoc]

lemma mem_poly_last (l : List Plane) (a : Plane) : a ∈ poly (l ++ [a]) :=
  mem_poly_of_mem (by simp)

/-- Replace the last vertex. -/
lemma trunc_last : ∀ (l : List Plane) {a b q : Plane}, IsArcList (l ++ [a, b]) →
    q ∈ segment ℝ a b → q ≠ a →
    IsArcList (l ++ [a, q]) ∧ poly (l ++ [a, q]) ⊆ poly (l ++ [a, b])
  | [], a, b, q, h, hq, hqa => by
    refine ⟨⟨hqa.symm, ?_, trivial⟩, ?_⟩
    · ext z; simp only [poly_singleton, mem_inter_iff, mem_singleton_iff]
      constructor
      · exact fun h => h.2
      · rintro rfl; exact ⟨right_mem_segment ℝ _ _, rfl⟩
    · have := poly_append_pair [] a q
      have h2 := poly_append_pair [] a b
      rw [this, h2]
      exact union_subset_union subset_rfl (seg_sub' hq)
  | [x], a, b, q, h, hq, hqa => by
    simp only [List.cons_append, List.nil_append] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    have ih := trunc_last [] h3 hq hqa
    simp only [List.nil_append] at ih
    refine ⟨⟨h1, ?_, ih.1⟩, ?_⟩
    · apply Subset.antisymm
      · intro z hz
        have : z ∈ segment ℝ x a ∩ poly [a, b] := ⟨hz.1, ih.2 hz.2⟩
        rwa [h2] at this
      · rintro z rfl; exact ⟨right_mem_segment ℝ _ _, mem_poly_of_mem (by simp)⟩
    · rw [poly_cons_cons, poly_cons_cons]; exact union_subset_union subset_rfl ih.2
  | x :: y :: l, a, b, q, h, hq, hqa => by
    simp only [List.cons_append] at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    have ih := trunc_last (y :: l) (by simpa using h3) hq hqa
    simp only [List.cons_append] at ih
    refine ⟨⟨h1, ?_, ih.1⟩, ?_⟩
    · apply Subset.antisymm
      · intro z hz
        have : z ∈ segment ℝ x y ∩ poly (y :: (l ++ [a, b])) := ⟨hz.1, ih.2 hz.2⟩
        rwa [h2] at this
      · rintro z rfl; exact ⟨right_mem_segment ℝ _ _, mem_poly_of_mem (by simp)⟩
    · rw [poly_cons_cons, poly_cons_cons]; exact union_subset_union subset_rfl ih.2

/-- Points of a segment along a ray: `a + s u` to `a + L u`. -/
lemma seg_ray {a u z : Plane} {s L : ℝ} (hsL : s ≤ L)
    (hz : z ∈ segment ℝ (a + s • u) (a + L • u)) : ∃ t ∈ Icc s L, z = a + t • u := by
  obtain ⟨x, y, hx, hy, hxy, rfl⟩ := hz
  have h1 := mul_nonneg hy (sub_nonneg.mpr hsL)
  have h2 := mul_nonneg hx (sub_nonneg.mpr hsL)
  have hx' : x = 1 - y := by linarith
  have e1 : x * s + y * L = s + y * (L - s) := by rw [hx']; ring
  have e2 : x * s + y * L = L - x * (L - s) := by rw [hx']; ring
  refine ⟨x * s + y * L, ⟨by linarith, by linarith⟩, ?_⟩
  rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul, hxy, one_smul,
    ← add_smul]

lemma dist_ray (a u : Plane) (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 ≤ t) : dist (a + t • u) a = t := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_of_nonneg ht]

/-- Unit direction from `a` to `b`. -/
def ud (a b : Plane) : Plane := ‖b - a‖⁻¹ • (b - a)

lemma norm_ud {a b : Plane} (h : a ≠ b) : ‖ud a b‖ = 1 := by
  have : ‖b - a‖ ≠ 0 := by rw [norm_ne_zero_iff, sub_ne_zero]; exact h.symm
  rw [ud, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this]

lemma ray_end {a b : Plane} (h : a ≠ b) : a + ‖b - a‖ • ud a b = b := by
  have : ‖b - a‖ ≠ 0 := by rw [norm_ne_zero_iff, sub_ne_zero]; exact h.symm
  rw [ud, smul_smul, mul_inv_cancel₀ this, one_smul, add_sub_cancel]

lemma seg_eq_ray {a b : Plane} (h : a ≠ b) :
    segment ℝ a b = segment ℝ (a + (0 : ℝ) • ud a b) (a + ‖b - a‖ • ud a b) := by
  rw [zero_smul, add_zero, ray_end h]

/-- Points of a segment as ray points. -/
lemma mem_seg_ray {a b z : Plane} (h : a ≠ b) (hz : z ∈ segment ℝ a b) :
    ∃ t ∈ Icc 0 ‖b - a‖, z = a + t • ud a b := by
  rw [seg_eq_ray h] at hz
  exact seg_ray (norm_nonneg _) hz

lemma dist_mono_seg {a b q z : Plane} (h : a ≠ b) (hq : q ∈ segment ℝ a b)
    (hz : z ∈ segment ℝ q b) : dist q a ≤ dist z a := by
  obtain ⟨s, hs, rfl⟩ := mem_seg_ray h hq
  have hb := ray_end h
  rw [show segment ℝ (a + s • ud a b) b = segment ℝ (a + s • ud a b) (a + ‖b - a‖ • ud a b) by
    rw [hb]] at hz
  obtain ⟨t, ht, rfl⟩ := seg_ray hs.2 hz
  rw [dist_ray _ _ (norm_ud h) hs.1, dist_ray _ _ (norm_ud h) (hs.1.trans ht.1)]
  exact ht.1

lemma dist_mono_seg' {a b q z : Plane} (h : a ≠ b) (hq : q ∈ segment ℝ a b)
    (hz : z ∈ segment ℝ a q) : dist q b ≤ dist z b := by
  rw [segment_symm] at hq hz
  exact dist_mono_seg h.symm hq hz

lemma seg_sub_poly : ∀ (l : List Plane) (y c : Plane), segment ℝ y c ⊆ poly (l ++ [y, c]) := by
  intro l y c
  rw [poly_append_pair]; exact subset_union_right

lemma inter_last : ∀ (l : List Plane) {y c z : Plane}, IsArcList (l ++ [y, c]) →
    z ∈ poly (l ++ [y]) → z ∈ segment ℝ y c → z = y
  | [], y, c, z, _, hz, _ => by simpa using hz
  | [x], y, c, z, h, hz, hz' => by
    simp only [List.cons_append, List.nil_append] at h hz
    rw [poly_cons_cons, poly_singleton] at hz
    have h2 := h.2.2.2.1
    have h1 := h.2.1
    rcases hz with hz | hz
    · have : z ∈ segment ℝ x y ∩ poly [y, c] := ⟨hz, by
        rw [poly_cons_cons]; exact Or.inl hz'⟩
      rw [h1] at this; exact this
    · exact hz
  | x :: x' :: l, y, c, z, h, hz, hz' => by
    simp only [List.cons_append] at h hz
    rw [poly_cons_cons] at hz
    have ih := inter_last (x' :: l) (y := y) (c := c) (z := z) (by simpa using h.2.2)
    rcases hz with hz | hz
    · have hm : z ∈ segment ℝ x x' ∩ poly (x' :: (l ++ [y, c])) := ⟨hz, by
        have := seg_sub_poly (x' :: l) y c hz'; simpa using this⟩
      rw [h.2.1] at hm
      rw [mem_singleton_iff] at hm
      subst hm
      exact ih (by simpa using mem_poly_of_mem (List.mem_cons_self ..)) hz'
    · exact ih (by simpa using hz) hz'

/-- Truncating both ends of a simple polygonal path with at least two segments. -/
theorem trunc_arc3 {a b y c q0 q1 : Plane} {rest m : List Plane}
    (hl : IsArcList (a :: b :: rest)) (hm : b :: rest = m ++ [y, c])
    (hq0 : q0 ∈ segment ℝ a b) (hq0b : q0 ≠ b) (hq1 : q1 ∈ segment ℝ y c) (hq1y : q1 ≠ y) :
    ∃ M, IsArcBetween M q0 q1 ∧ M ⊆ poly (a :: b :: rest) ∧
      ∀ z ∈ M, (z ∈ segment ℝ a b → dist q0 a ≤ dist z a) ∧
        (z ∈ segment ℝ y c → dist q1 c ≤ dist z c) := by
  obtain ⟨h1, s1⟩ := trunc_head hl hq0 hq0b
  have h1' : IsArcList ((q0 :: m) ++ [y, c]) := by rw [List.cons_append, ← hm]; exact h1
  obtain ⟨h2, s2⟩ := trunc_last (q0 :: m) h1' hq1 hq1y
  have hab : a ≠ b := hl.1
  have hyc : y ≠ c := by
    have := (show IsArcList (m ++ [y, c]) by rw [← hm]; exact hl.2.2)
    clear * - this
    induction m with
    | nil => exact this.1
    | cons x m ih =>
      cases m with
      | nil => exact this.2.2.1
      | cons x' m => exact ih this.2.2
  refine ⟨poly ((q0 :: m) ++ [y, q1]), ?_, ?_, ?_⟩
  · rw [List.cons_append] at h2 ⊢
    rcases hm2 : m ++ [y, q1] with _ | ⟨v, rest'⟩
    · simp at hm2
    · rw [hm2] at h2
      have := isArcBetween_poly q0 v rest' h2
      have e : lastP v rest' = q1 := by
        rw [← lastP_cons q0, ← hm2, show m ++ [y, q1] = (m ++ [y]) ++ [q1] by simp, lastP_append]
      rwa [e] at this
  · refine s2.trans ?_
    rw [List.cons_append, ← hm]; exact s1
  · intro z hz
    constructor
    · intro hza
      have hz1 : z ∈ poly (q0 :: b :: rest) := by
        have := s2 hz; rw [List.cons_append, ← hm] at this; exact this
      rw [poly_cons_cons] at hz1
      rcases hz1 with hz1 | hz1
      · exact dist_mono_seg hab hq0 hz1
      · have : z ∈ segment ℝ a b ∩ poly (b :: rest) := ⟨hza, hz1⟩
        rw [hl.2.1, mem_singleton_iff] at this
        subst this
        exact dist_mono_seg hab hq0 (right_mem_segment ℝ _ _)
    · intro hzy
      rw [poly_append_pair] at hz
      rcases hz with hz | hz
      · have := inter_last (q0 :: m) h1' hz hzy
        subst this
        exact dist_mono_seg' hyc hq1 (left_mem_segment ℝ _ _)
      · exact dist_mono_seg' hyc hq1 hz

lemma ray_mem_seg (a u : Plane) {s0 s1 s : ℝ} (h : s ∈ Icc s0 s1) :
    a + s • u ∈ segment ℝ (a + s0 • u) (a + s1 • u) := by
  rw [segment_eq_image']
  rcases eq_or_lt_of_le (h.1.trans h.2) with he | hlt
  · have : s = s0 := le_antisymm (he ▸ h.2) h.1
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [this]; simp⟩
  · refine ⟨(s - s0) / (s1 - s0), ⟨div_nonneg (by linarith [h.1]) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith [h.2])⟩, ?_⟩
    simp only [add_sub_add_left_eq_sub, ← sub_smul]
    rw [smul_smul, div_mul_cancel₀ _ (by linarith), add_assoc, ← add_smul]
    congr 2; ring

/-- Truncating both ends of a single segment. -/
theorem trunc_arc2 {a c : Plane} (hac : a ≠ c) {s0 s1 : ℝ} (h0 : 0 ≤ s0) (h01 : s0 < s1)
    (h1 : s1 ≤ ‖c - a‖) :
    ∃ M, IsArcBetween M (a + s0 • ud a c) (a + s1 • ud a c) ∧ M ⊆ segment ℝ a c ∧
      ∀ z ∈ M, s0 ≤ dist z a ∧ ‖c - a‖ - s1 ≤ dist z c := by
  have hu := norm_ud hac
  have hc := (ray_end hac).symm
  generalize ‖c - a‖ = L at *
  generalize ud a c = u at *
  subst hc
  refine ⟨segment ℝ (a + s0 • u) (a + s1 • u), isArcBetween_segment ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun z => dist z a) h
    simp only [dist_ray _ _ hu h0, dist_ray _ _ hu (h0.trans h01.le)] at this
    linarith
  · rw [show segment ℝ a (a + L • u) = segment ℝ (a + (0 : ℝ) • u) (a + L • u) by simp]
    exact (convex_segment _ _).segment_subset (ray_mem_seg a u ⟨h0, by linarith⟩)
      (ray_mem_seg a u ⟨by linarith, h1⟩)
  · intro z hz
    obtain ⟨t, ht, rfl⟩ := seg_ray h01.le hz
    rw [dist_ray _ _ hu (h0.trans ht.1)]
    refine ⟨ht.1, ?_⟩
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hu, mul_one,
      Real.norm_eq_abs, abs_of_nonpos (by linarith [ht.2])]
    linarith [ht.2]

end AlbertsonK

#print axioms AlbertsonK.trunc_arc3
#print axioms AlbertsonK.trunc_arc2
