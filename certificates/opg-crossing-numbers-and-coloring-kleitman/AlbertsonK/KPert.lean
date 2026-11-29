/-
# Small translations of segments

`sh δ t` translates a segment by `δ`.  Crossing indicators of disjoint segments vanish
for small `δ`, crossings in general position are stable, and every orientation value
`o … (· + δ)` has an eventual sign given by its value at `δ = 0` (if nonzero) or by a
linear form in `δ`.
-/
import AlbertsonK.KPar

open Set Filter Topology Schoenflies

noncomputable section

namespace AlbertsonK

/-- Cross product. -/
def cr2 (a b : Plane) : ℝ := a 0 * b 1 - a 1 * b 0

/-- Translate a segment. -/
def sh (δ : Plane) (t : Plane × Plane) : Plane × Plane := (t.1 + δ, t.2 + δ)

lemma o_add (x y w δ : Plane) : o x y (w + δ) = o x y w + cr2 (y - x) δ := by
  simp only [o, cr2, PiLp.add_apply, PiLp.sub_apply]; ring

lemma o_sh (p q w δ : Plane) : o (p + δ) (q + δ) w = o p q w - cr2 (q - p) δ := by
  simp only [o, cr2, PiLp.add_apply, PiLp.sub_apply]; ring

lemma cr2_self (a : Plane) : cr2 a a = 0 := by unfold cr2; ring

lemma continuous_cr2 (a : Plane) : Continuous (fun δ : Plane => cr2 a δ) := by
  unfold cr2
  have h0 : Continuous (fun δ : Plane => δ 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous (fun δ : Plane => δ 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
  fun_prop

/-- Eventual sign of `c + cr2 a δ`. -/
lemma ev_sign (c : ℝ) (a : Plane) :
    ∀ᶠ δ in 𝓝 (0 : Plane), decide (0 < c + cr2 a δ) =
      if c = 0 then decide (0 < cr2 a δ) else decide (0 < c) := by
  by_cases hc : c = 0
  · exact Eventually.of_forall fun δ => by simp [hc]
  · have hcont : ContinuousAt (fun δ : Plane => c + cr2 a δ) 0 :=
      (continuous_const.add (continuous_cr2 a)).continuousAt
    have h0 : (fun δ : Plane => c + cr2 a δ) 0 = c := by simp [cr2]
    rcases lt_or_gt_of_ne hc with h | h
    · have := hcont.eventually (gt_mem_nhds (by rw [h0]; exact h : (fun δ : Plane => c + cr2 a δ) 0 < 0))
      filter_upwards [this] with δ hδ
      simp [hc, not_lt.2 hδ.le, not_lt.2 h.le]
    · have := hcont.eventually (lt_mem_nhds (by rw [h0]; exact h : 0 < (fun δ : Plane => c + cr2 a δ) 0))
      filter_upwards [this] with δ hδ
      simp [hc, hδ, h]

lemma cpt_seg (x y : Plane) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

/-- A sign crossing gives a common point. -/
lemma lam_mem {g e : ℝ} (h : decide (0 < g) ≠ decide (0 < e)) :
    g - e ≠ 0 ∧ 0 ≤ g / (g - e) ∧ g / (g - e) ≤ 1 := by
  by_cases hg : 0 < g
  · have he : ¬ 0 < e := by intro he; simp [hg, he] at h
    push_neg at he
    have hpos : 0 < g - e := by linarith
    refine ⟨hpos.ne', div_nonneg hg.le hpos.le, (div_le_one hpos).2 (by linarith)⟩
  · have he : 0 < e := by by_contra he; simp [hg, he] at h
    push_neg at hg
    have hneg : g - e < 0 := by linarith
    refine ⟨hneg.ne, div_nonneg_of_nonpos hg hneg.le, (div_le_one_of_neg hneg).2 (by linarith)⟩

lemma o_line (a b : Plane) (l : ℝ) (w : Plane) :
    o w (w + (0 : Plane)) a = 0 ∧
    o a b ((1 - l) • a + l • b) = 0 := by
  constructor <;> simp only [o, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] <;> ring

lemma o_comb (c d a b : Plane) (l : ℝ) :
    o c d ((1 - l) • a + l • b) = (1 - l) * o c d a + l * o c d b := by
  simp only [o, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem xc_inter {s t : Plane × Plane} (h : xc s t = true) :
    (segment ℝ s.1 s.2 ∩ segment ℝ t.1 t.2).Nonempty := by
  obtain ⟨a, b⟩ := s; obtain ⟨c, d⟩ := t
  simp only [xc, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨n1, l0, l1⟩ := lam_mem h2
  obtain ⟨n2, m0, m1⟩ := lam_mem h1
  set l := o c d a / (o c d a - o c d b)
  set m := o a b c / (o a b c - o a b d)
  have hl : (1 - l) * o c d a + l * o c d b = 0 := by
    simp only [l]; field_simp; ring
  have hm : (1 - m) * o a b c + m * o a b d = 0 := by
    simp only [m]; field_simp; ring
  set x : Plane := (1 - l) • a + l • b
  set y : Plane := (1 - m) • c + m • d
  have ex1 : o c d x = 0 := by rw [o_comb]; exact hl
  have ey1 : o a b y = 0 := by rw [o_comb]; exact hm
  have ex2 : o a b x = 0 := (o_line a b l a).2
  have ey2 : o c d y = 0 := (o_line c d m c).2
  have hdet : o a b d - o a b c ≠ 0 := fun h0 => n2 (by linarith)
  have hxy : x = y := by
    have u1 : o a b x - o a b y = 0 := by rw [ex2, ey1]; ring
    have u2 : o c d x - o c d y = 0 := by rw [ex1, ey2]; ring
    simp only [o] at u1 u2 hdet
    apply plane_ext
    · have : (o a b d - o a b c) * (x 0 - y 0) = 0 := by
        simp only [o]; linear_combination (d 0 - c 0) * u1 - (b 0 - a 0) * u2
      have := (mul_eq_zero.1 this).resolve_left (by simpa [o] using hdet)
      linarith
    · have : (o a b d - o a b c) * (x 1 - y 1) = 0 := by
        simp only [o]; linear_combination (d 1 - c 1) * u1 - (b 1 - a 1) * u2
      have := (mul_eq_zero.1 this).resolve_left (by simpa [o] using hdet)
      linarith
  refine ⟨x, ⟨1 - l, l, by linarith, l0, by ring, rfl⟩, ?_⟩
  rw [hxy]; exact ⟨1 - m, m, by linarith, m0, by ring, rfl⟩

/-- Disjoint segments do not cross after a small translation. -/
theorem ev_disj {s t : Plane × Plane} (h : Disjoint (segment ℝ s.1 s.2) (segment ℝ t.1 t.2)) :
    ∀ᶠ δ in 𝓝 (0 : Plane), xc s (sh δ t) = false := by
  set K : Set Plane := (fun x : Plane × Plane => x.1 - x.2) '' (segment ℝ s.1 s.2 ×ˢ segment ℝ t.1 t.2)
  have hK : IsCompact K :=
    ((cpt_seg _ _).prod (cpt_seg _ _)).image (continuous_fst.sub continuous_snd)
  have h0 : (0 : Plane) ∉ K := by
    rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩
    have : x = y := sub_eq_zero.1 hxy
    subst this
    exact Set.disjoint_left.1 h hx hy
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds h0] with δ hδ
  by_contra hc
  rw [Bool.not_eq_false] at hc
  obtain ⟨x, hx1, hx2⟩ := xc_inter hc
  apply hδ
  refine ⟨⟨x, x - δ⟩, ⟨hx1, ?_⟩, by simp⟩
  have : x - δ = -δ + x := by abel
  rw [this]
  have h2 : (-δ + (t.1 + δ)) = t.1 := by abel
  have h3 : (-δ + (t.2 + δ)) = t.2 := by abel
  rw [← h2, ← h3, mem_segment_translate]
  exact hx2

/-- Crossings in general position are stable under small translations. -/
theorem ev_stable {s t : Plane × Plane} (h1 : o s.1 s.2 t.1 ≠ 0) (h2 : o s.1 s.2 t.2 ≠ 0)
    (h3 : o t.1 t.2 s.1 ≠ 0) (h4 : o t.1 t.2 s.2 ≠ 0) :
    ∀ᶠ δ in 𝓝 (0 : Plane), xc s (sh δ t) = xc s t := by
  have e1 := ev_sign (o s.1 s.2 t.1) (s.2 - s.1)
  have e2 := ev_sign (o s.1 s.2 t.2) (s.2 - s.1)
  have e3 := ev_sign (o t.1 t.2 s.1) (-(t.2 - t.1))
  have e4 := ev_sign (o t.1 t.2 s.2) (-(t.2 - t.1))
  filter_upwards [e1, e2, e3, e4] with δ k1 k2 k3 k4
  have m : ∀ a : Plane, cr2 (-a) δ = - cr2 a δ := fun a => by
    simp only [cr2, PiLp.neg_apply]; ring
  unfold xc sh
  simp only [o_add, o_sh, sub_eq_add_neg, ← m] at *
  rw [k1, k2, k3, k4, if_neg h1, if_neg h2, if_neg h3, if_neg h4]

end AlbertsonK
