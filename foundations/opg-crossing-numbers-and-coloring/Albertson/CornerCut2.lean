import Albertson.CornerCut

/-!
# Corner cutting, part B: cut points and how the cut pieces meet

Each segment of an arc is shortened by `ρ` at its inner ends (the S-pieces) and each inner
corner is replaced by a chord between the two nearby cut points (the C-pieces).  Open pieces
are disjoint except chords at a common corner of two different arcs, and closed pieces meet
in at most one point.
-/

open Set Filter Topology Metric OMA.S_opg_crossing_numbers_and_coloring Schoenflies

noncomputable section

namespace OMA.AlbertsonFoundations

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet] {D : Drawing G}

namespace PF

variable (F : PolyFamily D) (ρ : ℝ)

/-- Length of a segment. -/
def ell (e : G.edgeFinset) (k : ℕ) : ℝ := dist (vx F e k) (vx F e (k + 1))
/-- Parameter of the start of the S-piece of a segment. -/
def ca (e : G.edgeFinset) (k : ℕ) : ℝ := if k = 0 then 0 else ρ / ell F e k
/-- Parameter of the end of the S-piece of a segment. -/
def cb (e : G.edgeFinset) (k : ℕ) : ℝ := if k + 1 = n F e then 1 else 1 - ρ / ell F e k
/-- The point with parameter `c` on a segment. -/
def pt (e : G.edgeFinset) (k : ℕ) (c : ℝ) : P2 := AffineMap.lineMap (vx F e k) (vx F e (k + 1)) c
/-- The `i`-th point of the cut path of `e`. -/
def pos (e : G.edgeFinset) (i : ℕ) : P2 :=
  if i % 2 = 0 then pt F e (i / 2) (ca F ρ e (i / 2)) else pt F e (i / 2) (cb F ρ e (i / 2))

variable {F ρ}

lemma pos_even (e : G.edgeFinset) (k : ℕ) : pos F ρ e (2 * k) = pt F e k (ca F ρ e k) := by
  simp [pos]

lemma pos_odd (e : G.edgeFinset) (k : ℕ) : pos F ρ e (2 * k + 1) = pt F e k (cb F ρ e k) := by
  simp [pos, Nat.add_mod]; congr 2 <;> omega

lemma seg_pt (e : G.edgeFinset) (k : ℕ) {c₁ c₂ : ℝ} (h : c₁ ≤ c₂) :
    segment ℝ (pt F e k c₁) (pt F e k c₂) = pt F e k '' Icc c₁ c₂ := by
  rw [← segment_eq_Icc h]
  exact (image_segment ℝ (AffineMap.lineMap (vx F e k) (vx F e (k + 1))) c₁ c₂).symm

lemma oseg_pt (e : G.edgeFinset) (k : ℕ) {c₁ c₂ : ℝ} (h : c₁ < c₂) :
    openSegment ℝ (pt F e k c₁) (pt F e k c₂) = pt F e k '' Ioo c₁ c₂ := by
  rw [← openSegment_eq_Ioo h]
  exact (image_openSegment ℝ (AffineMap.lineMap (vx F e k) (vx F e (k + 1))) c₁ c₂).symm

lemma dist_pt_left (e : G.edgeFinset) (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    dist (pt F e k c) (vx F e k) = c * ell F e k := by
  rw [pt, dist_lineMap_left, Real.norm_of_nonneg hc]; rfl

lemma dist_pt_right (e : G.edgeFinset) (k : ℕ) {c : ℝ} (hc : c ≤ 1) :
    dist (pt F e k c) (vx F e (k + 1)) = (1 - c) * ell F e k := by
  rw [pt, dist_lineMap_right, Real.norm_of_nonneg (by linarith)]; rfl

lemma pt_mem_sg (e : G.edgeFinset) (k : ℕ) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    pt F e k c ∈ sg F e k := by
  rw [sg, segment_eq_image_lineMap]; exact ⟨c, hc, rfl⟩

lemma ell_pos {e : G.edgeFinset} {k : ℕ} (hk : k < n F e) : 0 < ell F e k :=
  dist_pos.mpr (vx_ne_succ hk)

lemma pt_ne_W {e : G.edgeFinset} {k : ℕ} (hk : k < n F e) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    {y : P2} (hy : y ∈ W F) : pt F e k c ≠ y := by
  intro h
  have hl := ell_pos (F := F) hk
  by_cases e1 : y = vx F e k
  · have := dist_pt_left (F := F) e k hc.1.le
    rw [h, e1, dist_self] at this
    nlinarith [hc.1]
  by_cases e2 : y = vx F e (k + 1)
  · have := dist_pt_right (F := F) e k hc.2.le
    rw [h, e2, dist_self] at this
    nlinarith [hc.2]
  obtain ⟨f, hf⟩ := W_mem hy
  exact not_on_seg hf hk e1 e2 (h ▸ pt_mem_sg e k ⟨hc.1.le, hc.2.le⟩)

section Good

variable (hρ : Good F ρ)
include hρ

lemma ell_ge {e : G.edgeFinset} {k : ℕ} (hk : k < n F e) : 4 * ρ ≤ ell F e k :=
  hρ.sep _ (mem_W (vx_mem (by omega))) _ (mem_W (vx_mem (by omega))) (vx_ne_succ hk)

lemma r_pos {e : G.edgeFinset} {k : ℕ} (hk : k < n F e) : 0 < ρ / ell F e k :=
  div_pos hρ.pos (ell_pos hk)

lemma r_le {e : G.edgeFinset} {k : ℕ} (hk : k < n F e) : ρ / ell F e k ≤ 1 / 4 := by
  rw [div_le_iff₀ (ell_pos hk)]; linarith [ell_ge hρ hk]

lemma r_mul {e : G.edgeFinset} {k : ℕ} (hk : k < n F e) : ρ / ell F e k * ell F e k = ρ :=
  div_mul_cancel₀ _ (ell_pos hk).ne'

lemma ca_mem {e : G.edgeFinset} {k : ℕ} (hk : k < n F e) : 0 ≤ ca F ρ e k ∧ ca F ρ e k ≤ 1 / 4 := by
  unfold ca; split_ifs
  · norm_num
  · exact ⟨(r_pos hρ hk).le, r_le hρ hk⟩

lemma cb_mem {e : G.edgeFinset} {k : ℕ} (hk : k < n F e) : 3 / 4 ≤ cb F ρ e k ∧ cb F ρ e k ≤ 1 := by
  unfold cb; split_ifs
  · norm_num
  · constructor <;> linarith [r_pos hρ hk, r_le hρ hk]

lemma pt_far {e : G.edgeFinset} {k : ℕ} (hk : k < n F e) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    {y : P2} (hy : y ∈ W F) (h1 : y = vx F e k → ρ ≤ c * ell F e k)
    (h2 : y = vx F e (k + 1) → ρ ≤ (1 - c) * ell F e k) : ρ ≤ dist (pt F e k c) y := by
  by_cases e1 : y = vx F e k
  · rw [e1, dist_pt_left e k hc.1]; exact h1 e1
  by_cases e2 : y = vx F e (k + 1)
  · rw [e2, dist_pt_right e k hc.2]; exact h2 e2
  obtain ⟨f, hf⟩ := W_mem hy
  have := hρ.far y hy e k hk (not_on_seg hf hk e1 e2)
  calc ρ ≤ 4 * ρ := by linarith [hρ.pos]
    _ ≤ infDist y (sg F e k) := this
    _ ≤ dist y (pt F e k c) := infDist_le_dist_of_mem (pt_mem_sg e k hc)
    _ = _ := dist_comm _ _

/-- Points of an S-piece are `ρ`-far from every arc vertex that is not a vertex image. -/
lemma S_far {e : G.edgeFinset} {k : ℕ} (hk : k < n F e) {c : ℝ}
    (hc : c ∈ Icc (ca F ρ e k) (cb F ρ e k)) {y : P2} (hy : y ∈ W F) (hyv : y ∉ range (vpt D)) :
    ρ ≤ dist (pt F e k c) y := by
  have ha := ca_mem hρ hk
  have hb := cb_mem hρ hk
  refine pt_far hρ hk ⟨by linarith [hc.1], by linarith [hc.2]⟩ hy ?_ ?_
  · rintro rfl
    have hk0 : k ≠ 0 := by rintro rfl; exact hyv ⟨_, (vx_zero e).symm⟩
    have : ca F ρ e k = ρ / ell F e k := if_neg hk0
    rw [← r_mul hρ hk]
    exact mul_le_mul_of_nonneg_right (this ▸ hc.1) (ell_pos hk).le
  · rintro rfl
    have hkn : k + 1 ≠ n F e := by intro h; rw [h] at hyv; exact hyv ⟨_, (vx_n e).symm⟩
    have : cb F ρ e k = 1 - ρ / ell F e k := if_neg hkn
    rw [← r_mul hρ hk]
    exact mul_le_mul_of_nonneg_right (by linarith [this ▸ hc.2]) (ell_pos hk).le

/-- The two ends of a chord are at distance `ρ` from the corner. -/
lemma chord_ends {e : G.edgeFinset} {k : ℕ} (hk : k + 1 < n F e) :
    dist (pos F ρ e (2 * k + 1)) (vx F e (k + 1)) = ρ ∧
      dist (pos F ρ e (2 * (k + 1))) (vx F e (k + 1)) = ρ := by
  rw [pos_odd, pos_even]
  have h1 : cb F ρ e k = 1 - ρ / ell F e k := if_neg (by omega)
  have h2 : ca F ρ e (k + 1) = ρ / ell F e (k + 1) := if_neg (by omega)
  rw [h1, h2, dist_pt_right e k (by linarith [r_pos hρ (k := k) (e := e) (by omega)]),
    dist_pt_left e (k + 1) (r_pos hρ hk).le, sub_sub_cancel, r_mul hρ (by omega), r_mul hρ hk]
  exact ⟨rfl, rfl⟩

lemma cut_ne_W_odd {e : G.edgeFinset} {k : ℕ} (hk : k + 1 < n F e) {y : P2} (hy : y ∈ W F) :
    pos F ρ e (2 * k + 1) ≠ y := by
  rw [pos_odd]
  have h1 : cb F ρ e k = 1 - ρ / ell F e k := if_neg (by omega)
  rw [h1]
  exact pt_ne_W (by omega) ⟨by linarith [r_le hρ (k := k) (e := e) (by omega)],
    by linarith [r_pos hρ (k := k) (e := e) (by omega)]⟩ hy

lemma cut_ne_W_even {e : G.edgeFinset} {k : ℕ} (hk : k < n F e) (hk0 : 0 < k) {y : P2}
    (hy : y ∈ W F) : pos F ρ e (2 * k) ≠ y := by
  rw [pos_even]
  have h1 : ca F ρ e k = ρ / ell F e k := if_neg (by omega)
  rw [h1]
  exact pt_ne_W hk ⟨r_pos hρ hk, by linarith [r_le hρ hk]⟩ hy

lemma chord_ne {e : G.edgeFinset} {k : ℕ} (hk : k + 1 < n F e) :
    pos F ρ e (2 * k + 1) ≠ pos F ρ e (2 * (k + 1)) := by
  intro h
  have hm1 : pos F ρ e (2 * k + 1) ∈ sg F e k := by
    rw [pos_odd]; have := cb_mem hρ (e := e) (k := k) (by omega)
    exact pt_mem_sg e k ⟨by linarith, this.2⟩
  have hm2 : pos F ρ e (2 * k + 1) ∈ sg F e (k + 1) := by
    rw [h, pos_even]; have := ca_mem hρ hk
    exact pt_mem_sg e (k + 1) ⟨this.1, by linarith⟩
  have := (seg_inter_mem (by omega) hk (by simp) hm1 hm2).1
  exact cut_ne_W_odd hρ hk (mem_W this) rfl

lemma chord_sub_ball {e : G.edgeFinset} {k : ℕ} (hk : k + 1 < n F e) :
    segment ℝ (pos F ρ e (2 * k + 1)) (pos F ρ e (2 * (k + 1))) ⊆ closedBall (vx F e (k + 1)) ρ ∧
      openSegment ℝ (pos F ρ e (2 * k + 1)) (pos F ρ e (2 * (k + 1))) ⊆ ball (vx F e (k + 1)) ρ := by
  obtain ⟨h1, h2⟩ := chord_ends hρ hk
  have m1 : pos F ρ e (2 * k + 1) ∈ closedBall (vx F e (k + 1)) ρ := mem_closedBall.mpr h1.le
  have m2 : pos F ρ e (2 * (k + 1)) ∈ closedBall (vx F e (k + 1)) ρ := mem_closedBall.mpr h2.le
  refine ⟨(convex_closedBall _ _).segment_subset m1 m2, ?_⟩
  have := (strictConvex_closedBall ℝ (vx F e (k + 1)) ρ).openSegment_subset m1 m2 (chord_ne hρ hk)
  rwa [interior_closedBall _ hρ.pos.ne'] at this

lemma odd_mem_sg {e : G.edgeFinset} {k : ℕ} (hk : k < n F e) : pos F ρ e (2 * k + 1) ∈ sg F e k := by
  rw [pos_odd]; have := cb_mem hρ hk
  exact pt_mem_sg e k ⟨by linarith, this.2⟩

lemma even_mem_sg {e : G.edgeFinset} {k : ℕ} (hk : k < n F e) : pos F ρ e (2 * k) ∈ sg F e k := by
  rw [pos_even]; have := ca_mem hρ hk
  exact pt_mem_sg e k ⟨this.1, by linarith⟩

lemma cut_ne_cross {e f : G.edgeFinset} {k l : ℕ} (hef : e ≠ f) (hk : k < n F e) (hl : l < n F f)
    {p : P2} (hp : p ∈ sg F e k) (hq : p ∈ sg F f l) : p ∈ W F :=
  mem_W (seg_inter_mem hk hl (fun h => hef (congrArg Prod.fst h)) hp hq).1

end Good

/-- The closed piece `(e, i)`. -/
def cr (F : PolyFamily D) (ρ : ℝ) (e : G.edgeFinset) (i : ℕ) : Set P2 :=
  segment ℝ (pos F ρ e i) (pos F ρ e (i + 1))
/-- The open piece `(e, i)`. -/
def ri (F : PolyFamily D) (ρ : ℝ) (e : G.edgeFinset) (i : ℕ) : Set P2 :=
  openSegment ℝ (pos F ρ e i) (pos F ρ e (i + 1))

lemma seg_line {x y p q : P2} (hp : p ∈ segment ℝ x y) (hq : q ∈ segment ℝ x y) (hpq : p ≠ q) :
    x ∈ line[ℝ, p, q] ∧ y ∈ line[ℝ, p, q] := by
  have hl : ∀ z ∈ segment ℝ x y, z ∈ line[ℝ, x, y] := by
    intro z hz
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨t, -, rfl⟩ := hz
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  have hc := collinear_insert_insert_of_mem_affineSpan_pair (hl p hp) (hl q hq)
  exact ⟨hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hpq,
    hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hpq⟩

/-- Two chords of a circle sharing two points share their endpoints. -/
lemma chords_meet {c b a b' a' : P2} {r : ℝ} (hb : dist b c = r) (ha : dist a c = r)
    (hb' : dist b' c = r) (hba : b ≠ a) (hbb' : b ≠ b') (hab' : a ≠ b')
    {p q : P2} (hp : p ∈ segment ℝ b a) (hq : q ∈ segment ℝ b a) (hp' : p ∈ segment ℝ b' a')
    (hq' : q ∈ segment ℝ b' a') : p = q := by
  by_contra hpq
  obtain ⟨h1, h2⟩ := seg_line hp hq hpq
  obtain ⟨h3, -⟩ := seg_line hp' hq' hpq
  have hcol : Collinear ℝ ({b, a, b'} : Set P2) := collinear_triple_of_mem_affineSpan_pair h1 h2 h3
  have hcs : EuclideanGeometry.Cospherical ({b, a, b'} : Set P2) := by
    refine ⟨c, r, ?_⟩
    intro z hz
    rcases hz with rfl | rfl | rfl
    · exact hb
    · exact ha
    · exact hb'
  exact (affineIndependent_iff_not_collinear_set.mp
    (hcs.affineIndependent_of_ne hba hbb' hab')) hcol

section Core

variable (hρ : Good F ρ)
include hρ

lemma piece_cases {e : G.edgeFinset} {i : ℕ} (hi : i + 1 < 2 * n F e) :
    (∃ k, i = 2 * k ∧ k < n F e) ∨ (∃ k, i = 2 * k + 1 ∧ k + 1 < n F e) := by
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · exact Or.inl ⟨k, rfl, by omega⟩
  · exact Or.inr ⟨k, rfl, by omega⟩

lemma S_desc {e : G.edgeFinset} {k : ℕ} (hk : k < n F e) :
    cr F ρ e (2 * k) = pt F e k '' Icc (ca F ρ e k) (cb F ρ e k) ∧
      ri F ρ e (2 * k) = pt F e k '' Ioo (ca F ρ e k) (cb F ρ e k) := by
  have ha := ca_mem hρ hk
  have hb := cb_mem hρ hk
  unfold cr ri
  rw [pos_even, pos_odd]
  exact ⟨seg_pt e k (by linarith), oseg_pt e k (by linarith)⟩

/-- Open pieces meet only for chords of two different arcs at a common corner. -/
lemma ri_disj {e f : G.edgeFinset} {i j : ℕ} (hi : i + 1 < 2 * n F e) (hj : j + 1 < 2 * n F f)
    (hne : (e, i) ≠ (f, j)) {p : P2} (hp1 : p ∈ ri F ρ e i) (hp2 : p ∈ ri F ρ f j) :
    ∃ k l, i = 2 * k + 1 ∧ j = 2 * l + 1 ∧ k + 1 < n F e ∧ l + 1 < n F f ∧ e ≠ f ∧
      vx F e (k + 1) = vx F f (l + 1) := by
  -- an S-piece and a chord never meet in their interiors
  have SC : ∀ {e f : G.edgeFinset} {k l : ℕ}, k < n F e → l + 1 < n F f →
      p ∈ ri F ρ e (2 * k) → p ∉ ri F ρ f (2 * l + 1) := by
    intro e f k l hk hl h1 h2
    rw [(S_desc hρ hk).2] at h1
    obtain ⟨c, hc, rfl⟩ := h1
    have hball := (chord_sub_ball hρ hl).2 h2
    have := S_far hρ hk ⟨hc.1.le, hc.2.le⟩ (mem_W (vx_mem (by omega))) (vx_inner (by omega) hl)
    rw [mem_ball] at hball
    linarith
  rcases piece_cases hρ hi with ⟨k, rfl, hk⟩ | ⟨k, rfl, hk⟩ <;>
    rcases piece_cases hρ hj with ⟨l, rfl, hl⟩ | ⟨l, rfl, hl⟩
  · exfalso
    have hkl : (e, k) ≠ (f, l) := fun h => hne (by simp_all)
    have hp1' := hp1
    rw [(S_desc hρ hk).2] at hp1'
    obtain ⟨c, hc, hpc⟩ := hp1'
    have ha := ca_mem hρ hk
    have hb := cb_mem hρ hk
    have m1 : p ∈ sg F e k := hpc ▸ pt_mem_sg e k ⟨by linarith [hc.1], by linarith [hc.2]⟩
    rw [(S_desc hρ hl).2] at hp2
    obtain ⟨c', hc', hpc'⟩ := hp2
    have ha' := ca_mem hρ hl
    have hb' := cb_mem hρ hl
    have m2 : p ∈ sg F f l := hpc' ▸ pt_mem_sg f l ⟨by linarith [hc'.1], by linarith [hc'.2]⟩
    have hW := mem_W (seg_inter_mem hk hl hkl m1 m2).1
    exact pt_ne_W hk ⟨by linarith [hc.1], by linarith [hc.2]⟩ hW hpc
  · exact absurd hp2 (SC hk hl hp1)
  · exact absurd hp1 (SC hl hk hp2)
  · refine ⟨k, l, rfl, rfl, hk, hl, ?_, ?_⟩
    · rintro rfl
      by_cases hx : vx F e (k + 1) = vx F e (l + 1)
      · have := vx_inj (by omega) (by omega) hx
        exact hne (by rw [show k = l by omega])
      · have h1 := (chord_sub_ball hρ hk).2 hp1
        have h2 := (chord_sub_ball hρ hl).2 hp2
        have := hρ.sep _ (mem_W (vx_mem (by omega))) _ (mem_W (vx_mem (by omega))) hx
        rw [mem_ball] at h1 h2
        linarith [dist_triangle_left (vx F e (k + 1)) (vx F e (l + 1)) p, hρ.pos]
    · by_contra hx
      have h1 := (chord_sub_ball hρ hk).2 hp1
      have h2 := (chord_sub_ball hρ hl).2 hp2
      have := hρ.sep _ (mem_W (vx_mem (by omega))) _ (mem_W (vx_mem (by omega))) hx
      rw [mem_ball] at h1 h2
      linarith [dist_triangle_left (vx F e (k + 1)) (vx F f (l + 1)) p, hρ.pos]

/-- Distinct closed pieces meet in at most one point. -/
lemma cr_sub {e f : G.edgeFinset} {i j : ℕ} (hi : i + 1 < 2 * n F e) (hj : j + 1 < 2 * n F f)
    (hne : (e, i) ≠ (f, j)) : (cr F ρ e i ∩ cr F ρ f j).Subsingleton := by
  -- an S-piece meets a chord in at most one point
  have SC : ∀ {e f : G.edgeFinset} {k l : ℕ}, k < n F e → l + 1 < n F f →
      (cr F ρ e (2 * k) ∩ cr F ρ f (2 * l + 1)).Subsingleton := by
    intro e f k l hk hl
    have key : ∀ p ∈ cr F ρ e (2 * k) ∩ cr F ρ f (2 * l + 1), ∃ c ∈ Icc (ca F ρ e k) (cb F ρ e k),
        p = pt F e k c ∧ dist p (vx F f (l + 1)) = ρ := by
      rintro p ⟨h1, h2⟩
      rw [(S_desc hρ hk).1] at h1
      obtain ⟨c, hc, rfl⟩ := h1
      have hball := (chord_sub_ball hρ hl).1 h2
      have := S_far hρ hk hc (mem_W (vx_mem (by omega))) (vx_inner (by omega) hl)
      rw [mem_closedBall] at hball
      exact ⟨c, hc, rfl, le_antisymm hball this⟩
    rintro p hp q hq
    obtain ⟨c, hc, rfl, hdc⟩ := key p hp
    obtain ⟨c', hc', rfl, hdc'⟩ := key q hq
    have ha := ca_mem hρ hk
    have hb := cb_mem hρ hk
    have hl0 := ell_pos (F := F) hk
    set x := vx F f (l + 1)
    by_cases e1 : x = vx F e k
    · rw [e1, dist_pt_left e k (by linarith [hc.1])] at hdc
      rw [e1, dist_pt_left e k (by linarith [hc'.1])] at hdc'
      have : c = c' := mul_right_cancel₀ hl0.ne' (hdc.trans hdc'.symm)
      rw [this]
    by_cases e2 : x = vx F e (k + 1)
    · rw [e2, dist_pt_right e k (by linarith [hc.2])] at hdc
      rw [e2, dist_pt_right e k (by linarith [hc'.2])] at hdc'
      have : 1 - c = 1 - c' := mul_right_cancel₀ hl0.ne' (hdc.trans hdc'.symm)
      rw [show c = c' by linarith]
    exfalso
    have hxW : x ∈ W F := mem_W (vx_mem (by omega))
    have := pt_far hρ hk (c := c) ⟨by linarith [hc.1], by linarith [hc.2]⟩ hxW
      (fun h => absurd h e1) (fun h => absurd h e2)
    have hfar := hρ.far x hxW e k hk (not_on_seg (vx_mem (by omega)) hk e1 e2)
    have := infDist_le_dist_of_mem (x := x)
      (pt_mem_sg e k ⟨by linarith [hc.1], by linarith [hc.2]⟩ : pt F e k c ∈ sg F e k)
    rw [dist_comm] at this
    linarith [hρ.pos]
  rcases piece_cases hρ hi with ⟨k, rfl, hk⟩ | ⟨k, rfl, hk⟩ <;>
    rcases piece_cases hρ hj with ⟨l, rfl, hl⟩ | ⟨l, rfl, hl⟩
  · have hkl : (e, k) ≠ (f, l) := fun h => hne (by simp_all)
    refine (seg_inter_sub hk hl hkl).anti ?_
    rintro p ⟨h1, h2⟩
    have ha := ca_mem hρ hk
    have hb := cb_mem hρ hk
    have ha' := ca_mem hρ hl
    have hb' := cb_mem hρ hl
    rw [(S_desc hρ hk).1] at h1
    rw [(S_desc hρ hl).1] at h2
    obtain ⟨c, hc, rfl⟩ := h1
    obtain ⟨c', hc', hcc⟩ := h2
    exact ⟨pt_mem_sg e k ⟨by linarith [hc.1], by linarith [hc.2]⟩,
      hcc ▸ pt_mem_sg f l ⟨by linarith [hc'.1], by linarith [hc'.2]⟩⟩
  · exact SC hk hl
  · rw [Set.inter_comm]; exact SC hl hk
  · rintro p ⟨hp1, hp2⟩ q ⟨hq1, hq2⟩
    have b1 := (chord_sub_ball hρ hk).1 hp1
    have b2 := (chord_sub_ball hρ hl).1 hp2
    by_cases hx : vx F e (k + 1) = vx F f (l + 1)
    swap
    · exfalso
      have := hρ.sep _ (mem_W (vx_mem (by omega))) _ (mem_W (vx_mem (by omega))) hx
      rw [mem_closedBall] at b1 b2
      linarith [dist_triangle_left (vx F e (k + 1)) (vx F f (l + 1)) p, hρ.pos]
    have hef : e ≠ f := by
      rintro rfl
      have := vx_inj (by omega) (by omega) hx
      exact hne (by rw [show k = l by omega])
    obtain ⟨d1, d2⟩ := chord_ends hρ hk
    obtain ⟨d3, -⟩ := chord_ends hρ hl
    rw [hx] at d1 d2
    have hS1 := odd_mem_sg hρ (e := e) (k := k) (by omega)
    have hS2 := even_mem_sg hρ (e := e) (k := k + 1) hk
    have hS3 := odd_mem_sg hρ (e := f) (k := l) (by omega)
    refine chords_meet d1 d2 d3 (chord_ne hρ hk) ?_ ?_ hp1 hq1 hp2 hq2
    · intro h
      have := cut_ne_cross hρ hef (by omega) (by omega) hS1 (h ▸ hS3)
      exact cut_ne_W_odd hρ hk this rfl
    · intro h
      have := cut_ne_cross hρ hef hk (by omega) hS2 (h ▸ hS3)
      exact cut_ne_W_even hρ hk (by omega) this rfl

end Core

end PF

end OMA.AlbertsonFoundations

