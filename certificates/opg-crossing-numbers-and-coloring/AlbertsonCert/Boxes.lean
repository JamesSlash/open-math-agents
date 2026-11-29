/-
Boxes, the certificate tree, the side conditions ("guards") of Sadhu's bounded-range
certificate, and the soundness of the per-leaf checker.

Transcribed from A. Sadhu, "A Proof of Albertson's Conjecture" (arXiv:2609.01682v3,
Section 5.2 and Appendix A) and `verify.py` / `sampling.py` (Zenodo record 23304827).
-/
import AlbertsonCert.Formulas

namespace AlbertsonCert

/-- A closed box in `(ρ, β, x)`-space. -/
structure Box where
  r : Ival
  b : Ival
  x : Ival
deriving DecidableEq, Repr

/-- Real membership in a box. -/
def Box.Mem (B : Box) (ρ β x : ℝ) : Prop := B.r.Mem ρ ∧ B.b.Mem β ∧ B.x.Mem x

/-- Witness kind: `F` = ordinary sample, `C` = maximum-clique sample. -/
inductive Kind | F | C
deriving DecidableEq, Repr

/-- A certificate witness: kind, sample sizes `(p, q)` (`(s, 0)` for `F`, `(u, v)` for `C`)
and the edge primitive used. -/
structure Witness where
  kind : Kind
  p : ℕ
  q : ℕ
  tag : Tag
deriving DecidableEq, Repr

/-- The certificate: a binary bisection tree (axis 0 = ρ, 1 = β, 2 = x). -/
inductive CTree
  | leaf (w : Witness)
  | split (axis : ℕ) (lo hi : CTree)
deriving Repr

/-- Lower (`up = false`) or upper (`up = true`) half of an interval. -/
def Ival.half (I : Ival) (up : Bool) : Ival := if up then I.upper else I.lower

/-- Lower/upper half of a box along an axis. -/
def Box.half (B : Box) (axis : ℕ) (up : Bool) : Box :=
  if axis = 0 then ⟨B.r.half up, B.b, B.x⟩
  else if axis = 1 then ⟨B.r, B.b.half up, B.x⟩
  else ⟨B.r, B.b, B.x.half up⟩

/-- The leaf boxes of a tree. -/
def leavesOf : Box → CTree → List (Box × Witness)
  | B, .leaf w => [(B, w)]
  | B, .split a lo hi => leavesOf (B.half a false) lo ++ leavesOf (B.half a true) hi

lemma Ival.mem_halves (I : Ival) (t : ℝ) (h : I.Mem t) : I.lower.Mem t ∨ I.upper.Mem t := by
  obtain ⟨h0, h1⟩ := h
  simp only [Ival.Mem, Ival.lo, Ival.hi, Ival.lower, Ival.upper] at *
  push_cast at *
  have e1 : (2 * (I.a : ℝ)) / (2 * I.D) = I.a / I.D := by
    rcases eq_or_ne (I.D : ℝ) 0 with hD | hD
    · simp [hD]
    · field_simp
  have e2 : (2 * (I.a : ℝ) + I.l + I.l) / (2 * I.D) = (I.a + I.l) / I.D := by
    rcases eq_or_ne (I.D : ℝ) 0 with hD | hD
    · simp [hD]
    · field_simp; ring
  rw [e1, e2]
  rcases le_total t ((2 * (I.a : ℝ) + I.l) / (2 * I.D)) with h | h
  · exact Or.inl ⟨h0, h⟩
  · exact Or.inr ⟨h, h1⟩

lemma Box.mem_halves (B : Box) (a : ℕ) (ρ β x : ℝ) (h : B.Mem ρ β x) :
    (B.half a false).Mem ρ β x ∨ (B.half a true).Mem ρ β x := by
  obtain ⟨hr, hb, hx⟩ := h
  by_cases h0 : a = 0
  · rcases Ival.mem_halves _ _ hr with h | h
    · exact Or.inl ⟨by simpa [Box.half, h0, Ival.half] using h, by simpa [Box.half, h0] using hb,
        by simpa [Box.half, h0] using hx⟩
    · exact Or.inr ⟨by simpa [Box.half, h0, Ival.half] using h, by simpa [Box.half, h0] using hb,
        by simpa [Box.half, h0] using hx⟩
  by_cases h1 : a = 1
  · rcases Ival.mem_halves _ _ hb with h | h
    · exact Or.inl ⟨by simpa [Box.half, h1] using hr, by simpa [Box.half, h1, Ival.half] using h,
        by simpa [Box.half, h1] using hx⟩
    · exact Or.inr ⟨by simpa [Box.half, h1] using hr, by simpa [Box.half, h1, Ival.half] using h,
        by simpa [Box.half, h1] using hx⟩
  · rcases Ival.mem_halves _ _ hx with h | h
    · exact Or.inl ⟨by simpa [Box.half, h0, h1] using hr, by simpa [Box.half, h0, h1] using hb,
        by simpa [Box.half, h0, h1, Ival.half] using h⟩
    · exact Or.inr ⟨by simpa [Box.half, h0, h1] using hr, by simpa [Box.half, h0, h1] using hb,
        by simpa [Box.half, h0, h1, Ival.half] using h⟩

/-- **Coverage**: the leaf boxes of any bisection tree cover the root box. -/
theorem leavesOf_cover (t : CTree) : ∀ (B : Box) (ρ β x : ℝ), B.Mem ρ β x →
    ∃ L ∈ leavesOf B t, L.1.Mem ρ β x := by
  induction t with
  | leaf w => intro B ρ β x h; exact ⟨(B, w), by simp [leavesOf], h⟩
  | split a lo hi ihlo ihhi =>
    intro B ρ β x h
    rcases Box.mem_halves B a ρ β x h with h' | h'
    · obtain ⟨L, hL, hm⟩ := ihlo _ ρ β x h'
      exact ⟨L, by simp [leavesOf, hL], hm⟩
    · obtain ⟨L, hL, hm⟩ := ihhi _ ρ β x h'
      exact ⟨L, by simp [leavesOf, hL], hm⟩

/-! ### Guards (exactly as in the paper's Appendix A / `sampling.py`) -/

/-- Availability of the edge primitive on the box (`edge_primitives`). -/
def primAvail (B : Box) : Tag → Prop
  | .Q3 => let d := 3 - B.r.hi - 2 * B.b.hi; 0 ≤ d ∨ -B.x.lo < d
  | .R => let d := 3 - B.r.lo - B.b.lo; d ≤ 0 ∨ d < B.x.lo
  | _ => True

instance (B : Box) (t : Tag) : Decidable (primAvail B t) := by
  cases t <;> unfold primAvail <;> infer_instance

/-- Sample-size and coefficient-sign guards (`legal`). -/
def legal (B : Box) (w : Witness) : Prop :=
  match w.kind with
  | .F => 4 ≤ w.p ∧ w.q = 0 ∧ (w.p : ℚ) * B.x.hi ≤ B.r.lo
  | .C =>
    let u : ℚ := w.p
    let v : ℚ := w.q
    let g0 := B.r.lo - B.b.hi
    4 ≤ w.p ∧ 4 ≤ w.q ∧ (max 7 v) * B.x.hi ≤ B.b.lo ∧ u * B.x.hi ≤ g0 ∧ 0 < B.b.lo ∧
      B.x.hi < g0 ∧
      0 ≤ (u + v - 1) * B.b.lo - v * B.r.hi + v * B.x.lo ∧
      0 ≤ 2 * v * B.r.lo - (u + 2 * v - 1) * B.b.hi - 2 * v * B.x.hi

instance (B : Box) (w : Witness) : Decidable (legal B w) := by
  unfold legal; split <;> infer_instance

/-- The index sets `{2,3,4}` that can occur on the box (`possible_modes`). -/
def modes (B : Box) (u v : ℕ) : List ℕ :=
  let uq : ℚ := u
  let vq : ℚ := v
  let cx := 2 * vq - uq
  let l2lo := (uq + vq - 3) * B.b.lo - (vq - 1) * B.r.hi + min (cx * B.x.lo) (cx * B.x.hi)
  let l2hi := (uq + vq - 3) * B.b.hi - (vq - 1) * B.r.lo + max (cx * B.x.lo) (cx * B.x.hi)
  let l3lo := (uq + vq - 3) * B.b.lo - vq * B.r.hi + 3 * vq * B.x.lo
  let l3hi := (uq + vq - 3) * B.b.hi - vq * B.r.lo + 3 * vq * B.x.hi
  if l2hi ≤ 0 then [2]
  else if 0 ≤ l3lo then [4]
  else (if l2lo < 0 then [2] else []) ++ [3] ++ (if 0 < l3hi then [4] else [])

/-- The real test(s) required at a point of a leaf. -/
def leafPos (kn kd : ℕ) (B : Box) (w : Witness) (ρ β x : ℝ) : Prop :=
  match w.kind with
  | .F => 0 < ordinaryPoly w.p (bkFloor kn kd w.p) (mu w.tag ρ β x) ρ x
  | .C => ∀ j ∈ modes B w.p w.q,
      0 < cliquePoly j w.p w.q (bkFloor kn kd (w.p + w.q)) (mu w.tag ρ β x) ρ β x

/-- The kernel-computable leaf checker. -/
def leafCheck (kn kd : ℕ) (L : Box × Witness) : Bool :=
  let B := L.1
  let w := L.2
  decide (primAvail B w.tag) && decide (legal B w) &&
  match w.kind with
  | .F => bernCheck B.r B.b B.x (ordinaryIP w.p (bkFloor kn kd w.p) (mu2 w.tag))
  | .C => (modes B w.p w.q).all fun j =>
      bernCheck B.r B.b B.x (cliqueIP j w.p w.q (bkFloor kn kd (w.p + w.q)) (mu2 w.tag))

/-- **Soundness of the leaf checker.** -/
theorem leafCheck_sound (kn kd : ℕ) (L : Box × Witness) (h : leafCheck kn kd L = true) :
    primAvail L.1 L.2.tag ∧ legal L.1 L.2 ∧
      ∀ ρ β x : ℝ, L.1.Mem ρ β x → leafPos kn kd L.1 L.2 ρ β x := by
  obtain ⟨B, w⟩ := L
  simp only [leafCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hp, hl⟩, hc⟩ := h
  refine ⟨hp, hl, fun ρ β x hm => ?_⟩
  obtain ⟨hr, hb, hx⟩ := hm
  unfold leafPos
  cases hk : w.kind with
  | F =>
    rw [hk] at hc
    have := bernCheck_sound _ _ _ _ hc ρ β x hr hb hx
    rw [eval_ordinaryIP, eval_mu2] at this
    simp only [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at this
    simp only
    linarith
  | C =>
    rw [hk] at hc
    simp only [List.all_eq_true] at hc
    intro j hj
    have := bernCheck_sound _ _ _ _ (hc j hj) ρ β x hr hb hx
    rw [eval_cliqueIP, eval_mu2] at this
    simp only [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at this
    linarith

/-! ### Pointwise index selection -/

/-- The paper's index rule at a point: index `2` when `U₂ ≤ 0`, index `4` when `U₃ ≥ 0`,
index `3` when `U₂ ≥ 0 ≥ U₃`, where `U₂ = (u+v-3)β - (v-1)ρ + (2v-u)x` and
`U₃ = (u+v-3)β - vρ + 3vx`. -/
def IndexRule (u v j : ℕ) (ρ β x : ℝ) : Prop :=
  let U2 := ((u : ℝ) + v - 3) * β - ((v : ℝ) - 1) * ρ + (2 * (v : ℝ) - u) * x
  let U3 := ((u : ℝ) + v - 3) * β - (v : ℝ) * ρ + 3 * (v : ℝ) * x
  (j = 2 ∧ U2 ≤ 0) ∨ (j = 3 ∧ 0 ≤ U2 ∧ U3 ≤ 0) ∨ (j = 4 ∧ 0 ≤ U3)

lemma min_le_mul (c a b t : ℝ) (ha : a ≤ t) (hb : t ≤ b) : min (c * a) (c * b) ≤ c * t := by
  rcases le_total 0 c with h | h
  · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left ha h)
  · exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hb h)

lemma mul_le_max (c a b t : ℝ) (ha : a ≤ t) (hb : t ≤ b) : c * t ≤ max (c * a) (c * b) := by
  rcases le_total 0 c with h | h
  · exact le_trans (mul_le_mul_of_nonneg_left hb h) (le_max_right _ _)
  · exact le_trans (mul_le_mul_of_nonpos_left ha h) (le_max_left _ _)

/-- Every point of a box admits a listed index satisfying the paper's index rule. -/
theorem exists_mode (B : Box) (u v : ℕ) (hu : 4 ≤ u) (hv : 4 ≤ v) (ρ β x : ℝ)
    (h : B.Mem ρ β x) : ∃ j ∈ modes B u v, IndexRule u v j ρ β x := by
  obtain ⟨⟨hr0, hr1⟩, ⟨hb0, hb1⟩, ⟨hx0, hx1⟩⟩ := h
  have hu' : (4 : ℝ) ≤ u := by exact_mod_cast hu
  have hv' : (4 : ℝ) ≤ v := by exact_mod_cast hv
  set U2 := ((u : ℝ) + v - 3) * β - ((v : ℝ) - 1) * ρ + (2 * (v : ℝ) - u) * x with hU2
  set U3 := ((u : ℝ) + v - 3) * β - (v : ℝ) * ρ + 3 * (v : ℝ) * x with hU3
  have huv : (0 : ℝ) ≤ u + v - 3 := by linarith
  set q2lo : ℚ := ((u : ℚ) + v - 3) * B.b.lo - ((v : ℚ) - 1) * B.r.hi +
      min ((2 * (v : ℚ) - u) * B.x.lo) ((2 * (v : ℚ) - u) * B.x.hi) with hq2lo
  set q2hi : ℚ := ((u : ℚ) + v - 3) * B.b.hi - ((v : ℚ) - 1) * B.r.lo +
      max ((2 * (v : ℚ) - u) * B.x.lo) ((2 * (v : ℚ) - u) * B.x.hi) with hq2hi
  set q3lo : ℚ := ((u : ℚ) + v - 3) * B.b.lo - (v : ℚ) * B.r.hi + 3 * (v : ℚ) * B.x.lo with hq3lo
  set q3hi : ℚ := ((u : ℚ) + v - 3) * B.b.hi - (v : ℚ) * B.r.lo + 3 * (v : ℚ) * B.x.hi with hq3hi
  have l2lo : (q2lo : ℝ) ≤ U2 := by
    rw [hq2lo]; push_cast
    have := min_le_mul (2 * (v : ℝ) - u) _ _ x hx0 hx1
    nlinarith [mul_le_mul_of_nonneg_left hb0 huv,
      mul_le_mul_of_nonneg_left hr1 (by linarith : (0:ℝ) ≤ v - 1)]
  have l2hi : U2 ≤ (q2hi : ℝ) := by
    rw [hq2hi]; push_cast
    have := mul_le_max (2 * (v : ℝ) - u) _ _ x hx0 hx1
    nlinarith [mul_le_mul_of_nonneg_left hb1 huv,
      mul_le_mul_of_nonneg_left hr0 (by linarith : (0:ℝ) ≤ v - 1)]
  have l3lo : (q3lo : ℝ) ≤ U3 := by
    rw [hq3lo]; push_cast
    nlinarith [mul_le_mul_of_nonneg_left hb0 huv,
      mul_le_mul_of_nonneg_left hr1 (by linarith : (0:ℝ) ≤ v),
      mul_le_mul_of_nonneg_left hx0 (by linarith : (0:ℝ) ≤ 3 * v)]
  have l3hi : U3 ≤ (q3hi : ℝ) := by
    rw [hq3hi]; push_cast
    nlinarith [mul_le_mul_of_nonneg_left hb1 huv,
      mul_le_mul_of_nonneg_left hr0 (by linarith : (0:ℝ) ≤ v),
      mul_le_mul_of_nonneg_left hx1 (by linarith : (0:ℝ) ≤ 3 * v)]
  have key : modes B u v = if q2hi ≤ 0 then [2] else if 0 ≤ q3lo then [4]
      else (if q2lo < 0 then [2] else []) ++ [3] ++ (if 0 < q3hi then [4] else []) := rfl
  rw [key]
  unfold IndexRule
  simp only
  rw [← hU2, ← hU3]
  by_cases c1 : q2hi ≤ 0
  · have : (q2hi : ℝ) ≤ 0 := by exact_mod_cast c1
    exact ⟨2, by simp [c1], Or.inl ⟨rfl, by linarith⟩⟩
  by_cases c2 : 0 ≤ q3lo
  · have : (0 : ℝ) ≤ q3lo := by exact_mod_cast c2
    exact ⟨4, by simp [c1, c2], Or.inr (Or.inr ⟨rfl, by linarith⟩)⟩
  rcases lt_or_ge U2 0 with a2 | a2
  · have c3 : q2lo < 0 := by
      have : (q2lo : ℝ) < 0 := by linarith
      exact_mod_cast this
    exact ⟨2, by simp [c1, c2, c3], Or.inl ⟨rfl, a2.le⟩⟩
  rcases le_or_gt U3 0 with a3 | a3
  · exact ⟨3, by simp [c1, c2], Or.inr (Or.inl ⟨rfl, a2, a3⟩)⟩
  · have c4 : 0 < q3hi := by
      have : (0 : ℝ) < q3hi := by linarith
      exact_mod_cast this
    exact ⟨4, by simp [c1, c2, c4], Or.inr (Or.inr ⟨rfl, a3.le⟩)⟩

end AlbertsonCert
