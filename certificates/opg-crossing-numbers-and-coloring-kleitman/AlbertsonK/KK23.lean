/-
# The K_{2,3} parity identity for polygonal arcs

Six polygonal arcs `p–x, p–y, p–z, q–x, q–y, q–z` (adjacent ones meeting only at their common
end) give two closed curves `A = p→y→q→x→p` and `B = p→y→q→z→p`.  Translating `B` by a small
generic `δ` and splitting the (even) crossing count of `A` and `B + δ` into blocks gives the
classical identity: the six crossing counts of vertex-disjoint pairs sum to
`1 + cyc_p + cyc_q (mod 2)`, where `cyc_w` is the cyclic order of the first directions at `w`.
-/
import AlbertsonK.KGen

open Set Filter Topology Schoenflies

noncomputable section

namespace AlbertsonK

/-! ### Reversal -/

lemma sl_snoc : ∀ (L : List Plane) (a u : Plane), sl (L ++ [a, u]) = sl (L ++ [a]) ++ [(a, u)]
  | [], a, u => rfl
  | [x], a, u => rfl
  | x :: y :: r, a, u => by
    simp only [List.cons_append, sl_cons_cons, List.cons_append]
    rw [← List.cons_append, ← List.cons_append, sl_snoc (y :: r) a u]
    simp

lemma sl_reverse : ∀ l : List Plane, sl l.reverse = ((sl l).map Prod.swap).reverse
  | [] => rfl
  | [_] => rfl
  | u :: v :: r => by
    have ih := sl_reverse (v :: r)
    have e : (u :: v :: r).reverse = r.reverse ++ [v, u] := by simp
    have e2 : (v :: r).reverse = r.reverse ++ [v] := by simp
    rw [e, sl_snoc, ← e2, ih]
    simp

lemma IX_rev_left (S T : List (Plane × Plane))
    (h : ∀ s ∈ S, ∀ t ∈ T, o s.1 s.2 t.1 ≠ 0 ∧ o s.1 s.2 t.2 ≠ 0) :
    IX ((S.map Prod.swap).reverse) T = IX S T := by
  unfold IX
  rw [List.map_reverse, List.sum_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun s hs => ?_
  simp only [Function.comp_apply]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  unfold xn
  rw [xc_comm, Prod.swap, ← xc_rev2 t s.1 s.2 (h s hs t ht).1 (h s hs t ht).2, xc_comm]

lemma IX_rev_right (S T : List (Plane × Plane))
    (h : ∀ s ∈ S, ∀ t ∈ T, o t.1 t.2 s.1 ≠ 0 ∧ o t.1 t.2 s.2 ≠ 0) :
    IX S ((T.map Prod.swap).reverse) = IX S T := by
  unfold IX
  congr 1
  refine List.map_congr_left fun s hs => ?_
  rw [List.map_reverse, List.sum_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun t ht => ?_
  simp only [Function.comp_apply, xn, Prod.swap]
  have := xc_rev2 s t.1 t.2 (h s hs t ht).1 (h s hs t ht).2
  simp only [Prod.mk.eta] at this
  simp only [← this]

lemma map_sh_rev (δ : Plane) (T : List (Plane × Plane)) :
    ((T.map Prod.swap).reverse).map (sh δ) = (((T.map (sh δ)).map Prod.swap).reverse) := by
  rw [List.map_reverse, List.map_map, List.map_map]; rfl

/-! ### Antipodal first directions -/

lemma anti {w a b : Plane} (ha : w ≠ a) (hb : w ≠ b)
    (hm : segment ℝ w a ∩ segment ℝ w b ⊆ {w}) (h : cr2 (a - w) (b - w) = 0) :
    ∀ v, cr2 (a - w) v ≠ 0 → cr2 (a - w) v * cr2 (b - w) v < 0 := by
  intro v hv
  have hu : a - w ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
  obtain ⟨μ, hμ⟩ := par_of_cr2 hu h
  have e : cr2 (b - w) v = μ * cr2 (a - w) v := by
    rw [hμ]; simp only [cr2, PiLp.smul_apply, smul_eq_mul]; ring
  rw [e]
  rcases lt_trichotomy μ 0 with h0 | h0 | h0
  · nlinarith [sq_pos_of_ne_zero hv]
  · exact absurd (by rw [h0, zero_smul, sub_eq_zero] at hμ; exact hμ.symm) hb
  · exfalso
    set t := min 1 μ
    have t0 : 0 < t := lt_min one_pos h0
    have t1 : t ≤ 1 := min_le_left _ _
    have t2 : t ≤ μ := min_le_right _ _
    have hx1 : w + t • (a - w) ∈ segment ℝ w a := by
      rw [segment_eq_image']; exact ⟨t, ⟨t0.le, t1⟩, rfl⟩
    have hx2 : w + t • (a - w) ∈ segment ℝ w b := by
      rw [segment_eq_image']
      refine ⟨t / μ, ⟨div_nonneg t0.le h0.le, (div_le_one h0).2 t2⟩, ?_⟩
      simp only; rw [hμ, smul_smul, div_mul_cancel₀ _ h0.ne']
    have := hm ⟨hx1, hx2⟩
    rw [Set.mem_singleton_iff, add_eq_left, smul_eq_zero] at this
    rcases this with h' | h'
    · exact t0.ne' h'
    · exact hu h'

lemma cr2_swap (a b : Plane) : cr2 b a = - cr2 a b := by unfold cr2; ring

lemma par_trans {a b c : Plane} (ha : a ≠ 0) (h1 : cr2 a b = 0) (h2 : cr2 a c = 0) : cr2 b c = 0 := by
  obtain ⟨μ, rfl⟩ := par_of_cr2 ha h1
  obtain ⟨ν, rfl⟩ := par_of_cr2 ha h2
  simp only [cr2, PiLp.smul_apply, smul_eq_mul]; ring

/-- The antipodality conditions of `locU` from pairwise antipodality. -/
lemma zconds {a b c d : Plane} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (had : cr2 a d ≠ 0) (hbd : cr2 b d ≠ 0) (hcd : cr2 c d ≠ 0)
    (Hab : cr2 a b = 0 → ∀ v, cr2 a v ≠ 0 → cr2 a v * cr2 b v < 0)
    (Hac : cr2 a c = 0 → ∀ v, cr2 a v ≠ 0 → cr2 a v * cr2 c v < 0)
    (Hbc : cr2 b c = 0 → ∀ v, cr2 b v ≠ 0 → cr2 b v * cr2 c v < 0) :
    (cr2 a b = 0 → cr2 a c * cr2 b c < 0 ∧ cr2 a d * cr2 b d < 0) ∧
    (cr2 a c = 0 → 0 < cr2 a b * cr2 b c ∧ cr2 a d * cr2 c d < 0) ∧
    (cr2 b c = 0 → cr2 a b * cr2 a c < 0 ∧ cr2 b d * cr2 c d < 0) := by
  have all3 : ¬ (cr2 a b = 0 ∧ cr2 a c = 0 ∧ cr2 b c = 0) := by
    rintro ⟨h1, h2, h3⟩
    have k1 := Hab h1 d had
    have k2 := Hac h2 d had
    have k3 := Hbc h3 d hbd
    nlinarith [mul_pos_of_neg_of_neg k1 k2, sq_pos_of_ne_zero had, sq_nonneg (cr2 a d)]
  have p1 : cr2 a b = 0 → cr2 a c = 0 → False := fun h1 h2 => all3 ⟨h1, h2, par_trans ha h1 h2⟩
  have p2 : cr2 a b = 0 → cr2 b c = 0 → False := fun h1 h3 =>
    all3 ⟨h1, par_trans hb (by rw [cr2_swap, h1, neg_zero]) h3, h3⟩
  have p3 : cr2 a c = 0 → cr2 b c = 0 → False := fun h2 h3 =>
    all3 ⟨par_trans hc (by rw [cr2_swap, h2, neg_zero]) (by rw [cr2_swap, h3, neg_zero]), h2, h3⟩
  refine ⟨fun h => ⟨Hab h c fun h' => p1 h h', Hab h d had⟩,
    fun h => ⟨?_, Hac h d had⟩, fun h => ⟨?_, Hbc h d hbd⟩⟩
  · have := Hac h b fun h' => p1 h' h
    rw [cr2_swap b c] at this; nlinarith
  · have := Hbc h a (by rw [cr2_swap]; exact neg_ne_zero.2 fun h' => p2 h' h)
    rw [cr2_swap a b, cr2_swap a c] at this; nlinarith

/-! ### Blocks for arcs -/

lemma start_notin {w a : Plane} {r : List Plane} (h : IsArcList (w :: a :: r)) : w ∉ poly (a :: r) :=
  fun hw => h.1 (Set.mem_singleton_iff.1 (h.2.1 ▸ ⟨left_mem_segment ℝ w a, hw⟩ :
    w ∈ ({a} : Set Plane)))

lemma poly_tail_sub (w a : Plane) (r : List Plane) : poly (a :: r) ⊆ poly (w :: a :: r) := by
  rw [poly_cons_cons]; exact subset_union_right

lemma seg_first_sub (w a : Plane) (r : List Plane) : segment ℝ w a ⊆ poly (w :: a :: r) := by
  rw [poly_cons_cons]; exact subset_union_left

/-- Two arcs from a common point meeting only there: the local block. -/
theorem blk_pair {w a b : Plane} {r1 r2 : List Plane} (h1 : IsArcList (w :: a :: r1))
    (h2 : IsArcList (w :: b :: r2)) (hm : poly (w :: a :: r1) ∩ poly (w :: b :: r2) = {w}) :
    ∀ᶠ δ in 𝓝 (0 : Plane), IX (sl (w :: a :: r1)) ((sl (w :: b :: r2)).map (sh δ)) =
      if locB (o w a b) (cr2 (a - w) δ) (cr2 (b - w) δ) then 1 else 0 := by
  have n1 := start_notin h1
  have n2 := start_notin h2
  have key : ∀ {X Y : Set Plane}, X ⊆ poly (w :: a :: r1) → Y ⊆ poly (w :: b :: r2) →
      (w ∉ X ∨ w ∉ Y) → Disjoint X Y := by
    intro X Y hX hY hw
    rw [Set.disjoint_left]
    intro x hx hy
    have : x ∈ ({w} : Set Plane) := hm ▸ ⟨hX hx, hY hy⟩
    rw [Set.mem_singleton_iff.1 this] at hx hy
    rcases hw with hw | hw
    · exact hw hx
    · exact hw hy
  rw [sl_cons_cons, sl_cons_cons]
  refine blk_loc (fun t ht => key (seg_first_sub w a r1)
      ((seg_sub_poly _ t ht).trans (poly_tail_sub w b r2)) (Or.inr fun hw => n2 (seg_sub_poly _ t ht hw)))
    (fun s hs => key ((seg_sub_poly _ s hs).trans (poly_tail_sub w a r1)) (seg_first_sub w b r2)
      (Or.inl fun hw => n1 (seg_sub_poly _ s hs hw)))
    (fun s hs t ht => key ((seg_sub_poly _ s hs).trans (poly_tail_sub w a r1))
      ((seg_sub_poly _ t ht).trans (poly_tail_sub w b r2)) (Or.inl fun hw => n1 (seg_sub_poly _ s hs hw)))

/-- Antipodality of first directions of two arcs meeting only at their start. -/
lemma anti_arcs {w a b : Plane} {r1 r2 : List Plane} (h1 : IsArcList (w :: a :: r1))
    (h2 : IsArcList (w :: b :: r2)) (hm : poly (w :: a :: r1) ∩ poly (w :: b :: r2) = {w}) :
    cr2 (a - w) (b - w) = 0 → ∀ v, cr2 (a - w) v ≠ 0 → cr2 (a - w) v * cr2 (b - w) v < 0 :=
  anti h1.1 h2.1 (fun x hx => hm ▸ ⟨seg_first_sub w a r1 hx.1, seg_first_sub w b r2 hx.2⟩)

/-! ### Bookkeeping -/

/-- Reversed segment list. -/
def R (S : List (Plane × Plane)) : List (Plane × Plane) := (S.map Prod.swap).reverse

lemma mem_R {S : List (Plane × Plane)} {s : Plane × Plane} : s ∈ R S ↔ s.swap ∈ S := by
  unfold R; rw [List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩; simpa using ht
  · intro h; exact ⟨s.swap, h, by simp⟩

lemma ND_mono {S S' T T' : List (Plane × Plane)} (hS : ∀ s ∈ S', s ∈ S) (hT : ∀ t ∈ T', t ∈ T)
    (h : ND S T) : ND S' T' := fun s hs t ht => h s (hS s hs) t (hT t ht)

lemma ND_RL {S T : List (Plane × Plane)} (h : ND (R S) T) : ND S T := by
  intro s hs t ht
  obtain ⟨h1, h2, h3, h4⟩ := h s.swap (mem_R.2 (by simpa using hs)) t ht
  simp only [Prod.fst_swap, Prod.snd_swap, o_swap s.1 s.2] at h1 h2 h3 h4
  exact ⟨neg_ne_zero.1 h1, neg_ne_zero.1 h2, h4, h3⟩

lemma ND_RR {S T : List (Plane × Plane)} (h : ND S (R T)) : ND S T := by
  intro s hs t ht
  obtain ⟨h1, h2, h3, h4⟩ := h s hs t.swap (mem_R.2 (by simpa using ht))
  simp only [Prod.fst_swap, Prod.snd_swap, o_swap t.1 t.2] at h1 h2 h3 h4
  exact ⟨h2, h1, neg_ne_zero.1 h3, neg_ne_zero.1 h4⟩

lemma R_map_sh (δ : Plane) (S : List (Plane × Plane)) : (R S).map (sh δ) = R (S.map (sh δ)) :=
  map_sh_rev δ S

lemma IX_RL {S T : List (Plane × Plane)} (h : ND S T) : IX (R S) T = IX S T :=
  IX_rev_left S T fun s hs t ht => ⟨(h s hs t ht).1, (h s hs t ht).2.1⟩

lemma IX_RR {S T : List (Plane × Plane)} (h : ND S T) : IX S (R T) = IX S T :=
  IX_rev_right S T fun s hs t ht => ⟨(h s hs t ht).2.2.1, (h s hs t ht).2.2.2⟩

lemma sl_rev (l : List Plane) : sl l.reverse = R (sl l) := sl_reverse l

lemma deg_sh (S : List (Plane × Plane)) (δ p : Plane) : deg (S.map (sh δ)) p = deg S (p - δ) := by
  unfold deg
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply, sh]
  have e : ∀ a : Plane, (a + δ = p) ↔ (a = p - δ) := fun a => by
    constructor
    · intro h; rw [← h]; abel
    · intro h; rw [h]; abel
  simp only [e]

lemma Cyc_sh {S : List (Plane × Plane)} (h : Cyc S) (δ : Plane) : Cyc (S.map (sh δ)) := fun p => by
  rw [deg_sh]; exact h _

lemma dl_snoc : ∀ (L : List Plane) (u y : Plane), dl (L ++ [u, y]) = y - u
  | [], u, y => rfl
  | a :: L, u, y => by
    have ih := dl_snoc L u y
    obtain ⟨b, c, r, e⟩ : ∃ b c r, L ++ [u, y] = b :: c :: r := by
      cases L with
      | nil => exact ⟨u, y, [], rfl⟩
      | cons b L =>
        cases L with
        | nil => exact ⟨b, u, [y], rfl⟩
        | cons c L => exact ⟨b, c, L ++ [u, y], rfl⟩
    rw [List.cons_append, e]; rw [e] at ih
    exact ih

lemma dl_of_rev {l : List Plane} {y u : Plane} {s : List Plane} (h : l.reverse = y :: u :: s) :
    dl l = y - u := by
  have : l = s.reverse ++ [u, y] := by
    rw [← List.reverse_reverse l, h]; simp
  rw [this, dl_snoc]

lemma o_eq_cr2 (w a b : Plane) : o w a b = cr2 (a - w) (b - w) := by
  simp only [o, cr2, PiLp.sub_apply]

lemma sg_neg {x : ℝ} (h : x ≠ 0) : sg (-x) = !sg x := by
  unfold sg
  rcases lt_or_gt_of_ne h with h' | h'
  · simp [h', lt_asymm h']
  · simp [h', lt_asymm h', neg_neg_iff_pos]

lemma cr2_neg_left (a δ : Plane) : cr2 (-a) δ = -cr2 a δ := cr2_neg a δ

/-- Bits in `ZMod 2`. -/
def bit (b : Bool) : ZMod 2 := ((if b then 1 else 0 : ℕ) : ZMod 2)

lemma bit_xor (a b : Bool) : bit a + bit b = bit (a ^^ b) := by
  cases a <;> cases b <;> decide

lemma cast_ite (b : Bool) : (((if b then 1 else 0 : ℕ) : ℕ) : ZMod 2) = bit b := rfl

lemma bit_eq (X : ZMod 2) (b : Bool) (h : X + bit b = 0) : X = bit b := by
  have : X = -bit b := eq_neg_of_add_eq_zero_left h
  rw [this]; cases b <;> decide

lemma fin16 (X : ZMod 2) (pxy pxz pyz qxy qxz qyz y12 y21 sp dp sq dq : Bool)
    (hy : (y12 ^^ y21 ^^ !dp ^^ !dq) = true)
    (h : X + bit (sp != dp) + bit y12 + bit pyz + bit y21 + bit (sq != dq) + bit qyz + bit qxy +
      bit qxz + bit pxy + bit pxz = 0) :
    X = 1 + bit (pxy ^^ pxz ^^ pyz ^^ sp) + bit (qxy ^^ qxz ^^ qyz ^^ sq) := by
  simp only [add_assoc, bit_xor] at h
  rw [bit_eq X _ h]
  have e : (1 : ZMod 2) = bit true := rfl
  rw [e, bit_xor, bit_xor]
  congr 1
  revert hy
  cases pxy <;> cases pxz <;> cases pyz <;> cases qxy <;> cases qxz <;> cases qyz <;> cases y12 <;>
    cases y21 <;> cases sp <;> cases dp <;> cases sq <;> cases dq <;> decide

/-! ### The theorem -/

/-- Crossing count of an arc against a translate of another. -/
def PX (δ : Plane) (e f : List Plane) : ℕ := IX (sl e) ((sl f).map (sh δ))

/-- Counterclockwise cyclic order of the first directions `a, b, c` at `w`. -/
def cyc3 (w a b c : Plane) : Bool :=
  cycB (cr2 (a - w) (b - w)) (cr2 (b - w) (c - w)) (cr2 (c - w) (a - w))

/-- Local identity at a vertex of the 2-side, in arc form. -/
lemma locU_arcs {w a b c δ : Plane} {r1 r2 r3 : List Plane} (h1 : IsArcList (w :: a :: r1))
    (h2 : IsArcList (w :: b :: r2)) (h3 : IsArcList (w :: c :: r3))
    (m12 : poly (w :: a :: r1) ∩ poly (w :: b :: r2) = {w})
    (m13 : poly (w :: a :: r1) ∩ poly (w :: c :: r3) = {w})
    (m23 : poly (w :: b :: r2) ∩ poly (w :: c :: r3) = {w})
    (hd1 : cr2 (a - w) δ ≠ 0) (hd2 : cr2 (b - w) δ ≠ 0) (hd3 : cr2 (c - w) δ ≠ 0) :
    (locB (o w a b) (cr2 (a - w) δ) (cr2 (b - w) δ) ^^ locB (o w a c) (cr2 (a - w) δ) (cr2 (c - w) δ) ^^
      locB (o w b c) (cr2 (b - w) δ) (cr2 (c - w) δ) ^^ sg (cr2 (b - w) δ)) = cyc3 w a b c := by
  have na : a - w ≠ 0 := sub_ne_zero.2 (Ne.symm h1.1)
  have nb : b - w ≠ 0 := sub_ne_zero.2 (Ne.symm h2.1)
  have nc : c - w ≠ 0 := sub_ne_zero.2 (Ne.symm h3.1)
  obtain ⟨z1, z2, z3⟩ := zconds na nb nc hd1 hd2 hd3 (anti_arcs h1 h2 m12) (anti_arcs h1 h3 m13)
    (anti_arcs h2 h3 m23)
  simp only [o_eq_cr2]
  rw [locU _ _ _ _ _ _ (by simp only [cr2]; ring) hd1 hd2 hd3 z1 z2 z3, cyc3, cr2_swap (a - w) (c - w)]

set_option maxHeartbeats 1000000 in
/-- **The K_{2,3} parity identity.** -/
theorem k23 {p q y x1 y1 z1 x2 y2 z2 u1 u2 x z : Plane} {rx ry rz sx sy sz ty1 ty2 : List Plane}
    (apx : IsArcList (p :: x1 :: rx)) (apy : IsArcList (p :: y1 :: ry))
    (apz : IsArcList (p :: z1 :: rz)) (aqx : IsArcList (q :: x2 :: sx))
    (aqy : IsArcList (q :: y2 :: sy)) (aqz : IsArcList (q :: z2 :: sz))
    (ey1 : (p :: y1 :: ry).reverse = y :: u1 :: ty1) (ey2 : (q :: y2 :: sy).reverse = y :: u2 :: ty2)
    (ay1 : IsArcList (y :: u1 :: ty1)) (ay2 : IsArcList (y :: u2 :: ty2))
    (lpx : (p :: x1 :: rx).getLast? = some x) (lpz : (p :: z1 :: rz).getLast? = some z)
    (lqx : (q :: x2 :: sx).getLast? = some x) (lqz : (q :: z2 :: sz).getLast? = some z)
    (mpxy : poly (p :: x1 :: rx) ∩ poly (p :: y1 :: ry) = {p})
    (mpxz : poly (p :: x1 :: rx) ∩ poly (p :: z1 :: rz) = {p})
    (mpyz : poly (p :: y1 :: ry) ∩ poly (p :: z1 :: rz) = {p})
    (mqxy : poly (q :: x2 :: sx) ∩ poly (q :: y2 :: sy) = {q})
    (mqxz : poly (q :: x2 :: sx) ∩ poly (q :: z2 :: sz) = {q})
    (mqyz : poly (q :: y2 :: sy) ∩ poly (q :: z2 :: sz) = {q})
    (my : poly (y :: u1 :: ty1) ∩ poly (y :: u2 :: ty2) = {y}) :
    ∀ᶠ δ in 𝓝 (0 : Plane),
      ND (sl (p :: y1 :: ry) ++ R (sl (q :: y2 :: sy)) ++ sl (q :: x2 :: sx) ++ R (sl (p :: x1 :: rx)))
        ((sl (p :: y1 :: ry)).map (sh δ) ++ R ((sl (q :: y2 :: sy)).map (sh δ)) ++
          (sl (q :: z2 :: sz)).map (sh δ) ++ R ((sl (p :: z1 :: rz)).map (sh δ))) →
      (∀ s ∈ sl (p :: x1 :: rx) ++ sl (p :: y1 :: ry) ++ sl (p :: z1 :: rz) ++ sl (q :: x2 :: sx) ++
        sl (q :: y2 :: sy) ++ sl (q :: z2 :: sz), cr2 (s.2 - s.1) δ ≠ 0) →
      ((PX δ (p :: y1 :: ry) (q :: z2 :: sz) + PX δ (q :: y2 :: sy) (p :: z1 :: rz) +
        PX δ (q :: x2 :: sx) (p :: y1 :: ry) + PX δ (q :: x2 :: sx) (p :: z1 :: rz) +
        PX δ (p :: x1 :: rx) (q :: y2 :: sy) + PX δ (p :: x1 :: rx) (q :: z2 :: sz) : ℕ) : ZMod 2) =
        1 + bit (cyc3 p x1 y1 z1) + bit (cyc3 q x2 y2 z2) := by
  set Lpx := p :: x1 :: rx
  set Lpy := p :: y1 :: ry
  set Lpz := p :: z1 :: rz
  set Lqx := q :: x2 :: sx
  set Lqy := q :: y2 :: sy
  set Lqz := q :: z2 :: sz
  have my' : poly (y :: u2 :: ty2) ∩ poly (y :: u1 :: ty1) = {y} := by rw [Set.inter_comm]; exact my
  filter_upwards [blk_shared ry p y1 apy, blk_shared sy q y2 aqy, blk_pair ay1 ay2 my,
    blk_pair ay2 ay1 my', blk_pair apy apz mpyz, blk_pair apx apy mpxy, blk_pair apx apz mpxz,
    blk_pair aqy aqz mqyz, blk_pair aqx aqy mqxy, blk_pair aqx aqz mqxz] with δ s1 s6 b2 b5 b4 b13 b16
      b7 b10 b11 hnd hcr
  set A := sl Lpy ++ R (sl Lqy) ++ sl Lqx ++ R (sl Lpx) with hA
  set B' := (sl Lpy).map (sh δ) ++ R ((sl Lqy).map (sh δ)) ++ (sl Lqz).map (sh δ) ++
    R ((sl Lpz).map (sh δ)) with hB'
  -- the segment conditions
  have cr : ∀ {L : List Plane}, (∀ s ∈ sl L, s ∈ sl Lpx ++ sl Lpy ++ sl Lpz ++ sl Lqx ++ sl Lqy ++ sl Lqz) →
      ∀ s ∈ sl L, cr2 (s.2 - s.1) δ ≠ 0 := fun h s hs => hcr s (h s hs)
  have crx := cr (L := Lpx) (fun s hs => by simp only [List.mem_append]; tauto)
  have cry := cr (L := Lpy) (fun s hs => by simp only [List.mem_append]; tauto)
  have crz := cr (L := Lpz) (fun s hs => by simp only [List.mem_append]; tauto)
  have crx' := cr (L := Lqx) (fun s hs => by simp only [List.mem_append]; tauto)
  have cry' := cr (L := Lqy) (fun s hs => by simp only [List.mem_append]; tauto)
  have crz' := cr (L := Lqz) (fun s hs => by simp only [List.mem_append]; tauto)
  have f1 : ∀ {a b : Plane} {r : List Plane}, (∀ s ∈ sl (a :: b :: r), cr2 (s.2 - s.1) δ ≠ 0) →
      cr2 (b - a) δ ≠ 0 := fun {a b r} h => h (a, b) (by simp)
  -- cyclicity
  have cycA : Cyc A := by
    have := cyc4 p y q x Lpy Lqy.reverse Lqx Lpx.reverse rfl
      (by rw [← List.head?_reverse, ey1]; rfl) (by rw [ey2]; rfl)
      (by rw [List.getLast?_reverse]; rfl) rfl lqx (by rw [List.head?_reverse]; exact lpx)
      (by rw [List.getLast?_reverse]; rfl)
    rwa [sl_rev, sl_rev] at this
  have cycB' : Cyc B' := by
    have := cyc4 p y q z Lpy Lqy.reverse Lqz Lpz.reverse rfl
      (by rw [← List.head?_reverse, ey1]; rfl) (by rw [ey2]; rfl)
      (by rw [List.getLast?_reverse]; rfl) rfl lqz (by rw [List.head?_reverse]; exact lpz)
      (by rw [List.getLast?_reverse]; rfl)
    rw [sl_rev, sl_rev] at this
    have h := Cyc_sh this δ
    simpa only [List.map_append, R_map_sh] using h
  have nondeg : ∀ {L : List Plane}, (∀ s ∈ sl L, cr2 (s.2 - s.1) δ ≠ 0) → ∀ s ∈ sl L, s.1 ≠ s.2 :=
    fun h s hs e => h s hs (by rw [e, sub_self]; simp [cr2])
  have hA1 : ∀ s ∈ A, s.1 ≠ s.2 := by
    intro s hs
    simp only [hA, List.mem_append, mem_R] at hs
    rcases hs with ((h | h) | h) | h
    · exact nondeg cry s h
    · exact fun e => nondeg cry' _ h e.symm
    · exact nondeg crx' s h
    · exact fun e => nondeg crx _ h e.symm
  have hB1 : ∀ t ∈ B', t.1 ≠ t.2 := by
    intro t ht
    simp only [hB', List.mem_append, mem_R, List.mem_map] at ht
    rcases ht with ((⟨s, h, rfl⟩ | ⟨s, h, e⟩) | ⟨s, h, rfl⟩) | ⟨s, h, e⟩
    · exact fun e => nondeg cry s h (add_right_cancel e)
    · intro e'; apply nondeg cry' s h; rw [← Prod.swap_swap t, ← e] at e'
      exact (add_right_cancel e').symm
    · exact fun e => nondeg crz' s h (add_right_cancel e)
    · intro e'; apply nondeg crz s h; rw [← Prod.swap_swap t, ← e] at e'
      exact (add_right_cancel e').symm
  have hev := even_IX cycA cycB' hnd hA1 hB1
  have nd : ∀ {S T : List (Plane × Plane)}, (∀ s ∈ S, s ∈ A) → (∀ t ∈ T, t ∈ B') → ND S T :=
    fun hS hT => ND_mono hS hT hnd
  have e2 : IX (sl Lpy) (R ((sl Lqy).map (sh δ))) =
      if locB (o y u1 u2) (cr2 (u1 - y) δ) (cr2 (u2 - y) δ) then 1 else 0 := by
    rw [← b2, ← ey1, ← ey2, sl_rev, sl_rev, R_map_sh, IX_RL (nd (fun s hs => by
      simp only [hA, List.mem_append]; tauto) (fun t ht => by simp only [hB', List.mem_append]; tauto))]
  have e4 : IX (sl Lpy) (R ((sl Lpz).map (sh δ))) =
      if locB (o p y1 z1) (cr2 (y1 - p) δ) (cr2 (z1 - p) δ) then 1 else 0 := by
    rw [IX_RR (ND_RR (nd (fun s hs => by simp only [hA, List.mem_append]; tauto)
      (fun t ht => by simp only [hB', List.mem_append]; tauto))), b4]
  have e5 : IX (R (sl Lqy)) ((sl Lpy).map (sh δ)) =
      if locB (o y u2 u1) (cr2 (u2 - y) δ) (cr2 (u1 - y) δ) then 1 else 0 := by
    rw [← b5, ← ey1, ← ey2, sl_rev, sl_rev, R_map_sh, IX_RR (nd (fun s hs => by
      simp only [hA, List.mem_append]; tauto) (fun t ht => by simp only [hB', List.mem_append]; tauto))]
  have e6 : IX (R (sl Lqy)) (R ((sl Lqy).map (sh δ))) = IX (sl Lqy) ((sl Lqy).map (sh δ)) := by
    have h0 := nd (S := R (sl Lqy)) (T := R ((sl Lqy).map (sh δ)))
      (fun s hs => by simp only [hA, List.mem_append]; tauto)
      (fun t ht => by simp only [hB', List.mem_append]; tauto)
    rw [IX_RL (ND_RL h0), IX_RR (ND_RR (ND_RL h0))]
  have e7 : IX (R (sl Lqy)) ((sl Lqz).map (sh δ)) =
      if locB (o q y2 z2) (cr2 (y2 - q) δ) (cr2 (z2 - q) δ) then 1 else 0 := by
    rw [IX_RL (ND_RL (nd (fun s hs => by simp only [hA, List.mem_append]; tauto)
      (fun t ht => by simp only [hB', List.mem_append]; tauto))), b7]
  have e8 : IX (R (sl Lqy)) (R ((sl Lpz).map (sh δ))) = PX δ Lqy Lpz := by
    have h0 := nd (S := R (sl Lqy)) (T := R ((sl Lpz).map (sh δ)))
      (fun s hs => by simp only [hA, List.mem_append]; tauto)
      (fun t ht => by simp only [hB', List.mem_append]; tauto)
    rw [IX_RL (ND_RL h0), IX_RR (ND_RR (ND_RL h0))]; rfl
  have e10 : IX (sl Lqx) (R ((sl Lqy).map (sh δ))) =
      if locB (o q x2 y2) (cr2 (x2 - q) δ) (cr2 (y2 - q) δ) then 1 else 0 := by
    rw [IX_RR (ND_RR (nd (fun s hs => by simp only [hA, List.mem_append]; tauto)
      (fun t ht => by simp only [hB', List.mem_append]; tauto))), b10]
  have e12 : IX (sl Lqx) (R ((sl Lpz).map (sh δ))) = PX δ Lqx Lpz := by
    rw [IX_RR (ND_RR (nd (fun s hs => by simp only [hA, List.mem_append]; tauto)
      (fun t ht => by simp only [hB', List.mem_append]; tauto)))]; rfl
  have e13 : IX (R (sl Lpx)) ((sl Lpy).map (sh δ)) =
      if locB (o p x1 y1) (cr2 (x1 - p) δ) (cr2 (y1 - p) δ) then 1 else 0 := by
    rw [IX_RL (ND_RL (nd (fun s hs => by simp only [hA, List.mem_append]; tauto)
      (fun t ht => by simp only [hB', List.mem_append]; tauto))), b13]
  have e14 : IX (R (sl Lpx)) (R ((sl Lqy).map (sh δ))) = PX δ Lpx Lqy := by
    have h0 := nd (S := R (sl Lpx)) (T := R ((sl Lqy).map (sh δ)))
      (fun s hs => by simp only [hA, List.mem_append]; tauto)
      (fun t ht => by simp only [hB', List.mem_append]; tauto)
    rw [IX_RL (ND_RL h0), IX_RR (ND_RR (ND_RL h0))]; rfl
  have e15 : IX (R (sl Lpx)) ((sl Lqz).map (sh δ)) = PX δ Lpx Lqz := by
    rw [IX_RL (ND_RL (nd (fun s hs => by simp only [hA, List.mem_append]; tauto)
      (fun t ht => by simp only [hB', List.mem_append]; tauto)))]; rfl
  have e16 : IX (R (sl Lpx)) (R ((sl Lpz).map (sh δ))) =
      if locB (o p x1 z1) (cr2 (x1 - p) δ) (cr2 (z1 - p) δ) then 1 else 0 := by
    have h0 := nd (S := R (sl Lpx)) (T := R ((sl Lpz).map (sh δ)))
      (fun s hs => by simp only [hA, List.mem_append]; tauto)
      (fun t ht => by simp only [hB', List.mem_append]; tauto)
    rw [IX_RL (ND_RL h0), IX_RR (ND_RR (ND_RL h0)), b16]
  have e3 : IX (sl Lpy) ((sl Lqz).map (sh δ)) = PX δ Lpy Lqz := rfl
  have e9 : IX (sl Lqx) ((sl Lpy).map (sh δ)) = PX δ Lqx Lpy := rfl
  simp only [hA, hB', IX_append_left, IX_append_right, Nat.cast_add] at hev
  rw [e2, e3, e4, e5, e6, e7, e8, e9, e10, b11, e12, e13, e14, e15, e16, s1 cry, s6 cry'] at hev
  have hb : ∀ b : Bool, ((if b = true then 1 else 0 : ℕ) : ZMod 2) = bit b := fun _ => rfl
  simp only [hb] at hev
  -- the vertex `y`
  have my1 : (u1, y) ∈ sl Lpy := by
    have : (y, u1) ∈ sl Lpy.reverse := by rw [ey1]; simp
    rw [sl_rev, mem_R] at this; simpa using this
  have my2 : (u2, y) ∈ sl Lqy := by
    have : (y, u2) ∈ sl Lqy.reverse := by rw [ey2]; simp
    rw [sl_rev, mem_R] at this; simpa using this
  have d1 : cr2 (dl Lpy) δ ≠ 0 := by rw [dl_of_rev ey1]; exact cry _ my1
  have d2 : cr2 (dl Lqy) δ ≠ 0 := by rw [dl_of_rev ey2]; exact cry' _ my2
  have v1 : cr2 (u1 - y) δ = - cr2 (dl Lpy) δ := by rw [dl_of_rev ey1, ← cr2_neg, neg_sub]
  have v2 : cr2 (u2 - y) δ = - cr2 (dl Lqy) δ := by rw [dl_of_rev ey2, ← cr2_neg, neg_sub]
  have hy := locY (cr2 (u1 - y) (u2 - y)) (cr2 (u1 - y) δ) (cr2 (u2 - y) δ)
    (by rw [v1]; exact neg_ne_zero.2 d1) (by rw [v2]; exact neg_ne_zero.2 d2)
    (fun h => anti_arcs ay1 ay2 my h δ (by rw [v1]; exact neg_ne_zero.2 d1))
  rw [v1, v2, sg_neg d1, sg_neg d2, ← v1, ← v2, ← cr2_swap, ← o_eq_cr2, ← o_eq_cr2] at hy
  have hfin := fin16 (((PX δ Lpy Lqz : ℕ) : ZMod 2) + (PX δ Lqy Lpz : ℕ) + (PX δ Lqx Lpy : ℕ) +
      (PX δ Lqx Lpz : ℕ) + (PX δ Lpx Lqy : ℕ) + (PX δ Lpx Lqz : ℕ))
    (locB (o p x1 y1) (cr2 (x1 - p) δ) (cr2 (y1 - p) δ)) (locB (o p x1 z1) (cr2 (x1 - p) δ) (cr2 (z1 - p) δ))
    (locB (o p y1 z1) (cr2 (y1 - p) δ) (cr2 (z1 - p) δ))
    (locB (o q x2 y2) (cr2 (x2 - q) δ) (cr2 (y2 - q) δ)) (locB (o q x2 z2) (cr2 (x2 - q) δ) (cr2 (z2 - q) δ))
    (locB (o q y2 z2) (cr2 (y2 - q) δ) (cr2 (z2 - q) δ))
    (locB (o y u1 u2) (cr2 (u1 - y) δ) (cr2 (u2 - y) δ)) (locB (o y u2 u1) (cr2 (u2 - y) δ) (cr2 (u1 - y) δ))
    (sg (cr2 (y1 - p) δ)) (sg (cr2 (dl Lpy) δ)) (sg (cr2 (y2 - q) δ)) (sg (cr2 (dl Lqy) δ))
    hy (by linear_combination hev)
  push_cast
  rw [hfin, locU_arcs apx apy apz mpxy mpxz mpyz (f1 crx) (f1 cry) (f1 crz),
    locU_arcs aqx aqy aqz mqxy mqxz mqyz (f1 crx') (f1 cry') (f1 crz')]


end AlbertsonK
#print axioms AlbertsonK.k23
