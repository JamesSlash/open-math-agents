/-
# Segment lists of polygonal arcs and the blocks of a translated crossing count
-/
import AlbertsonK.KSign
import Schoenflies.PolyPath
import Schoenflies.Graph.Redrawing

open Set Filter Topology Schoenflies

noncomputable section

namespace AlbertsonK

/-! ### Segment lists -/

/-- The consecutive segments of a vertex list. -/
def sl : List Plane → List (Plane × Plane)
  | u :: v :: rest => (u, v) :: sl (v :: rest)
  | _ => []

@[simp] lemma sl_cons_cons (u v : Plane) (rest : List Plane) :
    sl (u :: v :: rest) = (u, v) :: sl (v :: rest) := rfl
@[simp] lemma sl_single (u : Plane) : sl [u] = [] := rfl
@[simp] lemma sl_nil : sl [] = [] := rfl

lemma seg_sub_poly : ∀ (l : List Plane), ∀ s ∈ sl l, segment ℝ s.1 s.2 ⊆ poly l
  | [], s, h => by simp at h
  | [_], s, h => by simp at h
  | u :: v :: rest, s, h => by
    rw [sl_cons_cons, List.mem_cons] at h
    rw [poly_cons_cons]
    rcases h with rfl | h
    · exact subset_union_left
    · exact (seg_sub_poly (v :: rest) s h).trans subset_union_right

/-- Mod-2 degree of the segment list of a path: its two ends. -/
lemma deg_sl : ∀ (u : Plane) (rest : List Plane) (p : Plane),
    ((deg (sl (u :: rest)) p : ℕ) : ZMod 2) =
      ((if u = p then 1 else 0 : ℕ) : ZMod 2) + ((if (u :: rest).getLast (by simp) = p then 1 else 0 : ℕ) : ZMod 2)
  | u, [], p => by
    simp only [sl_single, deg, List.map_nil, List.sum_nil, Nat.cast_zero, List.getLast_singleton]
    by_cases h : u = p <;> simp only [h, if_true, if_false] <;> decide
  | u, v :: rest, p => by
    have ih := deg_sl v rest p
    simp only [sl_cons_cons, deg, List.map_cons, List.sum_cons] at ih ⊢
    rw [Nat.cast_add, ih, List.getLast_cons_cons, Nat.cast_add]
    have k : ∀ x y z : ZMod 2, x + y + (y + z) = x + z := by decide
    exact k _ _ _

lemma deg_append (S T : List (Plane × Plane)) (p : Plane) : deg (S ++ T) p = deg S p + deg T p := by
  simp [deg, List.map_append, List.sum_append]

/-- Four paths closing up form a 1-cycle. -/
lemma cyc4 (a b c d : Plane) (l1 l2 l3 l4 : List Plane)
    (h1 : l1.head? = some a) (h1' : l1.getLast? = some b)
    (h2 : l2.head? = some b) (h2' : l2.getLast? = some c)
    (h3 : l3.head? = some c) (h3' : l3.getLast? = some d)
    (h4 : l4.head? = some d) (h4' : l4.getLast? = some a) :
    Cyc (sl l1 ++ sl l2 ++ sl l3 ++ sl l4) := by
  have key : ∀ (l : List Plane) (x y : Plane), l.head? = some x → l.getLast? = some y → ∀ p,
      ((deg (sl l) p : ℕ) : ZMod 2) = ((if x = p then 1 else 0 : ℕ) : ZMod 2) +
        ((if y = p then 1 else 0 : ℕ) : ZMod 2) := by
    intro l x y hx hy p
    obtain ⟨u, rest, rfl⟩ : ∃ u rest, l = u :: rest := by
      cases l with
      | nil => simp at hx
      | cons u rest => exact ⟨u, rest, rfl⟩
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    rw [deg_sl]
    rw [List.getLast?_eq_getLast (by simp), Option.some.injEq] at hy
    rw [hy]
  intro p
  simp only [deg_append, Nat.cast_add]
  rw [key l1 a b h1 h1' p, key l2 b c h2 h2' p, key l3 c d h3 h3' p, key l4 d a h4 h4' p]
  have k : ∀ x y z w : ZMod 2, x + y + (y + z) + (z + w) + (w + x) = 0 := by decide
  exact k _ _ _ _


/-! ### Algebra of `IX` -/

lemma o_self1 (x y : Plane) : o x y x = 0 := by unfold o; ring
lemma o_self2 (x y : Plane) : o x y y = 0 := by unfold o; ring

lemma IX_append_left (S1 S2 T : List (Plane × Plane)) : IX (S1 ++ S2) T = IX S1 T + IX S2 T := by
  simp [IX, List.map_append, List.sum_append]

lemma IX_append_right (S T1 T2 : List (Plane × Plane)) : IX S (T1 ++ T2) = IX S T1 + IX S T2 := by
  simp only [IX, List.map_append, List.sum_append, List.sum_map_add]

lemma IX_cons_left (s : Plane × Plane) (S T : List (Plane × Plane)) :
    IX (s :: S) T = (T.map fun t => xn s t).sum + IX S T := by simp [IX]

lemma IX_cons_right (t : Plane × Plane) (S T : List (Plane × Plane)) :
    IX S (t :: T) = (S.map fun s => xn s t).sum + IX S T := by
  simp only [IX, List.map_cons, List.sum_cons, List.sum_map_add]

lemma IX_nil_left (T : List (Plane × Plane)) : IX [] T = 0 := by simp [IX]
lemma IX_nil_right (S : List (Plane × Plane)) : IX S [] = 0 := by simp [IX]

lemma xc_trans (δ : Plane) (s t : Plane × Plane) : xc (sh δ s) (sh δ t) = xc s t := by
  have h : ∀ x y w : Plane, o (x + δ) (y + δ) (w + δ) = o x y w := fun x y w => by
    simp only [o, PiLp.add_apply]; ring
  simp only [xc, sh, h]

lemma sh_neg (δ : Plane) (s : Plane × Plane) : sh δ (sh (-δ) s) = s := by
  simp [sh]

lemma xc_sh_comm (δ : Plane) (s t : Plane × Plane) : xc s (sh δ t) = xc t (sh (-δ) s) := by
  rw [xc_comm, ← xc_trans (-δ), show sh (-δ) (sh δ t) = t by simp [sh]]

lemma IX_sh_comm (δ : Plane) (S T : List (Plane × Plane)) :
    IX S (T.map (sh δ)) = IX T (S.map (sh (-δ))) := by
  unfold IX
  rw [show (S.map fun s => ((T.map (sh δ)).map fun t => xn s t).sum) =
      S.map fun s => (T.map fun t => xn t (sh (-δ) s)).sum from
    List.map_congr_left fun s _ => by
      rw [List.map_map]; congr 1; apply List.map_congr_left; intro t _
      simp only [Function.comp_apply, xn]; rw [xc_sh_comm]]
  have := lsum_comm S T (fun s t => ((xn t (sh (-δ) s) : ℕ) : ZMod 2))
  -- work in ℕ directly
  clear this
  induction S with
  | nil => simp
  | cons s S ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [List.sum_map_add]

/-- The limit sign of `c + cr2 a δ`. -/
def lim (c : ℝ) (a δ : Plane) : Bool := if c = 0 then sg (cr2 a δ) else sg c

/-- The eventual value of `xc s (sh δ t)`. -/
def xcL (s t : Plane × Plane) (δ : Plane) : Bool :=
  (lim (o s.1 s.2 t.1) (s.2 - s.1) δ != lim (o s.1 s.2 t.2) (s.2 - s.1) δ) &&
    (lim (o t.1 t.2 s.1) (t.1 - t.2) δ != lim (o t.1 t.2 s.2) (t.1 - t.2) δ)

lemma cr2_neg (a δ : Plane) : cr2 (-a) δ = - cr2 a δ := by simp only [cr2, PiLp.neg_apply]; ring
lemma cr2_sub_swap (a b δ : Plane) : cr2 (a - b) δ = - cr2 (b - a) δ := by
  simp only [cr2, PiLp.sub_apply]; ring

theorem ev_xcL (s t : Plane × Plane) : ∀ᶠ δ in 𝓝 (0 : Plane), xc s (sh δ t) = xcL s t δ := by
  filter_upwards [ev_sign (o s.1 s.2 t.1) (s.2 - s.1), ev_sign (o s.1 s.2 t.2) (s.2 - s.1),
    ev_sign (o t.1 t.2 s.1) (t.1 - t.2), ev_sign (o t.1 t.2 s.2) (t.1 - t.2)] with δ k1 k2 k3 k4
  unfold xc xcL lim sh sg
  simp only [o_add, o_sh]
  have e : ∀ c : ℝ, c - cr2 (t.2 - t.1) δ = c + cr2 (t.1 - t.2) δ := fun c => by
    rw [cr2_sub_swap (t.1) (t.2)]; ring
  simp only [e]
  rw [k1, k2, k3, k4]

lemma xc_self (δ : Plane) (s : Plane × Plane) : xc s (sh δ s) = false := by
  simp [xc, sh, o_add, o_self1, o_self2]


/-! ### Explicit limit values -/

lemma xcL_loc (w p q δ : Plane) :
    xcL (w, p) (w, q) δ = locB (o w p q) (cr2 (p - w) δ) (cr2 (q - w) δ) := by
  have e1 : o w q p = - o w p q := by unfold o; ring
  unfold xcL lim locB
  simp only [o_self1, if_true, e1, neg_eq_zero, cr2_sub_swap w q]
  by_cases hk : o w p q = 0
  · simp [hk]
  · simp [hk, sg]

lemma xcL_bend1 (a b c δ : Plane) :
    xcL (a, b) (b, c) δ = if o a b c = 0 then false else
      ((sg (cr2 (b - a) δ) != sg (o a b c)) && (sg (o a b c) != sg (-cr2 (c - b) δ))) := by
  have e1 : o b c a = o a b c := (o_cyc a b c).symm
  unfold xcL lim
  simp only [o_self2, o_self1, if_true, e1, cr2_sub_swap b c]
  by_cases hk : o a b c = 0
  · simp [hk]
  · simp [hk]

lemma xcL_bend2 (a b c δ : Plane) :
    xcL (b, c) (a, b) δ = if o a b c = 0 then false else
      ((sg (o a b c) != sg (cr2 (c - b) δ)) && (sg (-cr2 (b - a) δ) != sg (o a b c))) := by
  have e1 : o b c a = o a b c := (o_cyc a b c).symm
  unfold xcL lim
  simp only [o_self2, o_self1, if_true, e1, cr2_sub_swap a b]
  by_cases hk : o a b c = 0
  · simp [hk]
  · simp [hk]

/-! ### Blocks -/

lemma ev_list {α : Type*} {f : Filter Plane} (L : List α) {P : α → Plane → Prop}
    (h : ∀ x ∈ L, ∀ᶠ δ in f, P x δ) : ∀ᶠ δ in f, ∀ x ∈ L, P x δ := by
  induction L with
  | nil => exact Eventually.of_forall fun _ x hx => by simp at hx
  | cons a L ih =>
    filter_upwards [h a (by simp), ih fun x hx => h x (by simp [hx])] with δ h1 h2
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1
    · exact h2 x hx

/-- A block of pairwise disjoint segments vanishes. -/
theorem blk_far {S T : List (Plane × Plane)}
    (hd : ∀ s ∈ S, ∀ t ∈ T, Disjoint (segment ℝ s.1 s.2) (segment ℝ t.1 t.2)) :
    ∀ᶠ δ in 𝓝 (0 : Plane), IX S (T.map (sh δ)) = 0 := by
  have : ∀ᶠ δ in 𝓝 (0 : Plane), ∀ s ∈ S, ∀ t ∈ T, xc s (sh δ t) = false :=
    ev_list S fun s hs => ev_list T fun t ht => ev_disj (hd s hs t ht)
  filter_upwards [this] with δ hδ
  unfold IX
  refine List.sum_eq_zero fun n hn => ?_
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hn
  refine List.sum_eq_zero fun m hm => ?_
  obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hm
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
  simp [xn, hδ s hs t ht]

/-- A block of two paths from a common point, meeting only in their first segments. -/
theorem blk_loc {w p q : Plane} {S T : List (Plane × Plane)}
    (h1 : ∀ t ∈ T, Disjoint (segment ℝ w p) (segment ℝ t.1 t.2))
    (h2 : ∀ s ∈ S, Disjoint (segment ℝ s.1 s.2) (segment ℝ w q))
    (h3 : ∀ s ∈ S, ∀ t ∈ T, Disjoint (segment ℝ s.1 s.2) (segment ℝ t.1 t.2)) :
    ∀ᶠ δ in 𝓝 (0 : Plane), IX ((w, p) :: S) (((w, q) :: T).map (sh δ)) =
      if locB (o w p q) (cr2 (p - w) δ) (cr2 (q - w) δ) then 1 else 0 := by
  have e1 : ∀ᶠ δ in 𝓝 (0 : Plane), ∀ t ∈ T, xc (w, p) (sh δ t) = false :=
    ev_list T fun t ht => ev_disj (h1 t ht)
  have e2 : ∀ᶠ δ in 𝓝 (0 : Plane), ∀ s ∈ S, xc s (sh δ (w, q)) = false :=
    ev_list S fun s hs => ev_disj (h2 s hs)
  filter_upwards [e1, e2, blk_far h3, ev_xcL (w, p) (w, q)] with δ k1 k2 k3 k4
  rw [List.map_cons, IX_cons_left, IX_cons_right, k3, List.map_cons, List.sum_cons]
  have z1 : ((T.map (sh δ)).map fun t => xn (w, p) t).sum = 0 := by
    refine List.sum_eq_zero fun n hn => ?_
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hn
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
    simp [xn, k1 t ht]
  have z2 : (S.map fun s => xn s (sh δ (w, q))).sum = 0 := by
    refine List.sum_eq_zero fun n hn => ?_
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hn
    simp [xn, k2 s hs]
  rw [z1, z2, xn, k4, xcL_loc]
  simp

lemma par_of_cr2 {u v : Plane} (hu : u ≠ 0) (h : cr2 u v = 0) : ∃ μ : ℝ, v = μ • u := by
  unfold cr2 at h
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := fun h1 => hu (plane_ext (by simpa using h0) (by simpa using h1))
    refine ⟨v 1 / u 1, plane_ext ?_ ?_⟩
    · simp only [PiLp.smul_apply, smul_eq_mul]
      rw [h0] at h; field_simp
      have : u 1 * v 0 = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' h1
      · rw [h', h0]; ring
    · simp only [PiLp.smul_apply, smul_eq_mul]; field_simp
  · refine ⟨v 0 / u 0, plane_ext ?_ ?_⟩
    · simp only [PiLp.smul_apply, smul_eq_mul]; field_simp
    · simp only [PiLp.smul_apply, smul_eq_mul]; field_simp; linarith

lemma arc_disj {a b c : Plane} {rest : List Plane} (h : IsArcList (a :: b :: c :: rest)) :
    Disjoint (segment ℝ a b) (poly (c :: rest)) := by
  obtain ⟨-, h2, h3⟩ := h
  obtain ⟨hbc, h4, -⟩ := h3
  rw [Set.disjoint_left]
  intro x hx hx'
  have : x ∈ segment ℝ a b ∩ poly (b :: c :: rest) := ⟨hx, by rw [poly_cons_cons]; exact Or.inr hx'⟩
  rw [h2] at this
  rw [Set.mem_singleton_iff.1 this] at hx'
  have : b ∈ segment ℝ b c ∩ poly (c :: rest) := ⟨left_mem_segment ℝ b c, hx'⟩
  rw [h4] at this
  exact hbc (Set.mem_singleton_iff.1 this)

lemma col_pos {a b c : Plane} {rest : List Plane} (h : IsArcList (a :: b :: c :: rest))
    (hk : o a b c = 0) : ∃ l : ℝ, 0 < l ∧ c - b = l • (b - a) := by
  obtain ⟨hab, h2, h3⟩ := h
  obtain ⟨hbc, -, -⟩ := h3
  have hu : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  have : cr2 (b - a) (c - a) = 0 := by rw [← hk]; simp only [cr2, o, PiLp.sub_apply]
  obtain ⟨μ, hμ⟩ := par_of_cr2 hu this
  have hcb : c - b = (μ - 1) • (b - a) := by
    rw [sub_smul, one_smul, ← hμ]; abel
  refine ⟨μ - 1, ?_, hcb⟩
  by_contra hle
  push_neg at hle
  have hne : μ - 1 ≠ 0 := fun h0 => hbc (by rw [h0, zero_smul, sub_eq_zero] at hcb; exact hcb.symm)
  have hneg : μ - 1 < 0 := lt_of_le_of_ne hle hne
  set t := min 1 (-(μ - 1)) with ht
  have t0 : 0 < t := lt_min one_pos (by linarith)
  have t1 : t ≤ 1 := min_le_left _ _
  have t2 : t ≤ -(μ - 1) := min_le_right _ _
  set x := b + t • (a - b)
  have hx1 : x ∈ segment ℝ a b := ⟨t, 1 - t, t0.le, by linarith, by ring, by
    simp only [x]; module⟩
  have hx2 : x ∈ segment ℝ b c := by
    refine ⟨1 - t / (-(μ - 1)), t / (-(μ - 1)), ?_, div_nonneg t0.le (by linarith), by ring, ?_⟩
    · rw [sub_nonneg, div_le_one (by linarith)]; exact t2
    · have hc : c = b + (μ - 1) • (b - a) := by rw [← hcb]; abel
      rw [hc]; simp only [x]
      have key : t / (-(μ - 1)) * (μ - 1) = -t := by field_simp
      apply plane_ext <;>
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        linear_combination (b _ - a _) * key
  have : x ∈ segment ℝ a b ∩ poly (b :: c :: rest) :=
    ⟨hx1, by rw [poly_cons_cons]; exact Or.inl hx2⟩
  rw [h2, Set.mem_singleton_iff] at this
  have : t • (a - b) = 0 := by simpa [x] using this
  rcases smul_eq_zero.1 this with h0 | h0
  · linarith
  · exact hab (sub_eq_zero.1 h0)


/-- Direction of the last segment. -/
def dl : List Plane → Plane
  | [a, b] => b - a
  | _ :: b :: c :: rest => dl (b :: c :: rest)
  | _ => 0

lemma bz (x y : Bool) : (((if x then 1 else 0 : ℕ) : ZMod 2) + ((if y then 1 else 0 : ℕ) : ZMod 2)) =
    ((if (x ^^ y) then 1 else 0 : ℕ) : ZMod 2) := by
  cases x <;> cases y <;> decide

lemma bne_trans3 (x y z : Bool) : (((if (x != y) then 1 else 0 : ℕ) : ZMod 2) +
    ((if (y != z) then 1 else 0 : ℕ) : ZMod 2)) = ((if (x != z) then 1 else 0 : ℕ) : ZMod 2) := by
  cases x <;> cases y <;> cases z <;> decide

/-- **The shared-edge block**: an arc against its own translate. -/
theorem blk_shared : ∀ (rest : List Plane) (a b : Plane), IsArcList (a :: b :: rest) →
    ∀ᶠ δ in 𝓝 (0 : Plane), (∀ s ∈ sl (a :: b :: rest), cr2 (s.2 - s.1) δ ≠ 0) →
      ((IX (sl (a :: b :: rest)) ((sl (a :: b :: rest)).map (sh δ)) : ℕ) : ZMod 2) =
        ((if sg (cr2 (b - a) δ) != sg (cr2 (dl (a :: b :: rest)) δ) then 1 else 0 : ℕ) : ZMod 2)
  | [], a, b, _ => Eventually.of_forall fun δ _ => by
      simp [IX, xn, xc_self, dl]
  | c :: rest, a, b, h => by
    have ih := blk_shared rest b c h.2.2
    have hR : ∀ t ∈ sl (c :: rest), Disjoint (segment ℝ a b) (segment ℝ t.1 t.2) := fun t ht =>
      (arc_disj h).mono_right (seg_sub_poly _ t ht)
    have e1 : ∀ᶠ δ in 𝓝 (0 : Plane), ∀ t ∈ sl (c :: rest), xc (a, b) (sh δ t) = false :=
      ev_list _ fun t ht => ev_disj (hR t ht)
    have e2 : ∀ᶠ δ in 𝓝 (0 : Plane), ∀ t ∈ sl (c :: rest), xc t (sh δ (a, b)) = false :=
      ev_list _ fun t ht => ev_disj (hR t ht).symm
    filter_upwards [ih, e1, e2, ev_xcL (a, b) (b, c), ev_xcL (b, c) (a, b)] with δ k0 k1 k2 k3 k4 hnz
    have hA : cr2 (b - a) δ ≠ 0 := hnz (a, b) (by simp)
    have hB : cr2 (c - b) δ ≠ 0 := hnz (b, c) (by simp)
    have k0' := k0 (fun s hs => hnz s (by simp only [sl_cons_cons, List.mem_cons] at hs ⊢; tauto))
    have z1 : (((sl (c :: rest)).map (sh δ)).map fun t => xn (a, b) t).sum = 0 := by
      refine List.sum_eq_zero fun n hn => ?_
      obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hn
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
      simp [xn, k1 t ht]
    have z2 : ((sl (c :: rest)).map fun s => xn s (sh δ (a, b))).sum = 0 := by
      refine List.sum_eq_zero fun n hn => ?_
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hn
      simp [xn, k2 s hs]
    have hk : o a b c = 0 → 0 < cr2 (b - a) δ * cr2 (c - b) δ := by
      intro hk
      obtain ⟨l, hl, hcb⟩ := col_pos h hk
      have : cr2 (c - b) δ = l * cr2 (b - a) δ := by
        rw [hcb]; simp only [cr2, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]; ring
      rw [this]; nlinarith [sq_pos_of_ne_zero hA]
    have hb := bendB (o a b c) _ _ hA hB hk
    have hsplit : IX (sl (a :: b :: c :: rest)) ((sl (a :: b :: c :: rest)).map (sh δ)) =
        xn (a, b) (sh δ (b, c)) + xn (b, c) (sh δ (a, b)) +
          IX (sl (b :: c :: rest)) ((sl (b :: c :: rest)).map (sh δ)) := by
      rw [sl_cons_cons, List.map_cons, IX_cons_left, IX_cons_right, List.map_cons, List.sum_cons,
        xn, xc_self, sl_cons_cons, List.map_cons, List.map_cons, List.sum_cons, z1,
        List.map_cons, List.sum_cons, z2]
      try simp only [List.map_cons]
      simp only [Bool.false_eq_true, if_false, zero_add, add_zero]
      ring
    rw [hsplit, Nat.cast_add, Nat.cast_add, k0', xn, xn, k3, k4, xcL_bend1, xcL_bend2, bz, hb,
      bne_trans3]
    rfl

end AlbertsonK
