/-
# Crossing parity of polygonal 1-cycles

Orientation `o`, the sign-defined crossing indicator `xc` of two segments, the
segment/triangle parity lemma, and evenness of the crossing count of two mod-2
polygonal 1-cycles in general position (fan decomposition).
-/
import AlbertsonK.Geo

open Set Finset Schoenflies

noncomputable section

namespace AlbertsonK

/-- Orientation determinant of `x, y, w`. -/
def o (x y w : Plane) : ℝ := (y 0 - x 0) * (w 1 - x 1) - (y 1 - x 1) * (w 0 - x 0)

/-- Sign-defined crossing of segments `s` and `t`. -/
def xc (s t : Plane × Plane) : Bool :=
  (decide (0 < o s.1 s.2 t.1) != decide (0 < o s.1 s.2 t.2)) &&
    (decide (0 < o t.1 t.2 s.1) != decide (0 < o t.1 t.2 s.2))

/-- As a number. -/
def xn (s t : Plane × Plane) : ℕ := if xc s t then 1 else 0

/-- Strictly inside the triangle `z p q`. -/
def ins (z p q x : Plane) : ℕ :=
  if (decide (0 < o z p x) = decide (0 < o p q x)) ∧ (decide (0 < o p q x) = decide (0 < o q z x))
  then 1 else 0

lemma no3 {x1 y1 x2 y2 x3 y3 : ℝ} (h : x1 * y1 + x2 * y2 + x3 * y3 = 0)
    (h1 : x1 ≠ 0) (h2 : x2 ≠ 0) (h3 : x3 ≠ 0) (k1 : y1 ≠ 0) (k2 : y2 ≠ 0) (k3 : y3 ≠ 0) :
    ¬ ((decide (0 < x1) = decide (0 < y1)) ∧ (decide (0 < x2) = decide (0 < y2)) ∧
        (decide (0 < x3) = decide (0 < y3))) ∧
    ¬ ((decide (0 < x1) ≠ decide (0 < y1)) ∧ (decide (0 < x2) ≠ decide (0 < y2)) ∧
        (decide (0 < x3) ≠ decide (0 < y3))) := by
  have p : ∀ {x y : ℝ}, x ≠ 0 → y ≠ 0 → (decide (0 < x) = decide (0 < y)) → 0 < x * y := by
    intro x y hx hy he
    rcases lt_or_gt_of_ne hx with a | a <;> rcases lt_or_gt_of_ne hy with b | b
    · exact mul_pos_of_neg_of_neg a b
    · simp [(lt_asymm a), b] at he
    · simp [a, (lt_asymm b)] at he
    · exact mul_pos a b
  have n : ∀ {x y : ℝ}, x ≠ 0 → y ≠ 0 → (decide (0 < x) ≠ decide (0 < y)) → x * y < 0 := by
    intro x y hx hy he
    rcases lt_or_gt_of_ne hx with a | a <;> rcases lt_or_gt_of_ne hy with b | b
    · simp [(lt_asymm a), (lt_asymm b)] at he
    · exact mul_neg_of_neg_of_pos a b
    · exact mul_neg_of_pos_of_neg a b
    · simp [a, b] at he
  refine ⟨fun ⟨e1, e2, e3⟩ => ?_, fun ⟨e1, e2, e3⟩ => ?_⟩
  · have := p h1 k1 e1; have := p h2 k2 e2; have := p h3 k3 e3; linarith
  · have := n h1 k1 e1; have := n h2 k2 e2; have := n h3 k3 e3; linarith

set_option maxHeartbeats 4000000 in
/-- The sign-level triangle lemma. -/
theorem tri_core (a1 a2 a3 b1 b2 b3 gz gp gq : ℝ)
    (q1 : a2 * gz + a3 * gp + a1 * gq = 0) (q2 : b2 * gz + b3 * gp + b1 * gq = 0)
    (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (ha3 : a3 ≠ 0) (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0) (hb3 : b3 ≠ 0)
    (hz : gz ≠ 0) (hp : gp ≠ 0) (hq : gq ≠ 0) :
    ((if (decide (0 < gz) != decide (0 < gp)) && (decide (0 < a1) != decide (0 < b1)) then 1 else 0) +
     (if (decide (0 < gp) != decide (0 < gq)) && (decide (0 < a2) != decide (0 < b2)) then 1 else 0) +
     (if (decide (0 < gq) != decide (0 < gz)) && (decide (0 < a3) != decide (0 < b3)) then 1 else 0))
      % 2 =
    ((if (decide (0 < a1) = decide (0 < a2)) ∧ (decide (0 < a2) = decide (0 < a3)) then 1 else 0) +
     (if (decide (0 < b1) = decide (0 < b2)) ∧ (decide (0 < b2) = decide (0 < b3)) then 1 else 0))
      % 2 := by
  have c1 := no3 q1 ha2 ha3 ha1 hz hp hq
  have c2 := no3 q2 hb2 hb3 hb1 hz hp hq
  rcases lt_or_gt_of_ne ha1 with x1 | x1 <;> rcases lt_or_gt_of_ne ha2 with x2 | x2 <;>
  rcases lt_or_gt_of_ne ha3 with x3 | x3 <;> rcases lt_or_gt_of_ne hb1 with y1 | y1 <;>
  rcases lt_or_gt_of_ne hb2 with y2 | y2 <;> rcases lt_or_gt_of_ne hb3 with y3 | y3 <;>
  rcases lt_or_gt_of_ne hz with z1 | z1 <;> rcases lt_or_gt_of_ne hp with z2 | z2 <;>
  rcases lt_or_gt_of_ne hq with z3 | z3 <;>
  simp only [x1, x2, x3, y1, y2, y3, z1, z2, z3, (lt_asymm x1), (lt_asymm x2), (lt_asymm x3), (lt_asymm y1),
    (lt_asymm y2), (lt_asymm y3), (lt_asymm z1), (lt_asymm z2), (lt_asymm z3), decide_true, decide_false,
    bne_self_eq_false, Bool.bne_true, Bool.bne_false, Bool.not_true, Bool.not_false,
    Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, ne_eq, not_true_eq_false,
    not_false_eq_true, and_true, and_false, true_and, false_and, if_true, if_false,
    Bool.false_eq_true, Bool.true_eq_false, and_self, not_and, imp_false, not_not] at c1 c2 ⊢ <;>
  first | rfl | (exfalso; linarith) | (simp at c1) | (simp at c2) | skip


lemma o_cyc (x y w : Plane) : o x y w = o y w x := by unfold o; ring
lemma o_swap (x y w : Plane) : o y x w = - o x y w := by unfold o; ring

/-- The segment/triangle parity lemma. -/
theorem tri (a b z p q : Plane)
    (ha1 : o z p a ≠ 0) (ha2 : o p q a ≠ 0) (ha3 : o q z a ≠ 0)
    (hb1 : o z p b ≠ 0) (hb2 : o p q b ≠ 0) (hb3 : o q z b ≠ 0)
    (hz : o a b z ≠ 0) (hp : o a b p ≠ 0) (hq : o a b q ≠ 0) :
    ((xn (a, b) (z, p) + xn (a, b) (p, q) + xn (a, b) (q, z) : ℕ) : ZMod 2) =
      ((ins z p q a + ins z p q b : ℕ) : ZMod 2) := by
  have q1 : o p q a * o a b z + o q z a * o a b p + o z p a * o a b q = 0 := by unfold o; ring
  have q2 : o p q b * o a b z + o q z b * o a b p + o z p b * o a b q = 0 := by unfold o; ring
  have h := tri_core _ _ _ _ _ _ _ _ _ q1 q2 ha1 ha2 ha3 hb1 hb2 hb3 hz hp hq
  rw [ZMod.natCast_eq_natCast_iff']
  simp only [xn, xc, ins]
  convert h using 5 <;> first | rfl | exact Subsingleton.elim _ _ | simp

lemma xc_comm (s t : Plane × Plane) : xc s t = xc t s := by
  unfold xc; rw [Bool.and_comm]

lemma neg_bne {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (decide (0 < -x) != decide (0 < -y)) = (decide (0 < x) != decide (0 < y)) := by
  simp only [neg_pos]
  rcases lt_or_gt_of_ne hx with h1 | h1 <;> rcases lt_or_gt_of_ne hy with h2 | h2 <;>
  simp [h1, h2, not_lt.2 h1.le, not_lt.2 h2.le]

lemma xc_rev2 (s : Plane × Plane) (p q : Plane) (h1 : o p q s.1 ≠ 0) (h2 : o p q s.2 ≠ 0) :
    xc s (p, q) = xc s (q, p) := by
  unfold xc
  simp only [o_swap p q, neg_bne h1 h2]
  congr 1
  cases decide (0 < o s.1 s.2 p) <;> cases decide (0 < o s.1 s.2 q) <;> rfl

/-- Mod-2 degree of a point in a list of segments. -/
def deg (S : List (Plane × Plane)) (p : Plane) : ℕ :=
  (S.map fun s => (if s.1 = p then 1 else 0) + (if s.2 = p then 1 else 0)).sum

/-- A mod-2 1-cycle: every point has even degree. -/
def Cyc (S : List (Plane × Plane)) : Prop := ∀ p, ((deg S p : ℕ) : ZMod 2) = 0

/-- Total crossing number of two segment lists. -/
def IX (S T : List (Plane × Plane)) : ℕ := (S.map fun s => (T.map fun t => xn s t).sum).sum

/-- General position: no endpoint of one list on the line of a segment of the other. -/
def ND (S T : List (Plane × Plane)) : Prop :=
  ∀ s ∈ S, ∀ t ∈ T, o s.1 s.2 t.1 ≠ 0 ∧ o s.1 s.2 t.2 ≠ 0 ∧ o t.1 t.2 s.1 ≠ 0 ∧ o t.1 t.2 s.2 ≠ 0

lemma pts_sum (T : List (Plane × Plane)) (f : Plane → ZMod 2) (P : Finset Plane)
    (hP : ∀ t ∈ T, t.1 ∈ P ∧ t.2 ∈ P) :
    (T.map fun t => f t.1 + f t.2).sum = ∑ p ∈ P, f p * (deg T p : ZMod 2) := by
  induction T with
  | nil => simp [deg]
  | cons t T ih =>
    have ht := hP t (by simp)
    rw [List.map_cons, List.sum_cons, ih (fun t' h => hP t' (by simp [h]))]
    simp only [deg, List.map_cons, List.sum_cons, Nat.cast_add, mul_add, Finset.sum_add_distrib]
    congr 1
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, Finset.sum_ite_eq, if_pos ht.1, if_pos ht.2]

lemma cyc_sum {T : List (Plane × Plane)} (hT : Cyc T) (f : Plane → ZMod 2) :
    (T.map fun t => f t.1 + f t.2).sum = 0 := by
  classical
  let P : Finset Plane := (T.map Prod.fst).toFinset ∪ (T.map Prod.snd).toFinset
  rw [pts_sum T f P (fun t ht => ⟨by simp [P]; exact Or.inl ⟨t.2, ht⟩, by simp [P]; exact Or.inr ⟨t.1, ht⟩⟩)]
  exact Finset.sum_eq_zero fun p _ => by rw [hT p, mul_zero]


/-! ### Generic points -/

/-- Points on the parabola. -/
def pz (k : ℕ) : Plane := !₂[(k : ℝ), (k : ℝ) ^ 2]

lemma o_pz (p q : Plane) (k : ℕ) :
    o p q (pz k) = (q 0 - p 0) * ((k : ℝ) ^ 2 - p 1) - (q 1 - p 1) * ((k : ℝ) - p 0) := by
  simp [o, pz]

lemma bad_card {p q : Plane} (hpq : p ≠ q) (N : ℕ) :
    ((range N).filter (fun k => o p q (pz k) = 0)).card ≤ 2 := by
  by_contra hc
  push_neg at hc
  obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ := Finset.two_lt_card.1 hc
  simp only [Finset.mem_filter, o_pz] at ha hb hc'
  set A := q 0 - p 0; set B := q 1 - p 1
  have hab' : (a : ℝ) - b ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hab)
  have hac' : (a : ℝ) - c ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hac)
  have hbc' : (b : ℝ) - c ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hbc)
  have e1 : ((a : ℝ) - b) * (A * (a + b) - B) = 0 := by linear_combination ha.2 - hb.2
  have e2 : ((a : ℝ) - c) * (A * (a + c) - B) = 0 := by linear_combination ha.2 - hc'.2
  have f1 := (mul_eq_zero.1 e1).resolve_left hab'
  have f2 := (mul_eq_zero.1 e2).resolve_left hac'
  have hA : A = 0 := by
    have : ((b : ℝ) - c) * A = 0 := by linear_combination f1 - f2
    exact (mul_eq_zero.1 this).resolve_left hbc'
  have hB : B = 0 := by rw [hA] at f1; linarith
  exact hpq (plane_ext (by simp only [A] at hA; linarith) (by simp only [B] at hB; linarith))

/-- A point off finitely many lines. -/
theorem exists_gen (L : List (Plane × Plane)) (hL : ∀ x ∈ L, x.1 ≠ x.2) :
    ∃ z, ∀ x ∈ L, o x.1 x.2 z ≠ 0 := by
  classical
  set N := 2 * L.length + 1
  set Bad := L.toFinset.biUnion (fun x => (range N).filter (fun k => o x.1 x.2 (pz k) = 0))
  have hcard : Bad.card < (range N).card := by
    calc Bad.card ≤ ∑ x ∈ L.toFinset, ((range N).filter (fun k => o x.1 x.2 (pz k) = 0)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ L.toFinset, 2 :=
          Finset.sum_le_sum fun x hx => bad_card (hL x (List.mem_toFinset.1 hx)) N
      _ = 2 * L.toFinset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * L.length := Nat.mul_le_mul_left _ (List.toFinset_card_le L)
      _ < (range N).card := by rw [Finset.card_range]; omega
  obtain ⟨k, hkN, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨pz k, fun x hx h => hk ?_⟩
  rw [Finset.mem_biUnion]
  exact ⟨x, List.mem_toFinset.2 hx, Finset.mem_filter.2 ⟨hkN, h⟩⟩

lemma lsum_comm {A B : Type*} (S : List A) (T : List B) (F : A → B → ZMod 2) :
    (S.map fun s => (T.map fun t => F s t).sum).sum = (T.map fun t => (S.map fun s => F s t).sum).sum := by
  induction S with
  | nil => simp
  | cons s S ih => simp only [List.map_cons, List.sum_cons, ih, List.sum_map_add]

/-- **Evenness**: two mod-2 polygonal 1-cycles in general position cross an even number of times. -/
theorem even_IX {S T : List (Plane × Plane)} (hS : Cyc S) (hT : Cyc T) (hnd : ND S T)
    (hS1 : ∀ s ∈ S, s.1 ≠ s.2) (hT1 : ∀ t ∈ T, t.1 ≠ t.2) : ((IX S T : ℕ) : ZMod 2) = 0 := by
  classical
  have hne : ∀ s ∈ S, ∀ t ∈ T, ∀ x ∈ [s.1, s.2], ∀ p ∈ [t.1, t.2], p ≠ x := by
    intro s hs t ht x hx p hp hpx
    obtain ⟨h1, h2, h3, h4⟩ := hnd s hs t ht
    subst hpx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hp
    rcases hx with rfl | rfl <;> rcases hp with h | h <;>
    first | exact h3 (by rw [h]; unfold o; ring) | exact h4 (by rw [h]; unfold o; ring)
  let L : List (Plane × Plane) := S ++ T ++ (T.flatMap fun t => S.flatMap fun s =>
    [(t.1, s.1), (t.1, s.2), (t.2, s.1), (t.2, s.2)])
  obtain ⟨z, hz⟩ := exists_gen L (by
    intro x hx
    simp only [L, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with (hx | hx) | ⟨t, ht, s, hs, hx⟩
    · exact hS1 x hx
    · exact hT1 x hx
    · rcases hx with rfl | rfl | rfl | rfl <;>
      exact hne s hs t ht _ (by simp) _ (by simp))
  have hzS : ∀ s ∈ S, o s.1 s.2 z ≠ 0 := fun s hs => hz s (by simp [L, hs])
  have hzT : ∀ t ∈ T, o t.1 t.2 z ≠ 0 := fun t ht => hz t (by simp [L, ht])
  have hzX : ∀ s ∈ S, ∀ t ∈ T, ∀ x ∈ [s.1, s.2], ∀ p ∈ [t.1, t.2], o p x z ≠ 0 := by
    intro s hs t ht x hx p hp
    refine hz (p, x) ?_
    simp only [L, List.mem_append, List.mem_flatMap]
    right
    refine ⟨t, ht, s, hs, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hp ⊢
    rcases hx with rfl | rfl <;> rcases hp with rfl | rfl <;> simp
  -- the per-pair identity
  have key : ∀ s ∈ S, ∀ t ∈ T, ((xn s t : ℕ) : ZMod 2) =
      ((xn s (z, t.1) : ℕ) + (xn s (z, t.2) : ℕ)) + ((ins z t.1 t.2 s.1 : ℕ) + (ins z t.1 t.2 s.2 : ℕ)) := by
    intro s hs t ht
    obtain ⟨n1, n2, n3, n4⟩ := hnd s hs t ht
    have c : ∀ x ∈ [s.1, s.2], ∀ p ∈ [t.1, t.2], o z p x ≠ 0 ∧ o p z x ≠ 0 := by
      intro x hx p hp
      have := hzX s hs t ht x hx p hp
      refine ⟨by rwa [o_cyc], by rw [o_swap, o_cyc]; exact neg_ne_zero.2 this⟩
    have h := tri s.1 s.2 z t.1 t.2 (c _ (by simp) _ (by simp)).1 n3 (c _ (by simp) _ (by simp)).2
      (c _ (by simp) _ (by simp)).1 n4 (c _ (by simp) _ (by simp)).2 (hzS s hs) n1 n2
    have hr : xn (s.1, s.2) (t.2, z) = xn s (z, t.2) := by
      unfold xn; rw [xc_rev2 _ _ _ (c _ (by simp) _ (by simp)).2 (c _ (by simp) _ (by simp)).2]
    rw [hr] at h
    have two : (2 : ZMod 2) = 0 := rfl
    push_cast at h ⊢
    have : (s.1, s.2) = s := rfl
    rw [this] at h
    linear_combination h - ((xn s (z, t.1) : ZMod 2) + (xn s (z, t.2) : ZMod 2)) * two
  have e : ((IX S T : ℕ) : ZMod 2) = (S.map fun s => (T.map fun t => ((xn s t : ℕ) : ZMod 2)).sum).sum := by
    unfold IX; rw [Nat.cast_list_sum, List.map_map]
    congr 1; apply List.map_congr_left; intro s _
    simp only [Function.comp_apply, Nat.cast_list_sum, List.map_map]; rfl
  rw [e]
  calc (S.map fun s => (T.map fun t => ((xn s t : ℕ) : ZMod 2)).sum).sum
      = (S.map fun s => (T.map fun t => ((xn s (z, t.1) : ℕ) : ZMod 2) + ((xn s (z, t.2) : ℕ) : ZMod 2)).sum
          + (T.map fun t => ((ins z t.1 t.2 s.1 : ℕ) : ZMod 2) + ((ins z t.1 t.2 s.2 : ℕ) : ZMod 2)).sum).sum := by
        congr 1; apply List.map_congr_left; intro s hs
        rw [← List.sum_map_add]; congr 1; apply List.map_congr_left; intro t ht; exact key s hs t ht
    _ = (S.map fun s => (T.map fun t => ((ins z t.1 t.2 s.1 : ℕ) : ZMod 2) + ((ins z t.1 t.2 s.2 : ℕ) : ZMod 2)).sum).sum := by
        congr 1; apply List.map_congr_left; intro s _
        rw [cyc_sum hT (fun p => ((xn s (z, p) : ℕ) : ZMod 2)), zero_add]
    _ = (T.map fun t => (S.map fun s => ((ins z t.1 t.2 s.1 : ℕ) : ZMod 2) + ((ins z t.1 t.2 s.2 : ℕ) : ZMod 2)).sum).sum :=
        lsum_comm S T (fun s t => ((ins z t.1 t.2 s.1 : ℕ) : ZMod 2) + ((ins z t.1 t.2 s.2 : ℕ) : ZMod 2))
    _ = 0 := by
        rw [List.map_congr_left (fun t _ => cyc_sum hS (fun x => ((ins z t.1 t.2 x : ℕ) : ZMod 2)))]
        simp

end AlbertsonK
#print axioms AlbertsonK.even_IX
