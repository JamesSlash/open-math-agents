import Albertson.PMap

/-!
# Trails in plane maps (Goetze–Hoffmann–Rutter–Ueckerdt, arXiv 2503.08365)

Face types by size `s` (darts) and number `r` of real corners; inner darts (both ends crossings);
trails through `4`-cells with four crossing corners via opposite sides, as an involution `τ` on
inner darts of the other faces. In a `3`-plane map a trail passes at most two such cells.
-/

set_option linter.unusedSectionVars false

open Finset Classical Equiv
noncomputable section

universe u

namespace OMA.AlbertsonFoundations.Maps.PMap

open Discharge2

variable (M : PMap.{u})

/-- Face size (number of darts). -/
def fs (d : M.D) : ℕ := (orbitF M.succ d).card
/-- Number of real corners of the face. -/
def fr (d : M.D) : ℕ := ((orbitF M.succ d).filter fun x => M.real (M.tail x)).card

/-- Inner dart: both ends are crossings. -/
def Inner (d : M.D) : Prop := ¬ M.real (M.tail d) ∧ ¬ M.real (M.head d)

/-- A `4`-cell with four crossing corners. -/
def Q0 (d : M.D) : Prop := M.fs d = 4 ∧ M.fr d = 0

lemma head_rev (d : M.D) : M.head (M.rev d) = M.tail d := by
  unfold head; rw [M.rev_rev]

lemma inner_rev {d : M.D} (h : M.Inner d) : M.Inner (M.rev d) :=
  ⟨h.2, by rw [head_rev]; exact h.1⟩

lemma fs_succ (d : M.D) : M.fs (M.succ d) = M.fs d := by
  unfold fs; rw [orbitF_eq _ (apply_mem_orbitF _ (self_mem_orbitF _ d))]

lemma fr_succ (d : M.D) : M.fr (M.succ d) = M.fr d := by
  unfold fr; rw [orbitF_eq _ (apply_mem_orbitF _ (self_mem_orbitF _ d))]

lemma fr_eq_zero {d : M.D} : M.fr d = 0 ↔ ∀ y ∈ orbitF M.succ d, ¬ M.real (M.tail y) := by
  unfold fr; rw [card_eq_zero, filter_eq_empty_iff]

lemma q0_succ {d : M.D} (h : M.Q0 d) : M.Q0 (M.succ d) := by
  unfold Q0 at *; rw [fs_succ, fr_succ]; exact h

lemma q0_tail {d : M.D} (h : M.Q0 d) : ¬ M.real (M.tail d) :=
  (M.fr_eq_zero.mp h.2) d (self_mem_orbitF _ d)

lemma q0_inner {d : M.D} (h : M.Q0 d) : M.Inner d := by
  refine ⟨q0_tail M h, ?_⟩
  rw [← tail_succ]; exact q0_tail M (q0_succ M h)

lemma q0_succ4 {d : M.D} (h : M.Q0 d) : M.succ (M.succ (M.succ (M.succ d))) = d :=
  (orbit4 M.succ d h.1).1

/-- Opposite side across the face of `rev d`. -/
def opp (d : M.D) : M.D := M.succ (M.succ (M.rev d))

/-! ### Straight walks along an owner are monotone -/

/-- Continue straight through the head of `d` (a crossing). -/
def strt (d : M.D) : M.D := M.rot (M.rot (M.rev d))

lemma tail_strt (d : M.D) : M.tail (M.strt d) = M.head d := by
  unfold strt; rw [M.tail_rot, M.tail_rot]; rfl

lemma mono_step {k : ℕ} (hl : M.Local k) (e : M.E) (t : M.W → ℚ)
    (ht : ∀ d, ¬ M.real (M.tail d) → M.own d = e →
      (t (M.head d) - t (M.tail d)) * (t (M.head (M.rot (M.rot d))) - t (M.tail d)) < 0)
    (d : M.D) (hd : M.own d = e) (hh : ¬ M.real (M.head d)) :
    (t (M.tail d) - t (M.head d)) * (t (M.head (M.strt d)) - t (M.head d)) < 0 := by
  have := ht (M.rev d) hh (by rw [M.own_rev, hd])
  rw [head_rev] at this
  exact this

lemma own_strt {k : ℕ} (hl : M.Local k) (d : M.D) (hh : ¬ M.real (M.head d)) :
    M.own (M.strt d) = M.own d := by
  unfold strt; rw [hl.straight _ hh, M.own_rev]

/-- Four consecutive points of a straight walk through crossings are distinct crossings
of the same owner; with `k = 3` this is impossible. -/
lemma no_straight4 (hl : M.Local 3) (z : M.D) (h0 : ¬ M.real (M.tail z))
    (h1 : ¬ M.real (M.head z)) (h2 : ¬ M.real (M.head (M.strt z)))
    (h3 : ¬ M.real (M.head (M.strt (M.strt z)))) : False := by
  obtain ⟨t, ht⟩ := hl.mono (M.own z)
  set z1 := M.strt z
  set z2 := M.strt z1
  have o1 : M.own z1 = M.own z := own_strt M hl z h1
  have o2 : M.own z2 = M.own z := by rw [own_strt M hl z1 h2, o1]
  have m1 := mono_step M hl _ t ht z rfl h1
  have m2 := mono_step M hl _ t ht z1 o1 h2
  rw [tail_strt] at m2
  set p0 := t (M.tail z); set p1 := t (M.head z)
  set p2 := t (M.head z1); set p3 := t (M.head z2)
  have hm1 : (p0 - p1) * (p2 - p1) < 0 := m1
  have hm2 : (p1 - p2) * (p3 - p2) < 0 := m2
  -- the four points are distinct dummies of `own z`
  have mem : ∀ y : M.D, M.own y = M.own z → ¬ M.real (M.tail y) → M.tail y ∈ M.dumOf (M.own z) := by
    intro y hy hr
    unfold dumOf; simp only [mem_filter, mem_univ, true_and]
    exact ⟨hr, y, rfl, hy⟩
  have a0 := mem z rfl h0
  have a1 : M.head z ∈ M.dumOf (M.own z) := by
    rw [← tail_strt]; exact mem z1 o1 (by rw [tail_strt]; exact h1)
  have a2 : M.head z1 ∈ M.dumOf (M.own z) := by
    rw [← tail_strt]; exact mem z2 o2 (by rw [tail_strt]; exact h2)
  have a3 : M.head z2 ∈ M.dumOf (M.own z) :=
    mem (M.rev z2) (by rw [M.own_rev, o2]) h3
  have d01 : M.tail z ≠ M.head z := fun h => by
    have : p0 = p1 := by simp only [p0, p1, h]
    rw [this, sub_self, zero_mul] at hm1; exact lt_irrefl _ hm1
  have d12 : M.head z ≠ M.head z1 := fun h => by
    have : p1 = p2 := by simp only [p1, p2, h]
    rw [this, sub_self, zero_mul] at hm2; exact lt_irrefl _ hm2
  have d23 : M.head z1 ≠ M.head z2 := fun h => by
    have : p2 = p3 := by simp only [p2, p3, h]
    rw [this, sub_self, mul_zero] at hm2; exact lt_irrefl _ hm2
  have d02 : M.tail z ≠ M.head z1 := fun h => by
    have : p0 = p2 := by simp only [p0, p2, h]
    rw [this] at hm1; nlinarith [sq_nonneg (p2 - p1)]
  have d13 : M.head z ≠ M.head z2 := fun h => by
    have : p1 = p3 := by simp only [p1, p3, h]
    rw [this] at hm2; nlinarith [sq_nonneg (p3 - p2)]
  have d03 : M.tail z ≠ M.head z2 := fun h => by
    have : p0 = p3 := by simp only [p0, p3, h]
    rw [this] at hm1
    rcases lt_or_gt_of_ne (show p1 ≠ p2 from fun h' => by
      rw [h', sub_self, zero_mul] at hm2; exact lt_irrefl _ hm2) with h12 | h12
    · nlinarith
    · nlinarith
  have hcard : 4 ≤ (M.dumOf (M.own z)).card := by
    have : ({M.tail z, M.head z, M.head z1, M.head z2} : Finset M.W) ⊆ M.dumOf (M.own z) := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    refine le_trans (le_of_eq ?_) (card_le_card this)
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair d23]
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨d12, d13⟩
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨d01, d02, d03⟩
  have := hl.kplanar (M.own z)
  omega

/-! ### Passing through a `4`-cell -/

/-- In a face, `succ x` continues straight the owner of `succ (rev x)`… concretely, the side
after the opposite side continues the side after the entry. -/
lemma succ_rev_opp (x : M.D) : M.succ (M.rev (M.opp (M.rev x))) = M.strt (M.succ x) := by
  unfold opp strt
  simp only [succ_apply, M.rev_rev]

lemma opp_eq (d : M.D) : M.opp d = M.succ (M.succ (M.rev d)) := rfl

lemma q0_opp {d : M.D} (h : M.Q0 (M.rev d)) : M.Q0 (M.opp d) := q0_succ M (q0_succ M h)

lemma opp_rev_opp {d : M.D} (h : M.Q0 (M.rev d)) : M.opp (M.rev (M.opp d)) = M.rev d := by
  unfold opp; rw [M.rev_rev]; exact q0_succ4 M h

/-- A trail passes through at most two `4`-cells. -/
lemma no3q (hl : M.Local 3) {d : M.D} (hd : M.Inner d) (q1 : M.Q0 (M.rev d))
    (q2 : M.Q0 (M.rev (M.opp d))) : ¬ M.Q0 (M.rev (M.opp (M.opp d))) := by
  intro q3
  have e2 : M.succ (M.rev (M.opp d)) = M.strt (M.succ (M.rev d)) := by
    have := succ_rev_opp M (M.rev d); rwa [M.rev_rev] at this
  have e3 : M.succ (M.rev (M.opp (M.opp d))) = M.strt (M.succ (M.rev (M.opp d))) := by
    have := succ_rev_opp M (M.rev (M.opp d)); rwa [M.rev_rev] at this
  apply no_straight4 M hl (M.succ (M.rev d))
  · rw [tail_succ, head_rev]; exact hd.1
  · rw [← tail_succ]; exact q0_tail M (q0_succ M (q0_succ M q1))
  · rw [← e2, ← tail_succ]; exact q0_tail M (q0_succ M (q0_succ M q2))
  · rw [← e2, ← e3, ← tail_succ]; exact q0_tail M (q0_succ M (q0_succ M q3))

/-- The other end of the trail starting with the inner dart `d`. -/
def tau (d : M.D) : M.D :=
  if ¬ M.Q0 (M.rev d) then M.rev d
  else if ¬ M.Q0 (M.rev (M.opp d)) then M.rev (M.opp d) else M.rev (M.opp (M.opp d))

lemma tau_spec (hl : M.Local 3) {d : M.D} (hd : M.Inner d) :
    M.Inner (M.tau d) ∧ ¬ M.Q0 (M.tau d) := by
  by_cases h1 : M.Q0 (M.rev d)
  · by_cases h2 : M.Q0 (M.rev (M.opp d))
    · have hτ : M.tau d = M.rev (M.opp (M.opp d)) := by
        unfold tau; rw [if_neg (not_not.mpr h1), if_neg (not_not.mpr h2)]
      rw [hτ]; exact ⟨inner_rev M (q0_inner M (q0_opp M h2)), no3q M hl hd h1 h2⟩
    · have hτ : M.tau d = M.rev (M.opp d) := by
        unfold tau; rw [if_neg (not_not.mpr h1), if_pos h2]
      rw [hτ]; exact ⟨inner_rev M (q0_inner M (q0_opp M h1)), h2⟩
  · have hτ : M.tau d = M.rev d := by unfold tau; rw [if_pos h1]
    rw [hτ]; exact ⟨inner_rev M hd, h1⟩

lemma tau_tau {d : M.D} (hq : ¬ M.Q0 d) : M.tau (M.tau d) = d := by
  by_cases h1 : M.Q0 (M.rev d)
  · by_cases h2 : M.Q0 (M.rev (M.opp d))
    · have hτ : M.tau d = M.rev (M.opp (M.opp d)) := by
        unfold tau; rw [if_neg (not_not.mpr h1), if_neg (not_not.mpr h2)]
      rw [hτ]
      have a1 : M.Q0 (M.rev (M.rev (M.opp (M.opp d)))) := by
        rw [M.rev_rev]; exact q0_opp M h2
      have a2 : M.opp (M.rev (M.opp (M.opp d))) = M.rev (M.opp d) := opp_rev_opp M h2
      have a3 : M.Q0 (M.rev (M.opp (M.rev (M.opp (M.opp d))))) := by
        rw [a2, M.rev_rev]; exact q0_opp M h1
      unfold tau; rw [if_neg (not_not.mpr a1), if_neg (not_not.mpr a3), a2, opp_rev_opp M h1,
        M.rev_rev]
    · have hτ : M.tau d = M.rev (M.opp d) := by
        unfold tau; rw [if_neg (not_not.mpr h1), if_pos h2]
      rw [hτ]
      have a1 : M.Q0 (M.rev (M.rev (M.opp d))) := by rw [M.rev_rev]; exact q0_opp M h1
      unfold tau
      rw [if_neg (not_not.mpr a1), opp_rev_opp M h1, M.rev_rev, if_pos hq]
  · have hτ : M.tau d = M.rev d := by unfold tau; rw [if_pos h1]
    rw [hτ]; unfold tau; rw [M.rev_rev, if_pos hq]

/-! ### Long straight walks -/

/-- The straight walk from `z`. -/
def walk (z : M.D) (i : ℕ) : M.D := M.strt^[i] z

lemma walk_zero (z : M.D) : M.walk z 0 = z := rfl

lemma walk_succ (z : M.D) (i : ℕ) : M.walk z (i + 1) = M.strt (M.walk z i) :=
  Function.iterate_succ_apply' _ _ _

lemma tail_walk_succ (z : M.D) (i : ℕ) : M.tail (M.walk z (i + 1)) = M.head (M.walk z i) := by
  rw [walk_succ, tail_strt]

lemma own_walk {k : ℕ} (hl : M.Local k) (z : M.D) (m : ℕ)
    (hm : ∀ i < m, ¬ M.real (M.head (M.walk z i))) : ∀ j ≤ m, M.own (M.walk z j) = M.own z := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [walk_succ, own_strt M hl _ (hm j (by omega)), ih (by omega)]

/-- A potential for the owner of `z` increasing along `z` (when `z` ends at a crossing). -/
def MonoT (e : M.E) (t : M.W → ℚ) : Prop :=
  ∀ d, ¬ M.real (M.tail d) → M.own d = e →
    (t (M.head d) - t (M.tail d)) * (t (M.head (M.rot (M.rot d))) - t (M.tail d)) < 0

lemma exists_t {k : ℕ} (hl : M.Local k) (z : M.D) (hh : ¬ M.real (M.head z)) :
    ∃ t, M.MonoT (M.own z) t ∧ t (M.tail z) < t (M.head z) := by
  obtain ⟨t, ht⟩ := hl.mono (M.own z)
  have m := mono_step M hl _ t ht z rfl hh
  rcases lt_trichotomy (t (M.tail z)) (t (M.head z)) with h | h | h
  · exact ⟨t, ht, h⟩
  · rw [h, sub_self, zero_mul] at m; exact absurd m (lt_irrefl _)
  · refine ⟨fun w => - t w, fun d hd ho => ?_, by linarith⟩
    have := ht d hd ho; nlinarith

lemma walk_pos {k : ℕ} (hl : M.Local k) (z : M.D) (m : ℕ)
    (hm : ∀ i < m, ¬ M.real (M.head (M.walk z i))) (t : M.W → ℚ) (ht : M.MonoT (M.own z) t)
    (h0 : t (M.tail z) < t (M.head z)) : ∀ j ≤ m, t (M.tail (M.walk z j)) < t (M.head (M.walk z j)) := by
  intro j
  induction j with
  | zero => intro _; exact h0
  | succ j ih =>
    intro hj
    have ihj := ih (by omega)
    have hoj := own_walk M hl z m hm j (by omega)
    have st := mono_step M hl _ t ht (M.walk z j) hoj (hm j (by omega))
    rw [← walk_succ] at st
    rw [tail_walk_succ]
    by_contra hc; push_neg at hc
    have h1 : 0 < t (M.head (M.walk z j)) - t (M.tail (M.walk z j)) := by linarith
    have h2 : 0 ≤ t (M.head (M.walk z j)) - t (M.head (M.walk z (j + 1))) := by linarith
    nlinarith

lemma walk_lt {k : ℕ} (hl : M.Local k) (z : M.D) (m : ℕ)
    (hm : ∀ i < m, ¬ M.real (M.head (M.walk z i))) (t : M.W → ℚ) (ht : M.MonoT (M.own z) t)
    (h0 : t (M.tail z) < t (M.head z)) :
    ∀ j ≤ m, ∀ i ≤ j, t (M.tail (M.walk z i)) < t (M.head (M.walk z j)) := by
  intro j
  induction j with
  | zero => intro _ i hi; obtain rfl : i = 0 := by omega
            exact h0
  | succ j ih =>
    intro hj i hi
    have p := walk_pos M hl z m hm t ht h0 (j + 1) hj
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · have := ih (by omega) i (by omega)
      rw [tail_walk_succ] at p; linarith
    · obtain rfl : i = j + 1 := by omega
      exact p

/-- The ends of a straight walk through crossings differ (`m ≥ 1`). -/
lemma walk_ne {k : ℕ} (hl : M.Local k) (z : M.D) (m : ℕ)
    (hm : ∀ i < m, ¬ M.real (M.head (M.walk z i))) (i j : ℕ) (hij : i ≤ j) (hjm : j ≤ m)
    (hpos : 0 < m ∨ i < j ∨ True) : M.tail (M.walk z i) ≠ M.head (M.walk z j) := by
  by_cases h0 : 0 < m
  · obtain ⟨t, ht, htz⟩ := exists_t M hl z (by have := hm 0 h0; rwa [walk_zero] at this)
    intro h
    have := walk_lt M hl z m hm t ht htz j hjm i hij
    rw [h] at this; exact lt_irrefl _ this
  · obtain rfl : m = 0 := by omega
    obtain rfl : j = 0 := by omega
    obtain rfl : i = 0 := by omega
    exact hl.noloop z

/-- An owner whose segment `d` joins two real vertices is uncrossed. -/
lemma rr_uncrossed {k : ℕ} (hl : M.Local k) {d : M.D} (h1 : M.real (M.tail d))
    (h2 : M.real (M.head d)) : M.dumOf (M.own d) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro w hw
  unfold dumOf at hw
  simp only [mem_filter, mem_univ, true_and] at hw
  obtain ⟨hw, x, rfl, hx⟩ := hw
  -- the walk from `x` reaches a real vertex
  by_cases hall : ∀ i, ¬ M.real (M.head (M.walk x i))
  · have hh : ¬ M.real (M.head x) := hall 0
    obtain ⟨t, ht, htz⟩ := exists_t M hl x hh
    have inj : Function.Injective (fun i => M.tail (M.walk x i)) := by
      intro i j hij
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := walk_lt M hl x j (fun l _ => hall l) t ht htz (j - 1) (by omega) i (by omega)
        have e : M.head (M.walk x (j - 1)) = M.tail (M.walk x j) := by
          rw [← tail_walk_succ]; congr 2; omega
        simp only at hij; rw [e, ← hij] at this; exact lt_irrefl _ this
      · have := walk_lt M hl x i (fun l _ => hall l) t ht htz (i - 1) (by omega) j (by omega)
        have e : M.head (M.walk x (i - 1)) = M.tail (M.walk x i) := by
          rw [← tail_walk_succ]; congr 2; omega
        simp only at hij; rw [e, hij] at this; exact lt_irrefl _ this
    exact not_injective_infinite_finite _ inj
  · push_neg at hall
    obtain ⟨m, hreal, hmin⟩ : ∃ m, M.real (M.head (M.walk x m)) ∧
        ∀ i < m, ¬ M.real (M.head (M.walk x i)) :=
      ⟨Nat.find hall, Nat.find_spec hall, fun i hi => Nat.find_min hall hi⟩
    have hown := own_walk M hl x m (fun i hi => hmin i hi) m le_rfl
    -- `rev (walk x m)` is a real-tail dart of owner `own d`
    have hS : (univ.filter fun y => M.real (M.tail y) ∧ M.own y = M.own d) = {d, M.rev d} := by
      symm; apply eq_of_subset_of_card_le
      · intro y hy; simp only [mem_insert, mem_singleton] at hy
        simp only [mem_filter, mem_univ, true_and]
        rcases hy with rfl | rfl
        · exact ⟨h1, rfl⟩
        · exact ⟨h2, M.own_rev _⟩
      · rw [hl.ends, card_pair (M.rev_ne d).symm]
    have hy : M.rev (M.walk x m) ∈ (univ.filter fun y => M.real (M.tail y) ∧ M.own y = M.own d) := by
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨hreal, by rw [M.own_rev, hown, hx]⟩
    rw [hS] at hy
    have htail : ¬ M.real (M.tail (M.walk x m)) := by
      rcases m with _ | m
      · exact hw
      · rw [tail_walk_succ]; exact hmin m (by omega)
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with h | h
    · apply htail; rw [← M.rev_rev (M.walk x m), h]; exact h2
    · apply htail; rw [← M.rev_rev (M.walk x m), h, M.rev_rev]; exact h1

/-! ### Averaging over faces -/

lemma orbit_symm {x y : M.D} : y ∈ orbitF M.succ x ↔ x ∈ orbitF M.succ y := by
  rw [mem_orbitF, mem_orbitF]; exact ⟨fun h => h.symm, fun h => h.symm⟩

lemma fs_of_mem {x y : M.D} (h : y ∈ orbitF M.succ x) : M.fs y = M.fs x := by
  unfold fs; rw [orbitF_eq _ h]

lemma fr_of_mem {x y : M.D} (h : y ∈ orbitF M.succ x) : M.fr y = M.fr x := by
  unfold fr; rw [orbitF_eq _ h]

/-- `Σ F = Σ_d (1/|f(d)|) Σ_{y ∈ f(d)} F y`. -/
lemma sum_avg (F : M.D → ℚ) :
    ∑ d, F d = ∑ d, (1 / (M.fs d : ℚ)) * ∑ y ∈ orbitF M.succ d, F y := by
  symm
  calc ∑ d, (1 / (M.fs d : ℚ)) * ∑ y ∈ orbitF M.succ d, F y
      = ∑ d, ∑ y, if y ∈ orbitF M.succ d then (1 / (M.fs d : ℚ)) * F y else 0 := by
        refine sum_congr rfl fun d _ => ?_
        rw [sum_ite_mem, univ_inter, mul_sum]
    _ = ∑ y, ∑ d, if y ∈ orbitF M.succ d then (1 / (M.fs d : ℚ)) * F y else 0 := sum_comm
    _ = ∑ y, F y * ∑ d ∈ orbitF M.succ y, 1 / (M.fs d : ℚ) := by
        refine sum_congr rfl fun y _ => ?_
        rw [mul_sum, ← univ_inter (orbitF M.succ y), ← sum_ite_mem]
        refine sum_congr rfl fun d _ => ?_
        by_cases h : y ∈ orbitF M.succ d
        · rw [if_pos h, if_pos ((orbit_symm M).mp h)]; ring
        · rw [if_neg h, if_neg (fun h' => h ((orbit_symm M).mpr h'))]
    _ = ∑ y, F y := by
        refine sum_congr rfl fun y _ => ?_
        have : ∑ d ∈ orbitF M.succ y, 1 / (M.fs d : ℚ) = 1 := sum_orbit_one M.succ y
        rw [this, mul_one]

/-- Face-local comparison. -/
lemma sum_le_of_faces (F G : M.D → ℚ)
    (h : ∀ d, ∑ y ∈ orbitF M.succ d, F y ≤ ∑ y ∈ orbitF M.succ d, G y) :
    ∑ d, F d ≤ ∑ d, G d := by
  rw [sum_avg M F, sum_avg M G]
  refine sum_le_sum fun d _ => ?_
  have : (0 : ℚ) ≤ 1 / (M.fs d : ℚ) := by positivity
  exact mul_le_mul_of_nonneg_left (h d) this

/-- Indicator. -/
def ind (p : Prop) : ℚ := if p then 1 else 0

lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split_ifs <;> norm_num

lemma ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split_ifs <;> norm_num

lemma ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  unfold ind; by_cases hp : p
  · rw [if_pos hp, if_pos (h hp)]
  · rw [if_neg hp]; split_ifs <;> norm_num

lemma ind_true {p : Prop} (h : p) : ind p = 1 := if_pos h

lemma ind_false {p : Prop} (h : ¬ p) : ind p = 0 := if_neg h

/-- Faces of a type constant on orbits: `Σ_{y ∈ f} ind(P y)/|f| = ind (P d)`. -/
lemma sum_orbit_ind (P : M.D → Prop) (hP : ∀ d y, y ∈ orbitF M.succ d → (P y ↔ P d)) (d : M.D) :
    ∑ y ∈ orbitF M.succ d, ind (P y) / (M.fs y : ℚ) = ind (P d) := by
  have e : ∀ y ∈ orbitF M.succ d, ind (P y) / (M.fs y : ℚ) = ind (P d) / (M.fs d : ℚ) := by
    intro y hy; rw [fs_of_mem M hy]; unfold ind; rw [propext (hP d y hy)]
  rw [sum_congr rfl e, sum_const, nsmul_eq_mul]
  have : (0 : ℚ) < M.fs d := by exact_mod_cast card_orbitF_pos M.succ d
  show ((orbitF M.succ d).card : ℚ) * _ = _
  unfold fs at this ⊢; field_simp

lemma sum_orbit3 {β : Type*} [AddCommMonoid β] (x : M.D) (h3 : M.fs x = 3) (f : M.D → β) :
    ∑ y ∈ orbitF M.succ x, f y = f x + (f (M.succ x) + f (M.succ (M.succ x))) := by
  obtain ⟨-, n1, n2, n21⟩ := orbit3 M.succ x h3
  rw [orbit3_eq M.succ x h3, sum_insert, sum_insert, sum_singleton]
  · simpa using n21.symm
  · simp only [mem_insert, mem_singleton, not_or]; exact ⟨n1.symm, n2.symm⟩

/-! ### Real corners of a face -/

/-- Real-tail darts of the face of `d`. -/
def Rf (d : M.D) : Finset M.D := (orbitF M.succ d).filter fun x => M.real (M.tail x)

lemma fr_eq_card (d : M.D) : M.fr d = (M.Rf d).card := rfl

lemma mem_orb_succ {d y : M.D} : M.succ y ∈ orbitF M.succ d ↔ y ∈ orbitF M.succ d := by
  rw [mem_orbitF, mem_orbitF]
  exact ⟨fun h => h.trans (Perm.SameCycle.refl _ _ |>.trans ⟨-1, by simp⟩),
    fun h => h.trans ⟨1, by simp⟩⟩

/-- If the real corners are closed under predecessor, they are all or nothing. -/
lemma rf_closed {d a : M.D} (ha : a ∈ M.Rf d)
    (hc : ∀ y ∈ orbitF M.succ d, M.succ y ∈ M.Rf d → y ∈ M.Rf d) : M.Rf d = orbitF M.succ d := by
  apply Subset.antisymm (filter_subset _ _)
  intro y hy
  have hya : M.succ.SameCycle y a := by
    have h1 := (mem_orbitF M.succ).mp hy
    have h2 := (mem_orbitF M.succ).mp (mem_filter.mp ha).1
    exact h1.symm.trans h2
  obtain ⟨n, hn⟩ := hya.exists_nat_pow_eq
  -- induct on `n`: `succ^n y ∈ Rf → y ∈ Rf`
  have key : ∀ n : ℕ, ∀ y ∈ orbitF M.succ d, (M.succ ^ n) y ∈ M.Rf d → y ∈ M.Rf d := by
    intro n
    induction n with
    | zero => intro y _ h; simpa using h
    | succ n ih =>
      intro y hy h
      rw [pow_succ, Perm.mul_apply] at h
      exact hc y hy (ih (M.succ y) (mem_orb_succ M |>.mpr hy) h)
  exact key n y hy (hn ▸ ha)

lemma succ_mem_rf_iff {d y : M.D} (hy : y ∈ orbitF M.succ d) :
    M.succ y ∈ M.Rf d ↔ M.real (M.head y) := by
  unfold Rf; rw [mem_filter, tail_succ]; exact ⟨fun h => h.2, fun h => ⟨mem_orb_succ M |>.mpr hy, h⟩⟩

/-- Inner darts of a face number `|f| − |R ∪ R⁻|`. -/
lemma card_inner (d : M.D) :
    ((orbitF M.succ d).filter (fun y => M.Inner y)).card + ((orbitF M.succ d).filter
      (fun y => M.real (M.tail y) ∨ M.real (M.head y))).card = M.fs d := by
  rw [← card_union_of_disjoint]
  · unfold fs; congr 1; ext y; rw [mem_union, mem_filter, mem_filter]; unfold Inner; tauto
  · rw [disjoint_filter]; intro y _ h; unfold Inner at h; tauto

lemma card_rr_ge {d : M.D} (h0 : 0 < M.fr d) (h1 : M.fr d < M.fs d) :
    M.fr d + 1 ≤ ((orbitF M.succ d).filter
      (fun y => M.real (M.tail y) ∨ M.real (M.head y))).card := by
  obtain ⟨a, ha⟩ : (M.Rf d).Nonempty := by rw [← card_pos]; exact h0
  have hne : ¬ ∀ y ∈ orbitF M.succ d, M.succ y ∈ M.Rf d → y ∈ M.Rf d := by
    intro hc; have := rf_closed M ha hc
    have : M.fr d = M.fs d := by rw [fr_eq_card, this]; rfl
    omega
  push_neg at hne
  obtain ⟨y, hy, hs, hyn⟩ := hne
  have hsub : insert y (M.Rf d) ⊆ (orbitF M.succ d).filter
      (fun y => M.real (M.tail y) ∨ M.real (M.head y)) := by
    intro x hx; rw [mem_insert] at hx
    rcases hx with rfl | hx
    · exact mem_filter.mpr ⟨hy, Or.inr ((succ_mem_rf_iff M hy).mp hs)⟩
    · have := mem_filter.mp hx; exact mem_filter.mpr ⟨this.1, Or.inl this.2⟩
  have := card_le_card hsub
  rw [card_insert_of_notMem hyn] at this
  rw [fr_eq_card]; exact this

lemma card_rr_one {d a : M.D} (ha : M.Rf d = {a}) (h2 : 2 ≤ M.fs d) :
    ((orbitF M.succ d).filter (fun y => M.real (M.tail y) ∨ M.real (M.head y))).card = 2 := by
  have haO : a ∈ orbitF M.succ d := (mem_filter.mp (ha ▸ mem_singleton_self a : a ∈ M.Rf d)).1
  have e : (orbitF M.succ d).filter (fun y => M.real (M.tail y) ∨ M.real (M.head y)) =
      {a, M.succ.symm a} := by
    ext y; simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hy, h | h⟩
      · left; have : y ∈ M.Rf d := mem_filter.mpr ⟨hy, h⟩
        rw [ha] at this; exact mem_singleton.mp this
      · right; have : M.succ y ∈ M.Rf d := (succ_mem_rf_iff M hy).mpr h
        rw [ha, mem_singleton] at this; rw [← this]; simp
    · rintro (rfl | rfl)
      · exact ⟨haO, Or.inl (mem_filter.mp (ha ▸ mem_singleton_self y : y ∈ M.Rf d)).2⟩
      · have hm : M.succ.symm a ∈ orbitF M.succ d := by
          rw [← mem_orb_succ M]; simpa using haO
        refine ⟨hm, Or.inr ?_⟩
        rw [← succ_mem_rf_iff M hm, ha]; simp
  rw [e, card_pair]
  intro h
  have : M.succ a = a := by conv_lhs => rw [h]
                            simp
  have h1 := pow_ne_self M.succ a (i := 1) (by norm_num) (by unfold fs at h2; rw [orbitF_eq _ haO]; omega)
  simp at h1; exact h1 this

/-- A property of darts of a face that propagates backwards along the face holds on all of it. -/
lemma orb_closed (P : M.D → Prop) {d a : M.D} (haO : a ∈ orbitF M.succ d) (ha : P a)
    (hc : ∀ y ∈ orbitF M.succ d, P (M.succ y) → P y) : ∀ y ∈ orbitF M.succ d, P y := by
  intro y hy
  have hya : M.succ.SameCycle y a :=
    ((mem_orbitF M.succ).mp hy).symm.trans ((mem_orbitF M.succ).mp haO)
  obtain ⟨n, hn⟩ := hya.exists_nat_pow_eq
  have key : ∀ n : ℕ, ∀ y ∈ orbitF M.succ d, P ((M.succ ^ n) y) → P y := by
    intro n
    induction n with
    | zero => intro y _ h; simpa using h
    | succ n ih =>
      intro y hy h
      rw [pow_succ, Perm.mul_apply] at h
      exact hc y hy (ih (M.succ y) (mem_orb_succ M |>.mpr hy) h)
  exact key n y hy (hn ▸ ha)

/-- A face with a real and a crossing corner has an `R→D` dart and a `D→R` dart. -/
lemma exists_rd_dr {d : M.D} (h0 : 0 < M.fr d) (h1 : M.fr d < M.fs d) :
    (∃ y ∈ orbitF M.succ d, M.real (M.tail y) ∧ ¬ M.real (M.head y)) ∧
    (∃ y ∈ orbitF M.succ d, ¬ M.real (M.tail y) ∧ M.real (M.head y)) := by
  obtain ⟨a, ha⟩ : (M.Rf d).Nonempty := by rw [← card_pos]; exact h0
  have haO := (mem_filter.mp ha).1
  obtain ⟨b, hbO, hb⟩ : ∃ b ∈ orbitF M.succ d, ¬ M.real (M.tail b) := by
    by_contra hc; push_neg at hc
    have : M.Rf d = orbitF M.succ d := filter_true_of_mem hc
    have : M.fr d = M.fs d := by rw [fr_eq_card, this]; rfl
    omega
  constructor
  · by_contra hc; push_neg at hc
    have := orb_closed M (fun y => ¬ M.real (M.tail y)) hbO hb (fun y hy hs => by
      intro hr; exact hs (by rw [tail_succ]; exact hc y hy hr)) a haO
    exact this (mem_filter.mp ha).2
  · by_contra hc; push_neg at hc
    have := orb_closed M (fun y => M.real (M.tail y)) haO (mem_filter.mp ha).2 (fun y hy hs => by
      by_contra hr; exact hc y hy hr (by rw [← tail_succ]; exact hs)) b hbO
    exact hb this

/-! ### Face types -/

/-- Face type by size and number of real corners. -/
def Ty (s r : ℕ) (d : M.D) : Prop := M.fs d = s ∧ M.fr d = r
/-- Large faces: size plus real corners at least `6`. -/
def Lg (d : M.D) : Prop := 6 ≤ M.fs d + M.fr d
/-- Trail ends: inner darts outside `Q0` cells. -/
def TE (d : M.D) : Prop := M.Inner d ∧ ¬ M.Q0 d

lemma fr_le_fs (d : M.D) : M.fr d ≤ M.fs d := card_filter_le _ _

lemma classify (h3 : M.Faces3) (d : M.D) :
    M.Ty 3 0 d ∨ M.Ty 3 1 d ∨ M.Ty 3 2 d ∨ M.Ty 4 0 d ∨ M.Ty 4 1 d ∨ M.Ty 5 0 d ∨ M.Lg d := by
  have := h3 d; have := fr_le_fs M d
  unfold Ty Lg; unfold fs at *; omega

lemma ty_of_mem {s r : ℕ} {x y : M.D} (h : y ∈ orbitF M.succ x) : M.Ty s r y ↔ M.Ty s r x := by
  unfold Ty; rw [fs_of_mem M h, fr_of_mem M h]

lemma lg_of_mem {x y : M.D} (h : y ∈ orbitF M.succ x) : M.Lg y ↔ M.Lg x := by
  unfold Lg; rw [fs_of_mem M h, fr_of_mem M h]

lemma q0_iff_ty (d : M.D) : M.Q0 d ↔ M.Ty 4 0 d := Iff.rfl

/-- Number of inner darts in the face of `d`. -/
def nI (d : M.D) : ℕ := ((orbitF M.succ d).filter (fun y => M.Inner y)).card

lemma nI_fr0 {d : M.D} (h : M.fr d = 0) : M.nI d = M.fs d := by
  have := card_inner M d
  have e : ((orbitF M.succ d).filter
      (fun y => M.real (M.tail y) ∨ M.real (M.head y))).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro y hy hc
    have h0 := M.fr_eq_zero.mp h
    rcases hc with hc | hc
    · exact h0 y hy hc
    · rw [← tail_succ] at hc; exact h0 _ (mem_orb_succ M |>.mpr hy) hc
  unfold nI; omega

lemma nI_le {d : M.D} (h0 : 0 < M.fr d) (h1 : M.fr d < M.fs d) : M.nI d + M.fr d + 1 ≤ M.fs d := by
  have := card_inner M d; have := card_rr_ge M h0 h1; unfold nI; omega

lemma nI_fr1 {d : M.D} (h : M.fr d = 1) (h2 : 2 ≤ M.fs d) : M.nI d + 2 = M.fs d := by
  obtain ⟨a, ha⟩ := card_eq_one.mp (show (M.Rf d).card = 1 from h)
  have := card_inner M d; have := card_rr_one M ha h2; unfold nI; omega

/-! ### Bounding edges of trails -/

lemma pred_eq (x : M.D) : M.succ.symm x = M.rev (M.rot.symm x) := by
  apply M.succ.injective; rw [Equiv.apply_symm_apply, succ_apply, M.rev_rev, Equiv.apply_symm_apply]

lemma succ_pred (x : M.D) : M.succ (M.succ.symm x) = x := Equiv.apply_symm_apply _ _

lemma head_pred (x : M.D) : M.head (M.succ.symm x) = M.tail x := by
  rw [← tail_succ, succ_pred]

lemma own_pred {k : ℕ} (hl : M.Local k) (x : M.D) (hx : ¬ M.real (M.tail x)) :
    M.own (M.succ.symm x) = M.own (M.rot x) := by
  rw [pred_eq, M.own_rev]
  have h := hl.straight (M.rot.symm x) (by rw [← M.tail_rot, Equiv.apply_symm_apply]; exact hx)
  rw [Equiv.apply_symm_apply] at h; exact h.symm

/-- Owner after `x` on its face. -/
def Bp (x : M.D) : M.E := M.own (M.succ x)
/-- Owner before `x` on its face. -/
def Bm (x : M.D) : M.E := M.own (M.succ.symm x)

lemma B_rev {k : ℕ} (hl : M.Local k) {d : M.D} (hd : M.Inner d) :
    M.Bp (M.rev d) = M.Bm d ∧ M.Bm (M.rev d) = M.Bp d := by
  unfold Bp Bm
  constructor
  · rw [succ_apply, M.rev_rev, own_pred M hl d hd.1]
  · rw [own_pred M hl _ (by show ¬ M.real (M.head d); exact hd.2), succ_apply]

lemma succ3_q0 {y : M.D} (h : M.Q0 y) : M.succ (M.succ (M.succ y)) = M.succ.symm y := by
  apply M.succ.injective; rw [succ_pred]; exact q0_succ4 M h

lemma B_opp {d : M.D} (hq : M.Q0 (M.rev d)) :
    M.Bp (M.opp d) = M.Bm (M.rev d) ∧ M.Bm (M.opp d) = M.Bp (M.rev d) := by
  unfold Bp Bm opp
  constructor
  · rw [succ3_q0 M hq]
  · rw [Equiv.symm_apply_apply]

lemma B_tau (hl : M.Local 3) {d : M.D} (hd : M.Inner d) :
    M.Bp (M.tau d) = M.Bm d ∧ M.Bm (M.tau d) = M.Bp d := by
  obtain ⟨r1, r2⟩ := B_rev M hl hd
  by_cases h1 : M.Q0 (M.rev d)
  · obtain ⟨o1, o2⟩ := B_opp M h1
    have i1 : M.Inner (M.opp d) := q0_inner M (q0_opp M h1)
    obtain ⟨s1, s2⟩ := B_rev M hl i1
    by_cases h2 : M.Q0 (M.rev (M.opp d))
    · have hτ : M.tau d = M.rev (M.opp (M.opp d)) := by
        unfold tau; rw [if_neg (not_not.mpr h1), if_neg (not_not.mpr h2)]
      obtain ⟨p1, p2⟩ := B_opp M h2
      have i2 : M.Inner (M.opp (M.opp d)) := q0_inner M (q0_opp M h2)
      obtain ⟨u1, u2⟩ := B_rev M hl i2
      rw [hτ, u1, u2, p1, p2, s1, s2, o1, o2, r1, r2]; exact ⟨rfl, rfl⟩
    · have hτ : M.tau d = M.rev (M.opp d) := by
        unfold tau; rw [if_neg (not_not.mpr h1), if_pos h2]
      rw [hτ, s1, s2, o1, o2, r1, r2]; exact ⟨rfl, rfl⟩
  · have hτ : M.tau d = M.rev d := by unfold tau; rw [if_pos h1]
    rw [hτ]; exact ⟨r1, r2⟩

lemma strt_pred (d : M.D) : M.strt (M.succ.symm d) = M.succ (M.rev d) := by
  unfold strt; rw [pred_eq, M.rev_rev, succ_apply, M.rev_rev]
  congr 1; exact Equiv.apply_symm_apply _ _

/-- The bounding edge `Bm d` runs straight from the corner before `d` to the corner after
`τ d`. -/
lemma walk_tau (hl : M.Local 3) {d : M.D} (hd : M.Inner d) :
    ∃ m, 0 < m ∧ (∀ i < m, ¬ M.real (M.head (M.walk (M.succ.symm d) i))) ∧
      M.walk (M.succ.symm d) m = M.succ (M.tau d) := by
  have w1 : M.walk (M.succ.symm d) 1 = M.succ (M.rev d) := by
    rw [walk_succ, walk_zero, strt_pred]
  have h0 : ¬ M.real (M.head (M.walk (M.succ.symm d) 0)) := by
    rw [walk_zero, head_pred]; exact hd.1
  by_cases h1 : M.Q0 (M.rev d)
  · have e2 : M.succ (M.rev (M.opp d)) = M.strt (M.succ (M.rev d)) := by
      have := succ_rev_opp M (M.rev d); rwa [M.rev_rev] at this
    have w2 : M.walk (M.succ.symm d) 2 = M.succ (M.rev (M.opp d)) := by
      rw [walk_succ, w1, e2]
    have h1' : ¬ M.real (M.head (M.walk (M.succ.symm d) 1)) := by
      rw [w1, ← tail_succ]; exact q0_tail M (q0_succ M (q0_succ M h1))
    by_cases h2 : M.Q0 (M.rev (M.opp d))
    · have hτ : M.tau d = M.rev (M.opp (M.opp d)) := by
        unfold tau; rw [if_neg (not_not.mpr h1), if_neg (not_not.mpr h2)]
      have e3 : M.succ (M.rev (M.opp (M.opp d))) = M.strt (M.succ (M.rev (M.opp d))) := by
        have := succ_rev_opp M (M.rev (M.opp d)); rwa [M.rev_rev] at this
      have h2' : ¬ M.real (M.head (M.walk (M.succ.symm d) 2)) := by
        rw [w2, ← tail_succ]; exact q0_tail M (q0_succ M (q0_succ M h2))
      refine ⟨3, by norm_num, fun i hi => ?_, by rw [walk_succ, w2, ← e3, hτ]⟩
      interval_cases i
      · exact h0
      · exact h1'
      · exact h2'
    · have hτ : M.tau d = M.rev (M.opp d) := by
        unfold tau; rw [if_neg (not_not.mpr h1), if_pos h2]
      refine ⟨2, by norm_num, fun i hi => ?_, by rw [w2, hτ]⟩
      interval_cases i
      · exact h0
      · exact h1'
  · have hτ : M.tau d = M.rev d := by unfold tau; rw [if_pos h1]
    refine ⟨1, by norm_num, fun i hi => ?_, by rw [w1, hτ]⟩
    interval_cases i; exact h0

lemma corner_ne (hl : M.Local 3) {d : M.D} (hd : M.Inner d) :
    M.tail (M.succ.symm d) ≠ M.head (M.succ (M.tau d)) := by
  obtain ⟨m, hm0, hm, hw⟩ := walk_tau M hl hd
  have := walk_ne M hl (M.succ.symm d) m hm 0 m (Nat.zero_le _) le_rfl (Or.inl hm0)
  rwa [walk_zero, hw] at this

/-! ### Triangles -/

lemma pred_of_fs3 {d : M.D} (h : M.fs d = 3) : M.succ.symm d = M.succ (M.succ d) := by
  apply M.succ.injective; rw [succ_pred]; exact ((orbit3 M.succ d h).1).symm

lemma head_succ_fs3 {d : M.D} (h : M.fs d = 3) : M.head (M.succ d) = M.tail (M.succ.symm d) := by
  rw [pred_of_fs3 M h, tail_succ]

lemma tri_corner_real {d : M.D} (h : M.Ty 3 1 d) (hd : M.Inner d) :
    M.real (M.tail (M.succ.symm d)) := by
  by_contra hc
  have : M.fr d = 0 := by
    rw [fr_eq_zero, orbit3_eq M.succ d h.1]
    intro y hy; simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact hd.1
    · rw [tail_succ]; exact hd.2
    · rw [← pred_of_fs3 M h.1]; exact hc
  rw [h.2] at this; exact absurd this (by norm_num)

lemma mem_dumOf {e : M.E} {x : M.D} (hx : ¬ M.real (M.tail x)) (ho : M.own x = e) :
    M.tail x ∈ M.dumOf e := by
  unfold dumOf; simp only [mem_filter, mem_univ, true_and]; exact ⟨hx, x, rfl, ho⟩

lemma Bp_ne_Bm_T0 {k : ℕ} (hl : M.Local k) {d : M.D} (h : M.Ty 3 0 d) : M.Bp d ≠ M.Bm d := by
  unfold Bp Bm
  rw [pred_of_fs3 M h.1, succ_apply M (M.succ d)]
  have hx : ¬ M.real (M.tail (M.rev (M.succ d))) := by
    show ¬ M.real (M.head (M.succ d))
    rw [← tail_succ]; exact (M.fr_eq_zero.mp h.2) _ (pow_mem_orbitF M.succ d 2)
  have := hl.alt _ hx
  rw [M.own_rev] at this; exact this.symm

lemma Bp_ne_Bm_T1 {k : ℕ} (hl : M.Local k) {d : M.D} (h : M.Ty 3 1 d) (hd : M.Inner d) :
    M.Bm d ≠ M.Bp d := by
  intro he
  have hv := tri_corner_real M h hd
  have := hl.real_inj (M.succ.symm d) (M.rev (M.succ d)) hv
    (by show _ = M.head (M.succ d); rw [head_succ_fs3 M h.1]) (by rw [M.own_rev]; exact he)
  have h1 : M.head (M.succ.symm d) = M.head (M.rev (M.succ d)) := by rw [this]
  rw [head_pred, head_rev, tail_succ] at h1
  exact hl.noloop d h1

/-- No trail joins two `T0` cells. -/
lemma no_T0T0 (hl : M.Local 3) {d : M.D} (hd : M.Inner d) (h : M.Ty 3 0 d)
    (h' : M.Ty 3 0 (M.tau d)) : False := by
  obtain ⟨b1, b2⟩ := B_tau M hl hd
  have hτi := (tau_spec M hl hd).1
  have hne := Bp_ne_Bm_T0 M hl h
  have w1m : M.tail (M.succ.symm d) ∈ M.dumOf (M.Bm d) :=
    mem_dumOf M ((M.fr_eq_zero.mp h.2) _ (by rw [pred_of_fs3 M h.1]; exact pow_mem_orbitF M.succ d 2)) rfl
  have w1p : M.tail (M.succ.symm d) ∈ M.dumOf (M.Bp d) := by
    have hx : ¬ M.real (M.tail (M.rev (M.succ d))) := by
      show ¬ M.real (M.head (M.succ d)); rw [head_succ_fs3 M h.1]
      exact (M.fr_eq_zero.mp h.2) _ (by rw [pred_of_fs3 M h.1]; exact pow_mem_orbitF M.succ d 2)
    have := mem_dumOf M hx (e := M.Bp d) (by rw [M.own_rev]; rfl)
    rwa [show M.tail (M.rev (M.succ d)) = M.tail (M.succ.symm d) from head_succ_fs3 M h.1] at this
  have hz : ∀ y ∈ orbitF M.succ (M.tau d), ¬ M.real (M.tail y) := M.fr_eq_zero.mp h'.2
  have w2p : M.tail (M.succ.symm (M.tau d)) ∈ M.dumOf (M.Bp d) := by
    rw [← b2]; exact mem_dumOf M (hz _ (by rw [pred_of_fs3 M h'.1]; exact pow_mem_orbitF M.succ _ 2)) rfl
  have w2m : M.tail (M.succ.symm (M.tau d)) ∈ M.dumOf (M.Bm d) := by
    rw [← b1, ← head_succ_fs3 M h'.1]
    exact mem_dumOf M (x := M.rev (M.succ (M.tau d))) (by
      show ¬ M.real (M.head (M.succ (M.tau d))); rw [head_succ_fs3 M h'.1]
      exact hz _ (by rw [pred_of_fs3 M h'.1]; exact pow_mem_orbitF M.succ _ 2))
      (by rw [M.own_rev]; rfl)
  have hw : M.tail (M.succ.symm d) ≠ M.tail (M.succ.symm (M.tau d)) := by
    rw [← head_succ_fs3 M h'.1]; exact corner_ne M hl hd
  have := hl.once _ _ hne
  have h2 : 2 ≤ (M.dumOf (M.Bp d) ∩ M.dumOf (M.Bm d)).card := by
    rw [← card_pair hw]
    apply card_le_card
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_inter.mpr ⟨w1p, w1m⟩
    · exact mem_inter.mpr ⟨w2p, w2m⟩
  omega

/-- No trail joins a `T1` cell to a `T0` cell. -/
lemma no_T1T0 (hl : M.Local 3) {d : M.D} (hd : M.Inner d) (h : M.Ty 3 1 d)
    (h' : M.Ty 3 0 (M.tau d)) : False := by
  obtain ⟨b1, b2⟩ := B_tau M hl hd
  have hne := Bp_ne_Bm_T1 M hl h hd
  have hv := tri_corner_real M h hd
  have hdis := hl.adj _ _ hne ⟨M.succ.symm d, M.rev (M.succ d), hv,
    by show _ = M.head (M.succ d); rw [head_succ_fs3 M h.1], rfl, by rw [M.own_rev]; rfl⟩
  have hz : ∀ y ∈ orbitF M.succ (M.tau d), ¬ M.real (M.tail y) := M.fr_eq_zero.mp h'.2
  have w2p : M.tail (M.succ.symm (M.tau d)) ∈ M.dumOf (M.Bp d) := by
    rw [← b2]; exact mem_dumOf M (hz _ (by rw [pred_of_fs3 M h'.1]; exact pow_mem_orbitF M.succ _ 2)) rfl
  have w2m : M.tail (M.succ.symm (M.tau d)) ∈ M.dumOf (M.Bm d) := by
    rw [← b1, ← head_succ_fs3 M h'.1]
    exact mem_dumOf M (x := M.rev (M.succ (M.tau d))) (by
      show ¬ M.real (M.head (M.succ (M.tau d))); rw [head_succ_fs3 M h'.1]
      exact hz _ (by rw [pred_of_fs3 M h'.1]; exact pow_mem_orbitF M.succ _ 2))
      (by rw [M.own_rev]; rfl)
  exact disjoint_left.mp hdis w2m w2p

/-- Distinct crossed owners never join the same two real vertices. -/
def NoParX : Prop :=
  ∀ x y x' y' : M.D, M.real (M.tail x) → M.real (M.tail y) → M.tail x ≠ M.tail y →
    M.tail x' = M.tail x → M.tail y' = M.tail y → M.own y = M.own x → M.own y' = M.own x' →
    M.own x ≠ M.own x' → (M.dumOf (M.own x)).Nonempty → (M.dumOf (M.own x')).Nonempty → False

/-- No trail joins two `T1` cells (no empty lens of crossed parallel edges). -/
lemma no_T1T1 (hl : M.Local 3) (hp : M.NoParX) {d : M.D} (hd : M.Inner d) (h : M.Ty 3 1 d)
    (h' : M.Ty 3 1 (M.tau d)) : False := by
  obtain ⟨b1, b2⟩ := B_tau M hl hd
  have hτi := (tau_spec M hl hd).1
  have hne := Bp_ne_Bm_T1 M hl h hd
  have hv := tri_corner_real M h hd
  have hv' := tri_corner_real M h' hτi
  have hvv : M.tail (M.succ.symm d) ≠ M.tail (M.succ.symm (M.tau d)) := by
    rw [← head_succ_fs3 M h'.1]; exact corner_ne M hl hd
  refine hp (M.succ.symm d) (M.rev (M.succ (M.tau d))) (M.rev (M.succ d)) (M.succ.symm (M.tau d))
    hv (by show M.real (M.head (M.succ (M.tau d))); rw [head_succ_fs3 M h'.1]; exact hv')
    (by show _ ≠ M.head (M.succ (M.tau d)); rw [head_succ_fs3 M h'.1]; exact hvv)
    (by show M.head (M.succ d) = _; rw [head_succ_fs3 M h.1])
    (by show _ = M.head (M.succ (M.tau d)); rw [head_succ_fs3 M h'.1])
    (by rw [M.own_rev]; exact b1) (by rw [M.own_rev]; exact b2) (by rw [M.own_rev]; exact hne) ?_ ?_
  · refine ⟨M.tail d, ?_⟩
    have := mem_dumOf M (x := M.rev (M.succ.symm d)) (e := M.Bm d)
      (by show ¬ M.real (M.head (M.succ.symm d)); rw [head_pred]; exact hd.1) (by rw [M.own_rev]; rfl)
    rwa [show M.tail (M.rev (M.succ.symm d)) = M.tail d from head_pred M d] at this
  · rw [M.own_rev]
    refine ⟨M.head d, ?_⟩
    have := mem_dumOf M (x := M.succ d) (e := M.Bp d)
      (by rw [tail_succ]; exact hd.2) rfl
    rwa [tail_succ] at this

/-! ### Counting -/

/-- Number of faces of a type (as a sum over darts). -/
def cnt (P : M.D → Prop) : ℚ := ∑ d, ind (P d) / (M.fs d : ℚ)
/-- Ordered trail counts. -/
def NT (A B : M.D → Prop) : ℚ := ∑ d, ind (M.TE d ∧ A d ∧ B (M.tau d))
/-- Total size (darts plus real corners) of large faces. -/
def Sz : ℚ := ∑ d, ind (M.Lg d) * ((M.fs d : ℚ) + M.fr d) / (M.fs d : ℚ)

lemma fs_pos (d : M.D) : (0 : ℚ) < M.fs d := by exact_mod_cast card_orbitF_pos M.succ d

lemma sum_orbit_const (g : M.D → ℚ) (d : M.D) (hg : ∀ y ∈ orbitF M.succ d, g y = g d) :
    ∑ y ∈ orbitF M.succ d, g y / (M.fs y : ℚ) = g d := by
  have e : ∀ y ∈ orbitF M.succ d, g y / (M.fs y : ℚ) = g d / (M.fs d : ℚ) := by
    intro y hy; rw [fs_of_mem M hy, hg y hy]
  rw [sum_congr rfl e, sum_const, nsmul_eq_mul]
  have := fs_pos M d
  show ((orbitF M.succ d).card : ℚ) * _ = _
  unfold fs at this ⊢; field_simp

lemma ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := by unfold ind; rw [propext h]

lemma sum_inner_P (P : M.D → Prop) (d : M.D) (hP : ∀ y ∈ orbitF M.succ d, P y ↔ P d) :
    ∑ y ∈ orbitF M.succ d, ind (M.Inner y ∧ P y) = ind (P d) * M.nI d := by
  unfold nI
  rw [Finset.natCast_card_filter]
  rw [mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [ind_congr (and_congr_right' (hP y hy))]
  unfold ind; split_ifs <;> simp_all

lemma NT_symm (hl : M.Local 3) (A B : M.D → Prop) : M.NT A B = M.NT B A := by
  unfold NT
  have e : ∀ (A B : M.D → Prop), ∑ d, ind (M.TE d ∧ A d ∧ B (M.tau d)) =
      ∑ d ∈ univ.filter M.TE, ind (A d ∧ B (M.tau d)) := by
    intro A B; rw [sum_filter]; refine sum_congr rfl fun d _ => ?_
    unfold ind; split_ifs <;> simp_all
  rw [e, e]
  refine sum_nbij' M.tau M.tau ?_ ?_ ?_ ?_ ?_
  · intro d hd; simp only [mem_filter, mem_univ, true_and] at hd ⊢
    exact tau_spec M hl hd.1
  · intro d hd; simp only [mem_filter, mem_univ, true_and] at hd ⊢
    exact tau_spec M hl hd.1
  · intro d hd; simp only [mem_filter, mem_univ, true_and] at hd
    exact tau_tau M hd.2
  · intro d hd; simp only [mem_filter, mem_univ, true_and] at hd
    exact tau_tau M hd.2
  · intro d hd; simp only [mem_filter, mem_univ, true_and] at hd
    rw [tau_tau M hd.2]; exact ind_congr And.comm

lemma not_inner_T2 {d : M.D} (h : M.Ty 3 2 d) (hd : M.Inner d) : False := by
  have := nI_le M (d := d) (by rw [h.2]; norm_num) (by rw [h.1, h.2]; norm_num)
  have hpos : 0 < M.nI d := card_pos.mpr ⟨d, mem_filter.mpr ⟨self_mem_orbitF _ d, hd⟩⟩
  rw [h.1, h.2] at this; omega

/-- The far end of a trail from a `T1` cell is `Q1`, `P0` or large. -/
lemma tau_T1 (h3 : M.Faces3) (hl : M.Local 3) (hp : M.NoParX) {d : M.D} (hd : M.Inner d)
    (h : M.Ty 3 1 d) : M.Ty 4 1 (M.tau d) ∨ M.Ty 5 0 (M.tau d) ∨ M.Lg (M.tau d) := by
  obtain ⟨hi, hq⟩ := tau_spec M hl hd
  rcases classify M h3 (M.tau d) with c | c | c | c | c | c | c
  · exact (no_T1T0 M hl hd h c).elim
  · exact (no_T1T1 M hl hp hd h c).elim
  · exact (not_inner_T2 M c hi).elim
  · exact (hq c).elim
  · exact Or.inl c
  · exact Or.inr (Or.inl c)
  · exact Or.inr (Or.inr c)

lemma tau_T0 (h3 : M.Faces3) (hl : M.Local 3) {d : M.D} (hd : M.Inner d)
    (h : M.Ty 3 0 d) : M.Ty 4 1 (M.tau d) ∨ M.Ty 5 0 (M.tau d) ∨ M.Lg (M.tau d) := by
  obtain ⟨hi, hq⟩ := tau_spec M hl hd
  rcases classify M h3 (M.tau d) with c | c | c | c | c | c | c
  · exact (no_T0T0 M hl hd h c).elim
  · have hq' : ¬ M.Q0 d := fun h' => by rw [Q0, h.1] at h'; norm_num at h'
    have := no_T1T0 M hl hi c (by rw [tau_tau M hq']; exact h)
    exact this.elim
  · exact (not_inner_T2 M c hi).elim
  · exact (hq c).elim
  · exact Or.inl c
  · exact Or.inr (Or.inl c)
  · exact Or.inr (Or.inr c)

/-! ### Indicator bookkeeping -/

lemma ind3_le (t b1 b2 b3 : Prop) (h12 : ¬ (b1 ∧ b2)) (h13 : ¬ (b1 ∧ b3)) (h23 : ¬ (b2 ∧ b3)) :
    ind (t ∧ b1) + ind (t ∧ b2) + ind (t ∧ b3) ≤ ind t := by
  unfold ind; split_ifs <;> norm_num <;> tauto

lemma ind3_ge (t b1 b2 b3 : Prop) (h : t → b1 ∨ b2 ∨ b3) :
    ind t ≤ ind (t ∧ b1) + ind (t ∧ b2) + ind (t ∧ b3) := by
  unfold ind; split_ifs <;> norm_num <;> tauto

lemma ind2_le (t a b : Prop) (h : ¬ (a ∧ b)) : ind (t ∧ a) + ind (t ∧ b) ≤ ind (t ∧ (a ∨ b)) := by
  unfold ind; split_ifs <;> norm_num <;> tauto

lemma ind_and_le (t a : Prop) : ind (t ∧ a) ≤ ind t := ind_mono (fun h => h.1)

lemma ind4_le (t b1 b2 b3 b4 : Prop) (h12 : ¬ (b1 ∧ b2)) (h13 : ¬ (b1 ∧ b3)) (h14 : ¬ (b1 ∧ b4))
    (h23 : ¬ (b2 ∧ b3)) (h24 : ¬ (b2 ∧ b4)) (h34 : ¬ (b3 ∧ b4)) :
    ind (t ∧ b1) + ind (t ∧ b2) + ind (t ∧ b3) + ind (t ∧ b4) ≤ ind t := by
  have a1 := ind2_le t b1 b2 h12
  have a2 := ind2_le t (b1 ∨ b2) b3 (by tauto)
  have a3 := ind2_le t ((b1 ∨ b2) ∨ b3) b4 (by tauto)
  have a4 := ind_and_le t (((b1 ∨ b2) ∨ b3) ∨ b4)
  linarith

lemma ind5_le (t b1 b2 b3 b4 b5 : Prop) (h12 : ¬ (b1 ∧ b2)) (h13 : ¬ (b1 ∧ b3))
    (h14 : ¬ (b1 ∧ b4)) (h15 : ¬ (b1 ∧ b5)) (h23 : ¬ (b2 ∧ b3)) (h24 : ¬ (b2 ∧ b4))
    (h25 : ¬ (b2 ∧ b5)) (h34 : ¬ (b3 ∧ b4)) (h35 : ¬ (b3 ∧ b5)) (h45 : ¬ (b4 ∧ b5)) :
    ind (t ∧ b1) + ind (t ∧ b2) + ind (t ∧ b3) + ind (t ∧ b4) + ind (t ∧ b5) ≤ ind t := by
  have a1 := ind2_le t b1 b2 h12
  have a2 := ind2_le t (b1 ∨ b2) b3 (by
    rintro ⟨h | h, h3⟩; exacts [h13 ⟨h, h3⟩, h23 ⟨h, h3⟩])
  have a3 := ind2_le t ((b1 ∨ b2) ∨ b3) b4 (by
    rintro ⟨(h | h) | h, h4⟩; exacts [h14 ⟨h, h4⟩, h24 ⟨h, h4⟩, h34 ⟨h, h4⟩])
  have a4 := ind2_le t (((b1 ∨ b2) ∨ b3) ∨ b4) b5 (by
    rintro ⟨((h | h) | h) | h, h5⟩; exacts [h15 ⟨h, h5⟩, h25 ⟨h, h5⟩, h35 ⟨h, h5⟩, h45 ⟨h, h5⟩])
  have a5 := ind_and_le t ((((b1 ∨ b2) ∨ b3) ∨ b4) ∨ b5)
  linarith

lemma ex_ty {s r s' r' : ℕ} (h : s ≠ s' ∨ r ≠ r') (x : M.D) : ¬ (M.Ty s r x ∧ M.Ty s' r' x) := by
  unfold Ty; omega

lemma ex_lg {s r : ℕ} (h : s + r < 6) (x : M.D) : ¬ (M.Ty s r x ∧ M.Lg x) := by
  unfold Ty Lg; omega

lemma ex_lg' {s r : ℕ} (h : s + r < 6) (x : M.D) : ¬ (M.Lg x ∧ M.Ty s r x) := by
  unfold Ty Lg; omega

lemma NT_assoc (A B : M.D → Prop) :
    M.NT A B = ∑ d, ind ((M.TE d ∧ A d) ∧ B (M.tau d)) := by
  unfold NT; exact sum_congr rfl fun d _ => ind_congr and_assoc.symm

lemma ty_te_iff {s r : ℕ} (hs : s ≠ 4 ∨ r ≠ 0) (y : M.D) :
    (M.TE y ∧ M.Ty s r y) ↔ (M.Inner y ∧ M.Ty s r y) := by
  unfold TE; constructor
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; refine ⟨⟨h1, fun hq => ?_⟩, h2⟩
    unfold Q0 at hq; unfold Ty at h2; omega

lemma lg_te_iff (y : M.D) : (M.TE y ∧ M.Lg y) ↔ (M.Inner y ∧ M.Lg y) := by
  unfold TE; constructor
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; refine ⟨⟨h1, fun hq => ?_⟩, h2⟩
    unfold Q0 at hq; unfold Lg at h2; omega

/-- Per face: trail-end darts of a type number `ind · nI`. -/
lemma sum_te_ty {s r : ℕ} (hs : s ≠ 4 ∨ r ≠ 0) (d : M.D) :
    ∑ y ∈ orbitF M.succ d, ind (M.TE y ∧ M.Ty s r y) = ind (M.Ty s r d) * M.nI d := by
  rw [← sum_inner_P M (M.Ty s r) d (fun y hy => ty_of_mem M hy)]
  exact sum_congr rfl fun y _ => ind_congr (ty_te_iff M hs y)

lemma sum_te_lg (d : M.D) :
    ∑ y ∈ orbitF M.succ d, ind (M.TE y ∧ M.Lg y) = ind (M.Lg d) * M.nI d := by
  rw [← sum_inner_P M M.Lg d (fun y hy => lg_of_mem M hy)]
  exact sum_congr rfl fun y _ => ind_congr (lg_te_iff M y)

lemma cnt_eq_sum {s r : ℕ} (c : ℚ) : c * M.cnt (M.Ty s r) =
    ∑ d, c * ind (M.Ty s r d) / (M.fs d : ℚ) := by
  unfold cnt; rw [mul_sum]; exact sum_congr rfl fun d _ => by ring

lemma sum_cnt_face {s r : ℕ} (c : ℚ) (d : M.D) :
    ∑ y ∈ orbitF M.succ d, c * ind (M.Ty s r y) / (M.fs y : ℚ) = c * ind (M.Ty s r d) := by
  have := sum_orbit_const M (fun y => c * ind (M.Ty s r y)) d
    (fun y hy => by simp only [ind_congr (ty_of_mem M hy)])
  exact this

/-! ### The trail constraints of Goetze et al. -/

/-- (2.A) -/
lemma c2a (h3 : M.Faces3) (hl : M.Local 3) (hp : M.NoParX) :
    M.cnt (M.Ty 3 1) ≤ M.NT (M.Ty 3 1) (M.Ty 4 1) + M.NT (M.Ty 3 1) (M.Ty 5 0) +
      M.NT (M.Ty 3 1) M.Lg := by
  rw [NT_assoc, NT_assoc, NT_assoc, ← sum_add_distrib, ← sum_add_distrib]
  calc M.cnt (M.Ty 3 1) ≤ ∑ d, ind (M.TE d ∧ M.Ty 3 1 d) := by
        rw [show M.cnt (M.Ty 3 1) = 1 * M.cnt (M.Ty 3 1) by ring, cnt_eq_sum]
        refine sum_le_of_faces M _ _ fun d => ?_
        rw [sum_cnt_face, sum_te_ty M (by norm_num)]
        by_cases h : M.Ty 3 1 d
        · rw [ind_true h]; have := nI_fr1 M h.2 (by rw [h.1]; norm_num)
          rw [h.1] at this
          have : (M.nI d : ℚ) = 1 := by exact_mod_cast (by omega : M.nI d = 1)
          rw [this]
        · rw [ind_false h]; norm_num
    _ ≤ _ := by
        refine sum_le_sum fun d _ => ?_
        refine ind3_ge _ _ _ _ fun ⟨h1, h2⟩ => tau_T1 M h3 hl hp h1.1 h2

/-- (2.B) -/
lemma c2b (hl : M.Local 3) :
    M.NT (M.Ty 3 1) (M.Ty 4 1) + M.NT (M.Ty 4 1) (M.Ty 4 1) + M.NT (M.Ty 4 1) (M.Ty 3 0) +
      M.NT (M.Ty 4 1) (M.Ty 5 0) + M.NT (M.Ty 4 1) M.Lg ≤ 2 * M.cnt (M.Ty 4 1) := by
  rw [NT_symm M hl (M.Ty 3 1)]
  rw [NT_assoc, NT_assoc, NT_assoc, NT_assoc, NT_assoc, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib, ← sum_add_distrib]
  calc _ ≤ ∑ d, ind (M.TE d ∧ M.Ty 4 1 d) := by
        refine sum_le_sum fun d _ => ?_
        apply ind5_le <;> first
          | exact ex_ty M (by norm_num) _ | exact ex_lg M (by norm_num) _
    _ ≤ _ := by
        rw [cnt_eq_sum]
        refine sum_le_of_faces M _ _ fun d => ?_
        rw [sum_cnt_face, sum_te_ty M (by norm_num)]
        by_cases h : M.Ty 4 1 d
        · rw [ind_true h]; have := nI_fr1 M h.2 (by rw [h.1]; norm_num)
          rw [h.1] at this
          have : (M.nI d : ℚ) = 2 := by exact_mod_cast (by omega : M.nI d = 2)
          rw [this]; norm_num
        · rw [ind_false h]; norm_num

/-- (2.C) -/
lemma c2c (h3 : M.Faces3) (hl : M.Local 3) :
    3 * M.cnt (M.Ty 3 0) ≤ M.NT (M.Ty 3 0) (M.Ty 4 1) + M.NT (M.Ty 3 0) (M.Ty 5 0) +
      M.NT (M.Ty 3 0) M.Lg := by
  rw [NT_assoc, NT_assoc, NT_assoc, ← sum_add_distrib, ← sum_add_distrib]
  calc 3 * M.cnt (M.Ty 3 0) ≤ ∑ d, ind (M.TE d ∧ M.Ty 3 0 d) := by
        rw [cnt_eq_sum]
        refine sum_le_of_faces M _ _ fun d => ?_
        rw [sum_cnt_face, sum_te_ty M (by norm_num)]
        by_cases h : M.Ty 3 0 d
        · rw [ind_true h, nI_fr0 M h.2, h.1]; norm_num
        · rw [ind_false h]; norm_num
    _ ≤ _ := by
        refine sum_le_sum fun d _ => ?_
        refine ind3_ge _ _ _ _ fun ⟨h1, h2⟩ => tau_T0 M h3 hl h1.1 h2

/-- (2.D) -/
lemma c2d (hl : M.Local 3) :
    M.NT (M.Ty 3 0) (M.Ty 5 0) + M.NT (M.Ty 3 1) (M.Ty 5 0) + M.NT (M.Ty 4 1) (M.Ty 5 0) +
      M.NT (M.Ty 5 0) (M.Ty 5 0) + M.NT (M.Ty 5 0) M.Lg ≤ 5 * M.cnt (M.Ty 5 0) := by
  rw [NT_symm M hl (M.Ty 3 0), NT_symm M hl (M.Ty 3 1), NT_symm M hl (M.Ty 4 1)]
  rw [NT_assoc, NT_assoc, NT_assoc, NT_assoc, NT_assoc, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib, ← sum_add_distrib]
  calc _ ≤ ∑ d, ind (M.TE d ∧ M.Ty 5 0 d) := by
        refine sum_le_sum fun d _ => ?_
        apply ind5_le <;> first
          | exact ex_ty M (by norm_num) _ | exact ex_lg M (by norm_num) _
    _ ≤ _ := by
        rw [cnt_eq_sum]
        refine sum_le_sum fun d _ => ?_
        by_cases h : M.Ty 5 0 d
        · rw [ind_true h, h.1]; norm_num; exact ind_le_one _
        · rw [ind_false h, ind_false (fun h' => h h'.2)]; norm_num

/-- (5.A) -/
lemma c5a (hl : M.Local 3) :
    M.NT (M.Ty 3 1) M.Lg + M.NT (M.Ty 4 1) M.Lg + M.NT (M.Ty 3 0) M.Lg + M.NT (M.Ty 5 0) M.Lg +
      5 * M.cnt (M.Ty 4 2) ≤ M.Sz := by
  rw [NT_symm M hl (M.Ty 3 1), NT_symm M hl (M.Ty 4 1), NT_symm M hl (M.Ty 3 0),
    NT_symm M hl (M.Ty 5 0)]
  rw [NT_assoc, NT_assoc, NT_assoc, NT_assoc, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  have h1 : ∑ d, (ind ((M.TE d ∧ M.Lg d) ∧ M.Ty 3 1 (M.tau d)) +
      ind ((M.TE d ∧ M.Lg d) ∧ M.Ty 4 1 (M.tau d)) + ind ((M.TE d ∧ M.Lg d) ∧ M.Ty 3 0 (M.tau d)) +
      ind ((M.TE d ∧ M.Lg d) ∧ M.Ty 5 0 (M.tau d))) ≤ ∑ d, ind (M.TE d ∧ M.Lg d) := by
    refine sum_le_sum fun d _ => ?_
    apply ind4_le <;> exact ex_ty M (by norm_num) _
  have h2 : ∑ d, ind (M.TE d ∧ M.Lg d) + 5 * M.cnt (M.Ty 4 2) ≤ M.Sz := by
    rw [cnt_eq_sum, ← sum_add_distrib]
    unfold Sz
    refine sum_le_of_faces M _ _ fun d => ?_
    rw [sum_add_distrib, sum_cnt_face, sum_te_lg]
    rw [sum_orbit_const M (fun y => ind (M.Lg y) * ((M.fs y : ℚ) + M.fr y)) d (fun y hy => by
      simp only [ind_congr (lg_of_mem M hy), fs_of_mem M hy, fr_of_mem M hy])]
    have hnI : M.nI d ≤ M.fs d := card_filter_le _ _
    by_cases hq : M.Ty 4 2 d
    · have hL : M.Lg d := by unfold Lg; rw [hq.1, hq.2]
      have := nI_le M (d := d) (by rw [hq.2]; norm_num) (by rw [hq.1, hq.2]; norm_num)
      rw [hq.1, hq.2] at this
      rw [ind_true hq, ind_true hL, hq.1, hq.2]
      have : (M.nI d : ℚ) ≤ 1 := by exact_mod_cast (by omega : M.nI d ≤ 1)
      push_cast; linarith
    · rw [ind_false hq]
      by_cases hL : M.Lg d
      · rw [ind_true hL]
        have : (M.nI d : ℚ) ≤ M.fs d := by exact_mod_cast hnI
        have : (0 : ℚ) ≤ M.fr d := by positivity
        linarith
      · rw [ind_false hL]; norm_num
  linarith

/-! ### Global counts -/

/-- Real vertices, crossings, edges, uncrossed and crossed edges. -/
def nR : ℚ := ((univ.filter M.real).card : ℚ)
def nX : ℚ := ((univ.filter fun w => ¬ M.real w).card : ℚ)
def nE : ℚ := (Fintype.card M.E : ℚ)
def E0 : ℚ := ((univ.filter fun e => M.dumOf e = ∅).card : ℚ)
def Ex : ℚ := ((univ.filter fun e => M.dumOf e ≠ ∅).card : ℚ)

lemma c9a : M.Ex + M.E0 = M.nE := by
  unfold Ex E0 nE
  have := card_filter_add_card_filter_not (s := (univ : Finset M.E)) (fun e => M.dumOf e = ∅)
  rw [card_univ] at this
  rw [← this]; push_cast; simp only [ne_eq]; ring

lemma card_dummy_darts {k : ℕ} (hl : M.Local k) :
    ((univ.filter fun d => ¬ M.real (M.tail d)).card : ℚ) = 4 * M.nX := by
  have hX : (univ.filter fun d => ¬ M.real (M.tail d)).card =
      4 * (univ.filter fun w => ¬ M.real w).card := by
    rw [card_eq_sum_card_fiberwise (f := M.tail) (t := univ.filter fun w => ¬ M.real w)
      (fun d hd => by simpa using hd)]
    rw [sum_congr rfl (g := fun _ => 4), sum_const, smul_eq_mul, mul_comm]
    intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    obtain ⟨d, rfl⟩ := hl.dummy_used w hw
    rw [← hl.deg4 d hw]
    congr 1; ext d'; simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hw, h⟩
  unfold nX; rw [hX]; push_cast; ring

lemma card_real_darts' {k : ℕ} (hl : M.Local k) :
    ((univ.filter fun d => M.real (M.tail d)).card : ℚ) = 2 * M.nE := by
  unfold nE; rw [card_real_darts M hl]; push_cast; ring

/-- Real-tail darts whose owner satisfies `P` number `2 · #{e | P e}`. -/
lemma card_real_own {k : ℕ} (hl : M.Local k) (P : M.E → Prop) :
    (univ.filter fun d => M.real (M.tail d) ∧ P (M.own d)).card = 2 * (univ.filter P).card := by
  rw [card_eq_sum_card_fiberwise (f := M.own) (t := univ.filter P) (fun d hd => by
    simp at hd ⊢; exact hd.2)]
  rw [sum_congr rfl (g := fun _ => 2), sum_const, smul_eq_mul, mul_comm]
  intro e he
  simp only [mem_filter, mem_univ, true_and] at he
  rw [← hl.ends e, filter_filter]
  congr 1; ext d; simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ he⟩, h2⟩

/-- `R→D` darts number `2 E×`. -/
lemma card_rd {k : ℕ} (hl : M.Local k) :
    ((univ.filter fun d => M.real (M.tail d) ∧ ¬ M.real (M.head d)).card : ℚ) = 2 * M.Ex := by
  have e : (univ.filter fun d => M.real (M.tail d) ∧ ¬ M.real (M.head d)) =
      univ.filter fun d => M.real (M.tail d) ∧ M.dumOf (M.own d) ≠ ∅ := by
    ext d; simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; refine ⟨h1, fun h => ?_⟩
      have := mem_dumOf M (x := M.rev d) h2 (M.own_rev d)
      rw [h] at this; exact absurd this (notMem_empty _)
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (rr_uncrossed M hl h1 h)⟩
  have h := card_real_own M hl (fun e => M.dumOf e ≠ ∅)
  have h2 : (univ.filter fun d => M.real (M.tail d) ∧ M.dumOf (M.own d) ≠ ∅).card =
      2 * (univ.filter fun e => M.dumOf e ≠ ∅).card := by convert h using 3; ext; simp
  rw [e, h2]; unfold Ex; push_cast; ring

lemma card_dr_eq_rd :
    (univ.filter fun d => ¬ M.real (M.tail d) ∧ M.real (M.head d)).card =
      (univ.filter fun d => M.real (M.tail d) ∧ ¬ M.real (M.head d)).card := by
  refine card_nbij' M.rev M.rev ?_ ?_ ?_ ?_
  · intro d hd; simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hd ⊢
    rw [head_rev]; exact ⟨hd.2, hd.1⟩
  · intro d hd; simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hd ⊢
    rw [head_rev]; exact ⟨hd.2, hd.1⟩
  · intro d _; exact M.rev_rev d
  · intro d _; exact M.rev_rev d

lemma card_rr_le {k : ℕ} (hl : M.Local k) :
    ((univ.filter fun d => M.real (M.tail d) ∧ M.real (M.head d)).card : ℚ) ≤ 2 * M.E0 := by
  have hsub : (univ.filter fun d => M.real (M.tail d) ∧ M.real (M.head d)) ⊆
      univ.filter fun d => M.real (M.tail d) ∧ M.dumOf (M.own d) = ∅ := by
    intro d hd; simp only [mem_filter, mem_univ, true_and] at hd ⊢
    exact ⟨hd.1, rr_uncrossed M hl hd.1 hd.2⟩
  have := card_le_card hsub
  have h := card_real_own M hl (fun e => M.dumOf e = ∅)
  have h2 : (univ.filter fun d => M.real (M.tail d) ∧ M.dumOf (M.own d) = ∅).card =
      2 * (univ.filter fun e => M.dumOf e = ∅).card := by convert h using 3; ext; simp
  rw [h2] at this
  unfold E0; exact_mod_cast this

/-- `Σ_d ind(real tail) = Σ_d fr/fs`. -/
lemma sum_fr {k : ℕ} (hl : M.Local k) :
    ∑ d, (M.fr d : ℚ) / (M.fs d : ℚ) = 2 * M.nE := by
  rw [← card_real_darts' M hl, Finset.natCast_card_filter,
    sum_avg M (fun d => if M.real (M.tail d) then (1 : ℚ) else 0)]
  refine sum_congr rfl fun d _ => ?_
  unfold fr; rw [Finset.natCast_card_filter]; ring

lemma nfaces_eq : (M.nfaces : ℚ) = ∑ d, 1 / (M.fs d : ℚ) := by
  unfold nfaces; rw [card_quot_eq_sum]; rfl

/-! ### Partition identities -/

lemma part_ident (h3 : M.Faces3) (d : M.D) :
    ((M.fs d : ℚ) + M.fr d) = ind (M.Lg d) * ((M.fs d : ℚ) + M.fr d) + 3 * ind (M.Ty 3 0 d) +
      4 * ind (M.Ty 3 1 d) + 5 * ind (M.Ty 3 2 d) + 4 * ind (M.Ty 4 0 d) + 5 * ind (M.Ty 4 1 d) +
      5 * ind (M.Ty 5 0 d) := by
  have h1 := h3 d; have h2 := fr_le_fs M d
  unfold ind Ty Lg; unfold fs at *
  generalize (orbitF M.succ d).card = a at *
  generalize M.fr d = b at *
  by_cases h6 : 6 ≤ a + b
  · rw [if_pos h6, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]; ring
  · rw [if_neg h6]
    have : a ≤ 5 := by omega
    interval_cases a <;> interval_cases b <;> first | (exfalso; omega) | norm_num

lemma part_one (h3 : M.Faces3) (d : M.D) :
    (1 : ℚ) = ind (M.Lg d) + ind (M.Ty 3 0 d) + ind (M.Ty 3 1 d) + ind (M.Ty 3 2 d) +
      ind (M.Ty 4 0 d) + ind (M.Ty 4 1 d) + ind (M.Ty 5 0 d) := by
  have h1 := h3 d; have h2 := fr_le_fs M d
  unfold ind Ty Lg; unfold fs at *
  generalize (orbitF M.succ d).card = a at *
  generalize M.fr d = b at *
  by_cases h6 : 6 ≤ a + b
  · rw [if_pos h6, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]; ring
  · rw [if_neg h6]
    have : a ≤ 5 := by omega
    interval_cases a <;> interval_cases b <;> first | (exfalso; omega) | norm_num

lemma cnt_nonneg (P : M.D → Prop) : 0 ≤ M.cnt P :=
  sum_nonneg fun d _ => div_nonneg (ind_nonneg _) (fs_pos M d).le

lemma NT_nonneg (A B : M.D → Prop) : 0 ≤ M.NT A B := sum_nonneg fun d _ => ind_nonneg _

/-- (5.B), from Euler's formula. -/
lemma c5b (he : M.Euler) (h3 : M.Faces3) (hl : M.Local 3) :
    M.Sz + 6 * M.nE + 6 * M.nX - 12 * M.cnt (M.Ty 3 0) - 6 * M.cnt (M.Ty 4 0) -
      6 * M.cnt (M.Ty 3 1) ≤ 30 * (M.nR - 2) := by
  set L := ∑ d, ind (M.Lg d) / (M.fs d : ℚ)
  have A : ∑ d, ((M.fs d : ℚ) + M.fr d) / (M.fs d : ℚ) = Fintype.card M.D + 2 * M.nE := by
    rw [← sum_fr M hl]
    rw [show (Fintype.card M.D : ℚ) = ∑ _d : M.D, (1 : ℚ) by simp, ← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    have := fs_pos M d; field_simp
  have A' : M.Sz + 3 * M.cnt (M.Ty 3 0) + 4 * M.cnt (M.Ty 3 1) + 5 * M.cnt (M.Ty 3 2) +
      4 * M.cnt (M.Ty 4 0) + 5 * M.cnt (M.Ty 4 1) + 5 * M.cnt (M.Ty 5 0) =
      ∑ d, ((M.fs d : ℚ) + M.fr d) / (M.fs d : ℚ) := by
    unfold Sz cnt; simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    conv_rhs => rw [part_ident M h3 d]
    ring
  have B : (M.nfaces : ℚ) = L + M.cnt (M.Ty 3 0) + M.cnt (M.Ty 3 1) + M.cnt (M.Ty 3 2) +
      M.cnt (M.Ty 4 0) + M.cnt (M.Ty 4 1) + M.cnt (M.Ty 5 0) := by
    rw [nfaces_eq]; unfold cnt; simp only [L, ← sum_add_distrib]
    refine sum_congr rfl fun d _ => ?_
    have h1 := part_one M h3 d
    rw [show (1 : ℚ) / M.fs d = (ind (M.Lg d) + ind (M.Ty 3 0 d) + ind (M.Ty 3 1 d) +
      ind (M.Ty 3 2 d) + ind (M.Ty 4 0 d) + ind (M.Ty 4 1 d) + ind (M.Ty 5 0 d)) / M.fs d by
      rw [← h1]]
    ring
  have C : 6 * L ≤ M.Sz := by
    simp only [L, mul_sum]; unfold Sz
    refine sum_le_sum fun d _ => ?_
    have hp := fs_pos M d
    by_cases h : M.Lg d
    · rw [ind_true h]; unfold Lg at h
      have : (6 : ℚ) ≤ M.fs d + M.fr d := by exact_mod_cast h
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hp]; linarith
    · rw [ind_false h]; simp
  have D : (Fintype.card M.D : ℚ) = 2 * M.nE + 4 * M.nX := by
    rw [← card_real_darts' M hl, ← card_dummy_darts M hl]
    have := card_filter_add_card_filter_not (s := (univ : Finset M.D))
      (fun d => M.real (M.tail d))
    rw [card_univ] at this; exact_mod_cast this.symm
  have W : (Fintype.card M.W : ℚ) = M.nR + M.nX := by
    unfold nR nX
    have := card_filter_add_card_filter_not (s := (univ : Finset M.W)) M.real
    rw [card_univ] at this; exact_mod_cast this.symm
  have E : (4 : ℚ) ≤ 2 * (Fintype.card M.W : ℚ) - Fintype.card M.D + 2 * M.nfaces := by
    unfold Euler at he; exact_mod_cast he
  have := cnt_nonneg M (M.Ty 3 2); have := cnt_nonneg M (M.Ty 4 1); have := cnt_nonneg M (M.Ty 5 0)
  linarith

lemma ind_or4_ge (b1 b2 b3 b4 : Prop) (h12 : ¬ (b1 ∧ b2)) (h13 : ¬ (b1 ∧ b3)) (h14 : ¬ (b1 ∧ b4))
    (h23 : ¬ (b2 ∧ b3)) (h24 : ¬ (b2 ∧ b4)) (h34 : ¬ (b3 ∧ b4)) :
    ind b1 + ind b2 + ind b3 + ind b4 ≤ ind (b1 ∨ b2 ∨ b3 ∨ b4) := by
  have := ind4_le (b1 ∨ b2 ∨ b3 ∨ b4) b1 b2 b3 b4 h12 h13 h14 h23 h24 h34
  rw [ind_congr (show ((b1 ∨ b2 ∨ b3 ∨ b4) ∧ b1) ↔ b1 by tauto),
    ind_congr (show ((b1 ∨ b2 ∨ b3 ∨ b4) ∧ b2) ↔ b2 by tauto),
    ind_congr (show ((b1 ∨ b2 ∨ b3 ∨ b4) ∧ b3) ↔ b3 by tauto),
    ind_congr (show ((b1 ∨ b2 ∨ b3 ∨ b4) ∧ b4) ↔ b4 by tauto)] at this
  exact this

lemma sum_pair_le (F : M.D → ℚ) (hF : ∀ y, 0 ≤ F y) {d y1 y2 : M.D}
    (h1 : y1 ∈ orbitF M.succ d) (h2 : y2 ∈ orbitF M.succ d) (h12 : y1 ≠ y2) :
    F y1 + F y2 ≤ ∑ y ∈ orbitF M.succ d, F y := by
  rw [← sum_pair h12]
  apply sum_le_sum_of_subset_of_nonneg
  · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
  · intro y _ _; exact hF y

/-- (6), outer darts. -/
lemma c6 (hl : M.Local 3) :
    2 * M.cnt (M.Ty 3 1) + 2 * M.cnt (M.Ty 4 1) + 2 * M.cnt (M.Ty 3 2) + 2 * M.cnt (M.Ty 4 2) ≤
      4 * M.Ex := by
  have G : ∑ d, (ind (M.real (M.tail d) ∧ ¬ M.real (M.head d)) +
      ind (¬ M.real (M.tail d) ∧ M.real (M.head d))) = 4 * M.Ex := by
    rw [sum_add_distrib]
    have e1 : ∑ d, ind (M.real (M.tail d) ∧ ¬ M.real (M.head d)) =
        ((univ.filter fun d => M.real (M.tail d) ∧ ¬ M.real (M.head d)).card : ℚ) := by
      rw [Finset.natCast_card_filter]
      refine sum_congr rfl fun d _ => ?_
      unfold ind; by_cases h : M.real (M.tail d) ∧ ¬ M.real (M.head d) <;> simp [h]
    have e2 : ∑ d, ind (¬ M.real (M.tail d) ∧ M.real (M.head d)) =
        ((univ.filter fun d => ¬ M.real (M.tail d) ∧ M.real (M.head d)).card : ℚ) := by
      rw [Finset.natCast_card_filter]
      refine sum_congr rfl fun d _ => ?_
      unfold ind; by_cases h : ¬ M.real (M.tail d) ∧ M.real (M.head d) <;> simp [h]
    rw [e1, e2, card_dr_eq_rd, card_rd M hl]; ring
  rw [← G, cnt_eq_sum, cnt_eq_sum, cnt_eq_sum, cnt_eq_sum, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_le_of_faces M _ _ fun d => ?_
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_cnt_face, sum_cnt_face, sum_cnt_face,
    sum_cnt_face]
  have hor := ind_or4_ge (M.Ty 3 1 d) (M.Ty 4 1 d) (M.Ty 3 2 d) (M.Ty 4 2 d)
    (ex_ty M (by norm_num) d) (ex_ty M (by norm_num) d) (ex_ty M (by norm_num) d)
    (ex_ty M (by norm_num) d) (ex_ty M (by norm_num) d) (ex_ty M (by norm_num) d)
  by_cases h : M.Ty 3 1 d ∨ M.Ty 4 1 d ∨ M.Ty 3 2 d ∨ M.Ty 4 2 d
  · rw [ind_true h] at hor
    have h0 : 0 < M.fr d ∧ M.fr d < M.fs d := by unfold Ty at h; omega
    obtain ⟨⟨y1, hy1, r1, n1⟩, ⟨y2, hy2, n2, r2⟩⟩ := exists_rd_dr M h0.1 h0.2
    have hne : y1 ≠ y2 := fun h => n2 (h ▸ r1)
    have := sum_pair_le M (fun y => ind (M.real (M.tail y) ∧ ¬ M.real (M.head y)) +
      ind (¬ M.real (M.tail y) ∧ M.real (M.head y)))
      (fun y => add_nonneg (ind_nonneg _) (ind_nonneg _)) hy1 hy2 hne
    rw [ind_true (p := M.real (M.tail y1) ∧ ¬ M.real (M.head y1)) ⟨r1, n1⟩,
      ind_true (p := ¬ M.real (M.tail y2) ∧ M.real (M.head y2)) ⟨n2, r2⟩] at this
    have := ind_nonneg (¬ M.real (M.tail y1) ∧ M.real (M.head y1))
    have := ind_nonneg (M.real (M.tail y2) ∧ ¬ M.real (M.head y2))
    linarith
  · rw [ind_false h] at hor
    have : 0 ≤ ∑ y ∈ orbitF M.succ d, (ind (M.real (M.tail y) ∧ ¬ M.real (M.head y)) +
      ind (¬ M.real (M.tail y) ∧ M.real (M.head y))) :=
      sum_nonneg fun y _ => add_nonneg (ind_nonneg _) (ind_nonneg _)
    linarith

/-- (7′), inner darts: `#inner = 4|X| − 2E×`. -/
lemma c7 (h3 : M.Faces3) (hl : M.Local 3) :
    M.NT (M.Ty 3 1) M.Lg + M.NT (M.Ty 4 1) M.Lg + M.NT (M.Ty 3 0) M.Lg + M.NT (M.Ty 5 0) M.Lg +
      3 * M.cnt (M.Ty 3 0) + M.cnt (M.Ty 3 1) + 4 * M.cnt (M.Ty 4 0) + 2 * M.cnt (M.Ty 4 1) +
      5 * M.cnt (M.Ty 5 0) ≤ 4 * M.nX - 2 * M.Ex := by
  rw [NT_symm M hl (M.Ty 3 1), NT_symm M hl (M.Ty 4 1), NT_symm M hl (M.Ty 3 0),
    NT_symm M hl (M.Ty 5 0)]
  rw [NT_assoc, NT_assoc, NT_assoc, NT_assoc, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  have h1 : ∑ d, (ind ((M.TE d ∧ M.Lg d) ∧ M.Ty 3 1 (M.tau d)) +
      ind ((M.TE d ∧ M.Lg d) ∧ M.Ty 4 1 (M.tau d)) + ind ((M.TE d ∧ M.Lg d) ∧ M.Ty 3 0 (M.tau d)) +
      ind ((M.TE d ∧ M.Lg d) ∧ M.Ty 5 0 (M.tau d))) ≤ ∑ d, ind (M.TE d ∧ M.Lg d) := by
    refine sum_le_sum fun d _ => ?_
    apply ind4_le <;> exact ex_ty M (by norm_num) _
  -- inner darts
  have G : ∑ d, ind (M.Inner d) = 4 * M.nX - 2 * M.Ex := by
    have e1 : ∑ d, ind (¬ M.real (M.tail d)) = 4 * M.nX := by
      rw [← card_dummy_darts M hl, Finset.natCast_card_filter]
      refine sum_congr rfl fun d _ => ?_
      unfold ind; by_cases h : M.real (M.tail d) <;> simp [h]
    have e2 : ∑ d, ind (¬ M.real (M.tail d) ∧ M.real (M.head d)) = 2 * M.Ex := by
      rw [← card_rd M hl, ← card_dr_eq_rd, Finset.natCast_card_filter]
      refine sum_congr rfl fun d _ => ?_
      unfold ind; by_cases h : ¬ M.real (M.tail d) ∧ M.real (M.head d) <;> simp [h]
    have e3 : ∀ d, ind (¬ M.real (M.tail d)) = ind (M.Inner d) +
        ind (¬ M.real (M.tail d) ∧ M.real (M.head d)) := by
      intro d; unfold ind Inner; split_ifs <;> norm_num <;> tauto
    rw [← e1, ← e2, ← sum_sub_distrib]
    exact sum_congr rfl fun d _ => by rw [e3]; ring
  have h2 : ∑ d, ind (M.TE d ∧ M.Lg d) + (3 * M.cnt (M.Ty 3 0) + M.cnt (M.Ty 3 1) +
      4 * M.cnt (M.Ty 4 0) + 2 * M.cnt (M.Ty 4 1) + 5 * M.cnt (M.Ty 5 0)) ≤ ∑ d, ind (M.Inner d) := by
    rw [cnt_eq_sum, show M.cnt (M.Ty 3 1) = 1 * M.cnt (M.Ty 3 1) by ring, cnt_eq_sum, cnt_eq_sum,
      cnt_eq_sum, cnt_eq_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_of_faces M _ _ fun d => ?_
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      sum_cnt_face, sum_cnt_face, sum_cnt_face, sum_cnt_face, sum_cnt_face, sum_te_lg]
    have eI : ∑ y ∈ orbitF M.succ d, ind (M.Inner y) = M.nI d := by
      unfold nI; rw [Finset.natCast_card_filter]
      refine sum_congr rfl fun y _ => ?_
      unfold ind; by_cases h : M.Inner y <;> simp [h]
    rw [eI]
    have hnI0 : (0 : ℚ) ≤ M.nI d := by positivity
    by_cases hL : M.Lg d
    · have n1 : ¬ M.Ty 3 0 d := fun h => by unfold Ty at h; unfold Lg at hL; omega
      have n2 : ¬ M.Ty 3 1 d := fun h => by unfold Ty at h; unfold Lg at hL; omega
      have n3 : ¬ M.Ty 4 0 d := fun h => by unfold Ty at h; unfold Lg at hL; omega
      have n4 : ¬ M.Ty 4 1 d := fun h => by unfold Ty at h; unfold Lg at hL; omega
      have n5 : ¬ M.Ty 5 0 d := fun h => by unfold Ty at h; unfold Lg at hL; omega
      rw [ind_true hL, ind_false n1, ind_false n2, ind_false n3, ind_false n4, ind_false n5]
      linarith
    · rw [ind_false hL]
      rcases classify M h3 d with c | c | c | c | c | c | c
      · have hn : M.nI d = 3 := by rw [nI_fr0 M c.2, c.1]
        simp only [ind, Ty, c.1, c.2, hn]; norm_num
      · have hn : M.nI d = 1 := by
          have := nI_fr1 M c.2 (by rw [c.1]; norm_num); rw [c.1] at this; omega
        simp only [ind, Ty, c.1, c.2, hn]; norm_num
      · simp only [ind, Ty, c.1, c.2]; norm_num
      · have hn : M.nI d = 4 := by rw [nI_fr0 M c.2, c.1]
        simp only [ind, Ty, c.1, c.2, hn]; norm_num
      · have hn : M.nI d = 2 := by
          have := nI_fr1 M c.2 (by rw [c.1]; norm_num); rw [c.1] at this; omega
        simp only [ind, Ty, c.1, c.2, hn]; norm_num
      · have hn : M.nI d = 5 := by rw [nI_fr0 M c.2, c.1]
        simp only [ind, Ty, c.1, c.2, hn]; norm_num
      · exact absurd c hL
  linarith

/-- Real corners of a face with three or four darts sit next to each other. -/
lemma noRDR {k : ℕ} (hl : M.Local k) (hf : M.Filled) {a : M.D} (h4 : M.fs a = 4)
    (r0 : M.real (M.tail a)) (r1 : ¬ M.real (M.tail (M.succ a)))
    (r2 : M.real (M.tail (M.succ (M.succ a)))) : False := by
  obtain ⟨-, -, n1, n2, n3, n21, -, -⟩ := orbit4 M.succ a h4
  by_cases hv : M.tail a = M.tail (M.succ (M.succ a))
  · have hx : ¬ M.real (M.tail (M.rev a)) := by
      show ¬ M.real (M.head a); rw [← tail_succ]; exact r1
    have hne : M.own (M.succ a) ≠ M.own a := by
      have := hl.alt (M.rev a) hx; rw [M.own_rev] at this; exact this
    have hdis := hl.adj _ _ hne.symm ⟨a, M.rev (M.succ a), r0,
      by show _ = M.head (M.succ a); rw [← tail_succ]; exact hv, rfl, M.own_rev _⟩
    have m1 : M.tail (M.succ a) ∈ M.dumOf (M.own a) := by
      have := mem_dumOf M hx (M.own_rev a)
      rwa [show M.tail (M.rev a) = M.tail (M.succ a) from (tail_succ M a).symm] at this
    have m2 : M.tail (M.succ a) ∈ M.dumOf (M.own (M.succ a)) := mem_dumOf M r1 rfl
    exact disjoint_left.mp hdis m1 m2
  · rcases hf a (M.succ (M.succ a)) ⟨2, by simp [pow_succ]⟩ r0 r2 hv with h | h
    · exact n1 (M.succ.injective h).symm |>.elim
    · exact n3 h

lemma rr_T2 {d : M.D} (h : M.Ty 3 2 d) :
    ∃ y ∈ orbitF M.succ d, M.real (M.tail y) ∧ M.real (M.head y) := by
  obtain ⟨-, ⟨y, hy, n, r⟩⟩ := exists_rd_dr M (d := d) (by rw [h.2]; norm_num)
    (by rw [h.1, h.2]; norm_num)
  have hs3 : M.fs y = 3 := by rw [fs_of_mem M hy]; exact h.1
  have hO : orbitF M.succ y = orbitF M.succ d := orbitF_eq _ hy
  refine ⟨M.succ y, apply_mem_orbitF _ hy, by rw [tail_succ]; exact r, ?_⟩
  by_contra hc
  rw [← tail_succ] at hc
  have hsub : M.Rf d ⊆ {M.succ y} := by
    intro x hx
    have hx' := mem_filter.mp hx
    rw [← hO, orbit3_eq M.succ y hs3] at hx'
    simp only [mem_insert, mem_singleton] at hx' ⊢
    rcases hx'.1 with rfl | rfl | rfl
    · exact absurd hx'.2 n
    · rfl
    · exact absurd hx'.2 hc
  have := card_le_card hsub
  rw [← fr_eq_card, h.2, card_singleton] at this; omega

lemma rr_Q2 {k : ℕ} (hl : M.Local k) (hf : M.Filled) {d : M.D} (h : M.Ty 4 2 d) :
    ∃ y ∈ orbitF M.succ d, M.real (M.tail y) ∧ M.real (M.head y) := by
  obtain ⟨-, ⟨y, hy, n, r⟩⟩ := exists_rd_dr M (d := d) (by rw [h.2]; norm_num)
    (by rw [h.1, h.2]; norm_num)
  set a := M.succ y
  have haO : a ∈ orbitF M.succ d := apply_mem_orbitF _ hy
  have ra : M.real (M.tail a) := by rw [tail_succ]; exact r
  have hs4 : M.fs a = 4 := by rw [fs_of_mem M haO]; exact h.1
  by_cases h1 : M.real (M.tail (M.succ a))
  · exact ⟨a, haO, ra, by rw [← tail_succ]; exact h1⟩
  · exfalso
    have h3y : M.succ (M.succ (M.succ a)) = y := by
      have := (orbit4 M.succ y (by have := fs_of_mem M hy; unfold fs at this; rw [this]; exact h.1)).1
      exact this
    by_cases h2 : M.real (M.tail (M.succ (M.succ a)))
    · exact noRDR M hl hf hs4 ra h1 h2
    · have hO : orbitF M.succ a = orbitF M.succ d := orbitF_eq _ haO
      have hsub : M.Rf d ⊆ {a} := by
        intro x hx
        have hx' := mem_filter.mp hx
        rw [← hO, (orbit4 M.succ a hs4).2.1] at hx'
        simp only [mem_insert, mem_singleton] at hx' ⊢
        rcases hx'.1 with rfl | rfl | rfl | rfl
        · rfl
        · exact absurd hx'.2 h1
        · exact absurd hx'.2 h2
        · rw [h3y] at hx'; exact absurd hx'.2 n
      have := card_le_card hsub
      rw [← fr_eq_card, h.2, card_singleton] at this; omega

/-- (9.B) -/
lemma c9b (hl : M.Local 3) (hf : M.Filled) :
    M.cnt (M.Ty 3 2) + M.cnt (M.Ty 4 2) ≤ 2 * M.E0 := by
  have G : ∑ d, ind (M.real (M.tail d) ∧ M.real (M.head d)) ≤ 2 * M.E0 := by
    refine le_trans (le_of_eq ?_) (card_rr_le M hl)
    rw [Finset.natCast_card_filter]
    refine sum_congr rfl fun d _ => ?_
    unfold ind; by_cases h : M.real (M.tail d) ∧ M.real (M.head d) <;> simp [h]
  refine le_trans ?_ G
  rw [show M.cnt (M.Ty 3 2) = 1 * M.cnt (M.Ty 3 2) by ring,
    show M.cnt (M.Ty 4 2) = 1 * M.cnt (M.Ty 4 2) by ring, cnt_eq_sum, cnt_eq_sum,
    ← sum_add_distrib]
  refine sum_le_of_faces M _ _ fun d => ?_
  rw [sum_add_distrib, sum_cnt_face, sum_cnt_face]
  have pick : ∀ y ∈ orbitF M.succ d, M.real (M.tail y) ∧ M.real (M.head y) →
      1 ≤ ∑ y ∈ orbitF M.succ d, ind (M.real (M.tail y) ∧ M.real (M.head y)) := by
    intro y hy hr
    rw [← ind_true hr]
    exact single_le_sum (f := fun y => ind (M.real (M.tail y) ∧ M.real (M.head y)))
      (fun y _ => ind_nonneg _) hy
  by_cases h2 : M.Ty 3 2 d
  · obtain ⟨y, hy, hr⟩ := rr_T2 M h2
    rw [ind_true h2, ind_false (fun h => ex_ty M (by norm_num) d ⟨h2, h⟩)]
    have := pick y hy hr; linarith
  · by_cases h4 : M.Ty 4 2 d
    · obtain ⟨y, hy, hr⟩ := rr_Q2 M hl hf h4
      rw [ind_false h2, ind_true h4]
      have := pick y hy hr; linarith
    · rw [ind_false h2, ind_false h4]; norm_num
      exact sum_nonneg fun y _ => ind_nonneg _

/-! ### The linear program -/

/-- The configuration inequality of Goetze et al. (sum of (3.A), (3.C), (3.D), (4.A), (4.B), (9.C)),
kept as an explicit hypothesis. -/
def ConfigC : Prop :=
  2 * M.NT (M.Ty 3 0) (M.Ty 5 0) + M.NT (M.Ty 4 1) (M.Ty 3 0) + M.cnt (M.Ty 3 1) +
    M.NT (M.Ty 5 0) (M.Ty 5 0) + M.NT (M.Ty 3 1) (M.Ty 5 0) - 4 * M.cnt (M.Ty 5 0) ≤
    2 * M.cnt (M.Ty 3 2)

/-- **3-planar density on maps from the LP** (Goetze–Hoffmann–Rutter–Ueckerdt, arXiv 2503.08365,
Figure 12, `|E|` column), given the configuration inequality. -/
theorem density3_of_config (he : M.Euler) (h3 : M.Faces3) (hl : M.Local 3) (hf : M.Filled)
    (hp : M.NoParX) (hC : M.ConfigC) : M.nE ≤ 11 / 2 * (M.nR - 2) := by
  have a := c2a M h3 hl hp
  have b := c2b M hl
  have c := c2c M h3 hl
  have d := c2d M hl
  have e := c5a M hl
  have f := c5b M he h3 hl
  have g := c6 M hl
  have i := c7 M h3 hl
  have j := c9a M
  have k := c9b M hl hf
  have s1 := NT_symm M hl (M.Ty 4 1) (M.Ty 3 0)
  unfold ConfigC at hC
  have := NT_nonneg M (M.Ty 3 1) (M.Ty 4 1); have := NT_nonneg M (M.Ty 3 1) (M.Ty 5 0)
  have := NT_nonneg M (M.Ty 3 1) M.Lg; have := NT_nonneg M (M.Ty 4 1) (M.Ty 4 1)
  have := NT_nonneg M (M.Ty 4 1) (M.Ty 3 0); have := NT_nonneg M (M.Ty 4 1) (M.Ty 5 0)
  have := NT_nonneg M (M.Ty 4 1) M.Lg; have := NT_nonneg M (M.Ty 3 0) (M.Ty 5 0)
  have := NT_nonneg M (M.Ty 3 0) M.Lg; have := NT_nonneg M (M.Ty 5 0) (M.Ty 5 0)
  have := NT_nonneg M (M.Ty 5 0) M.Lg; have := NT_nonneg M (M.Ty 3 0) (M.Ty 4 1)
  have := cnt_nonneg M (M.Ty 3 0); have := cnt_nonneg M (M.Ty 3 1)
  have := cnt_nonneg M (M.Ty 3 2); have := cnt_nonneg M (M.Ty 4 0)
  have := cnt_nonneg M (M.Ty 4 1); have := cnt_nonneg M (M.Ty 5 0)
  have := cnt_nonneg M (M.Ty 4 2)
  have : 0 ≤ M.E0 := by unfold E0; positivity
  have : 0 ≤ M.Ex := by unfold Ex; positivity
  have : 0 ≤ M.nX := by unfold nX; positivity
  linarith

end OMA.AlbertsonFoundations.Maps.PMap

#print axioms OMA.AlbertsonFoundations.Maps.PMap.density3_of_config
