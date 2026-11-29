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

end OMA.AlbertsonFoundations.Maps.PMap
