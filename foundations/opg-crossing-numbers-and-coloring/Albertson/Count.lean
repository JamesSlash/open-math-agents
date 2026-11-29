import Albertson.AckSteps

/-!
# Crossing-count toolkit

An *owner chain* is a sequence of darts `c₀, c₁, …, cₙ` that goes straight through crossings:
`c_{k+1} = rot² (rev c_k)` with `head c_k` a crossing.  All `c_k` have the same owner, the monotone
potential of that owner is strictly monotone along the chain, so the crossings
`head c₀, …, head c_{n−1}` (and `tail c₀` when it is a crossing) are pairwise distinct crossings of
the owner: `n (+1) ≤ k` under `Local k`.  Applied to the wedge: a wedge has at most `k − 1`
`0`-quadrilaterals (Ackerman: `j ≤ 4`), `k − 2` when the apex is a crossing.
-/

set_option linter.unusedSectionVars false

open Finset Classical Equiv
noncomputable section

universe u

namespace OMA.AlbertsonFoundations.Maps.PMap

open Discharge2

variable (M : PMap.{u})

/-- Owner chain of length `n`. -/
def OChain (c : ℕ → M.D) (n : ℕ) : Prop :=
  ∀ j < n, c (j + 1) = M.rot (M.rot (M.rev (c j))) ∧ ¬ M.real (M.head (c j))

variable {M}

lemma OChain.tail_succ {c : ℕ → M.D} {n : ℕ} (hc : M.OChain c n) {j : ℕ} (hj : j < n) :
    M.tail (c (j + 1)) = M.head (c j) := by
  rw [(hc j hj).1, M.tail_rot, M.tail_rot]; rfl

lemma OChain.own {k : ℕ} (hl : M.Local k) {c : ℕ → M.D} {n : ℕ} (hc : M.OChain c n) :
    ∀ j ≤ n, M.own (c j) = M.own (c 0) := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih => rw [(hc j (by omega)).1, hl.straight _ (hc j (by omega)).2, M.own_rev, ih (by omega)]

lemma OChain.up {k : ℕ} (hl : M.Local k) {c : ℕ → M.D} {n : ℕ} (hc : M.OChain c n)
    (t : M.W → ℚ) (hm : ∀ d, ¬ M.real (M.tail d) → M.own d = M.own (c 0) →
      (t (M.head d) - t (M.tail d)) * (t (M.head (M.rot (M.rot d))) - t (M.tail d)) < 0)
    (h0 : t (M.tail (c 0)) < t (M.head (c 0))) :
    ∀ j ≤ n, t (M.tail (c j)) < t (M.head (c j)) ∧ t (M.tail (c 0)) < t (M.head (c j)) ∧
      ∀ i < j, t (M.head (c i)) < t (M.head (c j)) := by
  intro j hj
  induction j with
  | zero => exact ⟨h0, h0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ j ih =>
    obtain ⟨i1, i2, i3⟩ := ih (by omega)
    have hjn : j < n := by omega
    have hmono := hm (M.rev (c j)) (hc j hjn).2 (by rw [M.own_rev]; exact hc.own hl j (by omega))
    rw [head_rev, ← (hc j hjn).1] at hmono
    have hts := hc.tail_succ hjn
    have hup : t (M.head (c j)) < t (M.head (c (j + 1))) := by
      by_contra hcon; push Not at hcon
      have : 0 ≤ (t (M.tail (c j)) - t (M.tail (M.rev (c j)))) *
          (t (M.head (c (j + 1))) - t (M.tail (M.rev (c j)))) := by
        apply mul_nonneg_of_nonpos_of_nonpos
        · show t (M.tail (c j)) - t (M.head (c j)) ≤ 0; linarith
        · show t (M.head (c (j + 1))) - t (M.head (c j)) ≤ 0; linarith
      linarith
    refine ⟨by rw [hts]; exact hup, by linarith, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · exact (i3 i h).trans hup
    · exact hup

lemma neg_hm (e : M.E) (t : M.W → ℚ) (hm : ∀ d, ¬ M.real (M.tail d) → M.own d = e →
      (t (M.head d) - t (M.tail d)) * (t (M.head (M.rot (M.rot d))) - t (M.tail d)) < 0) :
    ∀ d, ¬ M.real (M.tail d) → M.own d = e →
      ((-t) (M.head d) - (-t) (M.tail d)) * ((-t) (M.head (M.rot (M.rot d))) - (-t) (M.tail d)) < 0 := by
  intro d h1 h2
  have := hm d h1 h2
  simp only [Pi.neg_apply]
  linarith [show (-t (M.head d) - -t (M.tail d)) * (-t (M.head (M.rot (M.rot d))) - -t (M.tail d)) =
    (t (M.head d) - t (M.tail d)) * (t (M.head (M.rot (M.rot d))) - t (M.tail d)) by ring]

/-- Some potential is strictly increasing along the chain. -/
lemma OChain.exists_up {k : ℕ} (hl : M.Local k) {c : ℕ → M.D} {n : ℕ} (hc : M.OChain c n)
    (hn : 0 < n ∨ ¬ M.real (M.tail (c 0))) :
    ∃ t : M.W → ℚ, ∀ j ≤ n, t (M.tail (c j)) < t (M.head (c j)) ∧
      t (M.tail (c 0)) < t (M.head (c j)) ∧ ∀ i < j, t (M.head (c i)) < t (M.head (c j)) := by
  obtain ⟨t, hm⟩ := hl.mono (M.own (c 0))
  have hne : t (M.tail (c 0)) ≠ t (M.head (c 0)) := by
    intro h
    rcases hn with hn | hn
    · have := hm (M.rev (c 0)) (hc 0 hn).2 (M.own_rev _)
      rw [head_rev] at this
      have h' : t (M.tail (c 0)) - t (M.tail (M.rev (c 0))) = 0 := by
        show t (M.tail (c 0)) - t (M.head (c 0)) = 0; rw [h]; ring
      rw [h', zero_mul] at this; exact lt_irrefl _ this
    · have := hm (c 0) hn rfl
      rw [h, sub_self, zero_mul] at this; exact lt_irrefl _ this
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨t, hc.up hl t hm h⟩
  · exact ⟨-t, hc.up hl (-t) (neg_hm _ t hm) (by simp only [Pi.neg_apply]; linarith)⟩

lemma mem_dumOf' {e : M.E} {v : M.W} (x : M.D) (h1 : ¬ M.real v) (h2 : M.tail x = v)
    (h3 : M.own x = e) : v ∈ M.dumOf e := by
  unfold dumOf; simp only [mem_filter, mem_univ, true_and]; exact ⟨h1, x, h2, h3⟩

/-- The crossings met by a chain, as a finset of the owner's crossings. -/
def chainX (c : ℕ → M.D) (n : ℕ) : Finset M.W :=
  (if M.real (M.tail (c 0)) then ∅ else {M.tail (c 0)}) ∪ (range n).image fun j => M.head (c j)

lemma chainX_sub {k : ℕ} (hl : M.Local k) {c : ℕ → M.D} {n : ℕ} (hc : M.OChain c n) :
    chainX c n ⊆ M.dumOf (M.own (c 0)) := by
  intro v hv
  unfold chainX at hv
  rcases mem_union.mp hv with h | h
  · split_ifs at h with hr
    · simp at h
    · rw [mem_singleton] at h; subst h; exact mem_dumOf' (c 0) hr rfl rfl
  · obtain ⟨j, hj, rfl⟩ := mem_image.mp h
    rw [mem_range] at hj
    exact mem_dumOf' (M.rev (c j)) (hc j hj).2 rfl (by rw [M.own_rev]; exact hc.own hl j (by omega))

lemma chainX_card {k : ℕ} (hl : M.Local k) {c : ℕ → M.D} {n : ℕ} (hc : M.OChain c n) :
    n + (if M.real (M.tail (c 0)) then 0 else 1) = (chainX c n).card := by
  by_cases hn : 0 < n ∨ ¬ M.real (M.tail (c 0))
  · obtain ⟨t, ht⟩ := hc.exists_up hl hn
    have hinj : Set.InjOn (fun j => M.head (c j)) (range n : Set ℕ) := by
      intro i hi j hj hij
      simp only [coe_range, Set.mem_Iio] at hi hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := (ht j (by omega)).2.2 i h; simp only at hij; rw [hij] at this; exact lt_irrefl _ this
      · have := (ht i (by omega)).2.2 j h; simp only at hij; rw [hij] at this; exact lt_irrefl _ this
    have hci : ((range n).image fun j => M.head (c j)).card = n := by
      rw [card_image_of_injOn hinj, card_range]
    unfold chainX
    split_ifs with hr
    · rw [empty_union, hci]; rfl
    · rw [card_union_of_disjoint, card_singleton, hci]; · ring
      rw [disjoint_singleton_left]
      intro hm
      obtain ⟨j, hj, he⟩ := mem_image.mp hm
      rw [mem_range] at hj
      have := (ht j (by omega)).2.1; rw [he] at this; exact lt_irrefl _ this
  · push Not at hn
    obtain ⟨h0, hr⟩ := hn
    have : n = 0 := by omega
    subst this
    unfold chainX; simp [hr]

/-- **Crossing count along a chain.** -/
theorem OChain.count_le {k : ℕ} (hl : M.Local k) {c : ℕ → M.D} {n : ℕ} (hc : M.OChain c n) :
    n + (if M.real (M.tail (c 0)) then 0 else 1) ≤ k := by
  rw [chainX_card hl hc]
  exact (card_le_card (chainX_sub hl hc)).trans (hl.kplanar _)

variable (M) in
lemma tail_Tpow {d : M.D} (hnq : ¬ M.Quad0 d) (hx : ¬ M.real (M.tail d)) :
    ∀ j ≤ M.wj d, ¬ M.real (M.tail ((M.T ^ j) d)) := by
  intro j hj
  cases j with
  | zero => simpa using hx
  | succ j =>
    rw [T_succ_pow]
    simpa [pow_succ, Perm.mul_apply] using M.q0_dummy (M.wj_min d hnq (by omega)) 2

variable (M) in
lemma head_Tpow {d : M.D} (hnq : ¬ M.Quad0 d) (hy : ¬ M.real (M.head d)) :
    ∀ j ≤ M.wj d, ¬ M.real (M.head ((M.T ^ j) d)) := by
  intro j hj
  cases j with
  | zero => simpa using hy
  | succ j =>
    rw [T_succ_pow, head_eq_tail_succ]
    simpa [pow_succ, Perm.mul_apply] using M.q0_dummy (M.wj_min d hnq (by omega)) 3

variable (M) in
/-- The `eₓ` side of a wedge is an owner chain. -/
lemma wedge_chain {d : M.D} (h3 : M.fs d = 3) (hi : M.Inner d) : M.OChain (M.Ed d) (M.wj d + 1) := by
  have hnq : ¬ M.Quad0 d := fun h => by rw [h.1] at h3; exact absurd h3 (by norm_num)
  intro j hj
  refine ⟨M.Ed_step h3 j, ?_⟩
  have : M.head (M.Ed d j) = M.tail (M.Ed d (j + 1)) := by
    rw [M.Ed_step h3, M.tail_rot, M.tail_rot]; rfl
  rw [this]
  show ¬ M.real (M.tail (M.rot ((M.T ^ j) d)))
  rw [M.tail_rot]; exact M.tail_Tpow hnq hi.1 j (by omega)

/-- **Wedge length bound** (Ackerman: `j ≤ 4` for `k = 4`). -/
theorem wj_le {k : ℕ} (hl : M.Local k) {d : M.D} (h3 : M.fs d = 3) (hi : M.Inner d) :
    M.wj d + 1 + (if M.real (M.tail (M.succ (M.succ d))) then 0 else 1) ≤ k :=
  (M.wedge_chain h3 hi).count_le hl

/-! ### Straight steps and rotations at crossings -/

variable (M) in
/-- Straight step through the head: `c ↦ rot² (rev c)`. -/
def St : Perm M.D := M.rev.trans (M.rot.trans M.rot)

lemma St_apply (c : M.D) : M.St c = M.rot (M.rot (M.rev c)) := rfl

lemma ochain_St (c₀ : M.D) (n : ℕ) (h : ∀ j < n, ¬ M.real (M.head ((M.St ^ j) c₀))) :
    M.OChain (fun j => (M.St ^ j) c₀) n := fun j hj =>
  ⟨by simp only; rw [pow_succ', Perm.mul_apply]; rfl, h j hj⟩

lemma rot_pow_tail' (c : M.D) (n : ℕ) : M.tail ((M.rot ^ n) c) = M.tail c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Perm.mul_apply, M.tail_rot, ih]

/-- At a crossing the rotation has order `4`. -/
lemma rot4 {k : ℕ} (hl : M.Local k) {c : M.D} (hc : ¬ M.real (M.tail c)) :
    M.rot (M.rot (M.rot (M.rot c))) = c := by
  have hO : orbitF M.rot c = univ.filter fun x => M.tail x = M.tail c := by
    ext x
    simp only [mem_orbitF, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      obtain ⟨n, -, hn⟩ := h.exists_pow_eq'
      rw [← hn, rot_pow_tail']
    · intro h; exact hl.rot_cyc c x h.symm
  have h4 := hl.deg4 c hc
  have := pow_card_orbitF M.rot c
  rw [hO, h4] at this
  simpa [pow_succ, Perm.mul_apply] using this

lemma St_tail (c : M.D) : M.tail (M.St c) = M.head c := by
  rw [St_apply, M.tail_rot, M.tail_rot]; rfl

end OMA.AlbertsonFoundations.Maps.PMap

#print axioms OMA.AlbertsonFoundations.Maps.PMap.OChain.count_le
#print axioms OMA.AlbertsonFoundations.Maps.PMap.wj_le
