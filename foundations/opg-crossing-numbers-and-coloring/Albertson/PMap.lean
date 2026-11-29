import Albertson.Discharge2

/-!
# Combinatorial plane maps with owner edges (parallel-edge encoding)

A `PMap` is a finite combinatorial map: darts with a fixed-point-free involution `rev`
(the two halves of a segment) and a rotation `rot` at each tail; faces are the cycles of
`succ = rot ∘ rev`. Vertices are *real* or crossings, and every dart has an *owner* edge.
Owners may be parallel (multigraph), so filling faces by uncrossed chords, as in Goetze et al. and
Büngener–Kaufmann, is a purely combinatorial operation (`insert`). Planarity is kept as the
Euler inequality `2|W| − |D| + 2F ≥ 4`.
-/

set_option linter.unusedSectionVars false

open Finset Classical Equiv
noncomputable section

universe u

namespace OMA.AlbertsonFoundations.Maps

open Discharge2

/-! ### More orbit facts -/

section Perm

variable {α : Type*} [Fintype α] (c : Perm α)

lemma exists_lt_card {x y : α} (h : c.SameCycle x y) :
    ∃ k < (orbitF c x).card, (c ^ k) x = y := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  refine ⟨n % (orbitF c x).card, Nat.mod_lt _ (card_orbitF_pos c x), ?_⟩
  rw [← pow_mod_of c x (pow_card_orbitF c x) n]

lemma card_ge_of_distinct (x : α) (p : ℕ) (h : ∀ i j, i < j → j < p → (c ^ i) x ≠ (c ^ j) x) :
    p ≤ (orbitF c x).card := by
  have hsub : (range p).image (fun k => (c ^ k) x) ⊆ orbitF c x := by
    intro y hy; obtain ⟨k, -, rfl⟩ := mem_image.mp hy; exact pow_mem_orbitF c x k
  have hinj : (range p).card = ((range p).image (fun k => (c ^ k) x)).card := by
    rw [card_image_of_injOn]
    intro i hi j hj hij
    simp only [coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact h i j hlt hj hij
    · exact h j i hlt hi hij.symm
  rw [card_range] at hinj
  rw [hinj]; exact card_le_card hsub

lemma card_eq_of (x : α) (p : ℕ) (hp : 0 < p) (hc : (c ^ p) x = x)
    (h : ∀ i j, i < j → j < p → (c ^ i) x ≠ (c ^ j) x) : (orbitF c x).card = p :=
  le_antisymm (card_orbitF_le c x hp hc) (card_ge_of_distinct c x p h)

lemma orbitF_eq_image (x : α) :
    orbitF c x = (range (orbitF c x).card).image (fun k => (c ^ k) x) := by
  ext y
  constructor
  · intro hy
    obtain ⟨k, hk, rfl⟩ := exists_lt_card c ((mem_orbitF c).mp hy)
    exact mem_image.mpr ⟨k, mem_range.mpr hk, rfl⟩
  · intro hy; obtain ⟨k, -, rfl⟩ := mem_image.mp hy; exact pow_mem_orbitF c x k

/-- Number of cycles as a sum of reciprocal orbit sizes. -/
lemma card_quot_eq_sum :
    (Fintype.card (Quotient (Perm.SameCycle.setoid c)) : ℚ) =
      ∑ x, (1 : ℚ) / (orbitF c x).card := by
  rw [← Finset.sum_fiberwise (s := univ)
    (g := fun e => (Quotient.mk _ e : Quotient (Perm.SameCycle.setoid c)))
    (fun x => (1 : ℚ) / (orbitF c x).card)]
  rw [Fintype.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  induction q using Quotient.inductionOn with
  | h x =>
    have hq : (univ.filter fun e => (Quotient.mk _ e : Quotient (Perm.SameCycle.setoid c)) =
        Quotient.mk _ x) = orbitF c x := by
      ext e; simp only [mem_filter, mem_univ, true_and, mem_orbitF]
      rw [Quotient.eq]
      exact ⟨fun h => Perm.SameCycle.symm h, fun h => Perm.SameCycle.symm h⟩
    rw [hq]
    have : ∀ e ∈ orbitF c x, (1 : ℚ) / (orbitF c e).card = 1 / (orbitF c x).card :=
      fun e he => by rw [orbitF_eq c he]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
    have := card_orbitF_pos c x
    field_simp
    simp

/-- The reciprocal sizes over one orbit add up to one. -/
lemma sum_orbit_one (x : α) : ∑ y ∈ orbitF c x, (1 : ℚ) / (orbitF c y).card = 1 := by
  have : ∀ e ∈ orbitF c x, (1 : ℚ) / (orbitF c e).card = 1 / (orbitF c x).card :=
    fun e he => by rw [orbitF_eq c he]
  rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  have := card_orbitF_pos c x
  field_simp

end Perm

/-! ### The structure -/

/-- A combinatorial map with real vertices and owner edges. -/
structure PMap where
  D : Type u
  W : Type u
  E : Type u
  [fD : Fintype D]
  [fW : Fintype W]
  [fE : Fintype E]
  tail : D → W
  rev : Perm D
  rev_rev : ∀ d, rev (rev d) = d
  rev_ne : ∀ d, rev d ≠ d
  rot : Perm D
  tail_rot : ∀ d, tail (rot d) = tail d
  real : W → Prop
  own : D → E
  own_rev : ∀ d, own (rev d) = own d

attribute [instance] PMap.fD PMap.fW PMap.fE

namespace PMap

variable (M : PMap.{u})

/-- The face successor `d ↦ rot (rev d)`. -/
def succ : Perm M.D := M.rev.trans M.rot

lemma succ_apply (d : M.D) : M.succ d = M.rot (M.rev d) := rfl

/-- Head of a dart. -/
def head (d : M.D) : M.W := M.tail (M.rev d)

lemma tail_succ (d : M.D) : M.tail (M.succ d) = M.head d := by
  rw [succ_apply, M.tail_rot]; rfl

/-- Number of faces. -/
def nfaces : ℕ := Fintype.card (Quotient (Perm.SameCycle.setoid M.succ))

/-- Planarity (genus 0, connected) as Euler's inequality. -/
def Euler : Prop := 4 ≤ 2 * (Fintype.card M.W : ℤ) - Fintype.card M.D + 2 * M.nfaces

/-- Every face has at least three darts (no loops, no empty lenses). -/
def Faces3 : Prop := ∀ d : M.D, 3 ≤ (orbitF M.succ d).card

lemma card_D_ge (h : M.Faces3) : 3 * (M.nfaces : ℚ) ≤ Fintype.card M.D := by
  unfold nfaces
  rw [card_quot_eq_sum, mul_sum]
  calc ∑ x : M.D, 3 * ((1 : ℚ) / (orbitF M.succ x).card) ≤ ∑ _x : M.D, (1 : ℚ) := by
        refine sum_le_sum fun x _ => ?_
        have h3 : (3 : ℚ) ≤ (orbitF M.succ x).card := by exact_mod_cast h x
        rw [mul_one_div, div_le_one (by linarith)]; exact h3
    _ = Fintype.card M.D := by simp

/-- With Euler and faces of size `≥ 3`, `|D| ≤ 6|W| − 12`. -/
lemma card_D_le (he : M.Euler) (h : M.Faces3) :
    (Fintype.card M.D : ℤ) ≤ 6 * Fintype.card M.W - 12 := by
  have h1 := card_D_ge M h
  unfold Euler at he
  have h2 : (4 : ℚ) ≤ 2 * (Fintype.card M.W : ℚ) - Fintype.card M.D + 2 * M.nfaces := by
    exact_mod_cast he
  have : (Fintype.card M.D : ℚ) ≤ 6 * Fintype.card M.W - 12 := by linarith
  exact_mod_cast this

/-! ### Inserting an uncrossed chord inside a face -/

section Insert

variable (a b : M.D)

/-- The rotation after inserting the dart `none` before `a` and `some none` before `b`. -/
def insRotF : Option (Option M.D) → Option (Option M.D)
  | some (some d) => if M.rot d = a then none else if M.rot d = b then some none else some (some (M.rot d))
  | none => some (some a)
  | some none => some (some b)

def insRotG : Option (Option M.D) → Option (Option M.D)
  | some (some d) => if d = a then none else if d = b then some none else some (some (M.rot.symm d))
  | none => some (some (M.rot.symm a))
  | some none => some (some (M.rot.symm b))

variable {a b}

def insRot (hab : a ≠ b) : Perm (Option (Option M.D)) where
  toFun := insRotF M a b
  invFun := insRotG M a b
  left_inv := by
    intro z
    rcases z with _ | _ | d
    · simp [insRotF, insRotG]
    · simp [insRotF, insRotG, Ne.symm hab]
    · simp only [insRotF]
      split_ifs with h1 h2
      · simp [insRotG, ← h1]
      · simp [insRotG, ← h2]
      · simp [insRotG, h1, h2]
  right_inv := by
    intro z
    rcases z with _ | _ | d
    · simp [insRotF, insRotG]
    · simp [insRotF, insRotG]; exact Ne.symm hab
    · simp only [insRotG]
      split_ifs with h1 h2
      · simp [insRotF, h1]
      · simp [insRotF, h2]
      · simp [insRotF, h1, h2]

def insRevF : Option (Option M.D) → Option (Option M.D)
  | some (some d) => some (some (M.rev d))
  | none => some none
  | some none => none

def insRev : Perm (Option (Option M.D)) where
  toFun := insRevF M
  invFun := insRevF M
  left_inv := by intro z; rcases z with _ | _ | d <;> simp [insRevF, M.rev_rev]
  right_inv := by intro z; rcases z with _ | _ | d <;> simp [insRevF, M.rev_rev]

variable (a b) in
def insTail : Option (Option M.D) → M.W
  | some (some d) => M.tail d
  | none => M.tail a
  | some none => M.tail b

def insOwn : Option (Option M.D) → Option M.E
  | some (some d) => some (M.own d)
  | _ => none

/-- The map with the chord `tail a — tail b` inserted at the corners before `a` and `b`. -/
abbrev ins (hab : a ≠ b) : PMap.{u} where
  D := Option (Option M.D)
  W := M.W
  E := Option M.E
  tail := insTail M a b
  rev := insRev M
  rev_rev := by intro z; rcases z with _ | _ | d <;> simp [insRev, insRevF, M.rev_rev]
  rev_ne := by
    intro z; rcases z with _ | _ | d <;> simp [insRev, insRevF, M.rev_ne]
  rot := insRot M hab
  tail_rot := by
    intro z
    rcases z with _ | _ | d
    · simp [insRot, insRotF, insTail]
    · simp [insRot, insRotF, insTail]
    · show insTail M a b (insRotF M a b (some (some d))) = M.tail d
      simp only [insRotF]
      split_ifs with h1 h2
      · simp [insTail, ← h1, M.tail_rot]
      · simp [insTail, ← h2, M.tail_rot]
      · simp [insTail, M.tail_rot]
  real := M.real
  own := insOwn M
  own_rev := by intro z; rcases z with _ | _ | d <;> simp [insRev, insRevF, insOwn, M.own_rev]

variable (hab : a ≠ b)

lemma ins_succ_old (d : M.D) :
    (M.ins hab).succ (some (some d)) =
      if M.succ d = a then none else if M.succ d = b then some none else some (some (M.succ d)) := by
  show insRotF M a b (insRevF M (some (some d))) = _
  simp only [insRevF, insRotF, succ_apply]
  by_cases h1 : M.rot (M.rev d) = a
  · simp [h1]
  · by_cases h2 : M.rot (M.rev d) = b
    · simp [h1, h2]
    · simp [h1, h2]

lemma ins_succ_x : (M.ins hab).succ none = some (some b) := rfl
lemma ins_succ_y : (M.ins hab).succ (some none) = some (some a) := rfl

lemma ins_walk (c : M.D) (t : ℕ) (h : ∀ s < t, (M.succ ^ (s + 1)) c ≠ a ∧ (M.succ ^ (s + 1)) c ≠ b) :
    ((M.ins hab).succ ^ t) (some (some c)) = some (some ((M.succ ^ t) c)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ', Perm.mul_apply, ih (fun s hs => h s (by omega)), ins_succ_old]
    obtain ⟨h1, h2⟩ := h t (by omega)
    rw [← Perm.mul_apply, ← pow_succ'] at *
    rw [if_neg h1, if_neg h2]

/-- The orbit of an inserted corner. -/
lemma ins_orbit (c : M.D) (j : ℕ) (hj0 : 0 < j) (hjL : j < (orbitF M.succ c).card)
    (hcase : (c = a ∧ (M.succ ^ j) c = b) ∨ (c = b ∧ (M.succ ^ j) c = a))
    (hmid : ∀ s, 0 < s → s < j → (M.succ ^ s) c ≠ a ∧ (M.succ ^ s) c ≠ b) :
    (orbitF (M.ins hab).succ (some (some c))).card = j + 1 ∧
      ∀ z, z ∈ orbitF (M.ins hab).succ (some (some c)) ↔
        z = (if (M.succ ^ j) c = a then none else some none) ∨
          ∃ t < j, z = some (some ((M.succ ^ t) c)) := by
  have hw : ∀ t < j, ((M.ins hab).succ ^ t) (some (some c)) = some (some ((M.succ ^ t) c)) :=
    fun t ht => ins_walk M hab c t fun s hs => hmid (s + 1) (by omega) (by omega)
  have hj : ((M.ins hab).succ ^ j) (some (some c)) =
      (if (M.succ ^ j) c = a then none else some none) := by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [pow_succ', Perm.mul_apply, hw j' (by omega), ins_succ_old, ← Perm.mul_apply, ← pow_succ']
    rcases hcase with ⟨-, h⟩ | ⟨-, h⟩
    · rw [if_neg (by rw [h]; exact Ne.symm hab), if_pos h, if_neg (by rw [h]; exact Ne.symm hab)]
    · rw [if_pos h, if_pos h]
  have hj1 : ((M.ins hab).succ ^ (j + 1)) (some (some c)) = some (some c) := by
    rw [pow_succ', Perm.mul_apply, hj]
    rcases hcase with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rw [if_neg (by rw [h]; exact Ne.symm hab)]; exact ins_succ_y M hab
    · rw [if_pos h]; exact ins_succ_x M hab
  have hcard : (orbitF (M.ins hab).succ (some (some c))).card = j + 1 := by
    apply card_eq_of _ _ _ (by omega) hj1
    intro i i' hii' hi'
    by_cases hi'j : i' = j
    · rw [hi'j] at hii' ⊢
      rw [hw i hii', hj]
      split_ifs <;> simp
    · rw [hw i (by omega), hw i' (by omega)]
      intro h
      exact pow_inj_lt M.succ c hii' (by omega) (Option.some.inj (Option.some.inj h))
  refine ⟨hcard, fun z => ?_⟩
  have hO := orbitF_eq_image (M.ins hab).succ (some (some c))
  rw [hO, hcard]
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [mem_range] at ht
    by_cases htj : t = j
    · left; rw [htj, hj]
    · right; exact ⟨t, by omega, hw t (by omega)⟩
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · exact ⟨j, mem_range.mpr (by omega), hj⟩
    · exact ⟨t, mem_range.mpr (by omega), hw t ht⟩

/-- Orbits away from the split face are unchanged. -/
lemma ins_orbit_other (d : M.D) (hd : ¬ M.succ.SameCycle a d) (hdb : ¬ M.succ.SameCycle b d) :
    (orbitF (M.ins hab).succ (some (some d))).card = (orbitF M.succ d).card := by
  have hw : ∀ t, ((M.ins hab).succ ^ t) (some (some d)) = some (some ((M.succ ^ t) d)) := by
    intro t
    apply ins_walk M hab d t
    intro s _
    constructor
    · intro h; apply hd; rw [← h]; exact Perm.SameCycle.symm (⟨((s + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩ : M.succ.SameCycle d _)
    · intro h; apply hdb; rw [← h]; exact Perm.SameCycle.symm (⟨((s + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩ : M.succ.SameCycle d _)
  apply card_eq_of _ _ _ (card_orbitF_pos M.succ d)
  · rw [hw, pow_card_orbitF]
  · intro i i' hii' hi' h
    rw [hw, hw] at h
    exact pow_inj_lt M.succ d hii' hi' (Option.some.inj (Option.some.inj h))

/-- **Face splitting.** Inserting a chord between two distinct corners of one face adds exactly
one face, and the two new faces have `k+1` and `L−k+1` darts. -/
theorem ins_split (hsc : M.succ.SameCycle a b) :
    ∃ k, 0 < k ∧ k < (orbitF M.succ a).card ∧ (M.succ ^ k) a = b ∧
      (orbitF (M.ins hab).succ (some (some a))).card = k + 1 ∧
      (orbitF (M.ins hab).succ (some (some b))).card = (orbitF M.succ a).card - k + 1 ∧
      ((M.ins hab).nfaces : ℚ) = M.nfaces + 1 := by
  set L := (orbitF M.succ a).card with hL
  obtain ⟨k, hkL, hk⟩ := exists_lt_card M.succ hsc
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h] at hk; exact absurd hk hab
    · exact h
  have hbO : orbitF M.succ b = orbitF M.succ a := orbitF_eq M.succ ((mem_orbitF M.succ).mpr hsc)
  have hLb : (orbitF M.succ b).card = L := by rw [hbO]
  have hba : (M.succ ^ (L - k)) b = a := by
    rw [← hk, ← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hkL.le, pow_card_orbitF]
  have hsk : ∀ t, (M.succ ^ t) b = (M.succ ^ (t + k)) a := by
    intro t; rw [← hk, ← Perm.mul_apply, ← pow_add]
  obtain ⟨hA, hAm⟩ := ins_orbit M hab a k hk0 hkL (Or.inl ⟨rfl, hk⟩) (fun s hs hsk' =>
    ⟨pow_ne_self M.succ a hs (by omega), by rw [← hk]; exact pow_inj_lt M.succ a hsk' hkL⟩)
  obtain ⟨hB, hBm⟩ := ins_orbit M hab b (L - k) (by omega) (by omega) (Or.inr ⟨rfl, hba⟩)
    (fun s hs hs' => ⟨by rw [hsk]; exact pow_ne_self M.succ a (by omega) (by omega),
      pow_ne_self M.succ b hs (by omega)⟩)
  refine ⟨k, hk0, hkL, hk, hA, by rw [hB], ?_⟩
  -- counting
  set g : Option (Option M.D) → ℚ := fun z => 1 / (orbitF (M.ins hab).succ z).card with hg
  have gA : ∀ z ∈ orbitF (M.ins hab).succ (some (some a)), g z = 1 / (k + 1) := by
    intro z hz; simp only [hg]; rw [orbitF_eq _ hz, hA]; push_cast; ring
  have gB : ∀ z ∈ orbitF (M.ins hab).succ (some (some b)), g z = 1 / (L - k + 1 : ℕ) := by
    intro z hz; simp only [hg]; rw [orbitF_eq _ hz, hB]
  have hyA : (some none : Option (Option M.D)) ∈ orbitF (M.ins hab).succ (some (some a)) := by
    rw [hAm]; left; rw [if_neg (by rw [hk]; exact Ne.symm hab)]
  have hxB : (none : Option (Option M.D)) ∈ orbitF (M.ins hab).succ (some (some b)) := by
    rw [hBm]; left; rw [if_pos hba]
  have hnf : ∀ (N : PMap.{u}), (N.nfaces : ℚ) = ∑ x, (1 : ℚ) / (orbitF N.succ x).card :=
    fun N => card_quot_eq_sum N.succ
  rw [hnf, hnf]
  change ∑ z, g z = _
  rw [Fintype.sum_option, Fintype.sum_option]
  have hsplit : ∀ (f : M.D → ℚ), ∑ d, f d =
      ∑ d ∈ orbitF M.succ a, f d + ∑ d ∈ (orbitF M.succ a)ᶜ, f d := fun f =>
    (sum_add_sum_compl _ _).symm
  rw [hsplit, hsplit (fun d => (1 : ℚ) / (orbitF M.succ d).card), sum_orbit_one]
  have hrest : ∑ d ∈ (orbitF M.succ a)ᶜ, g (some (some d)) =
      ∑ d ∈ (orbitF M.succ a)ᶜ, (1 : ℚ) / (orbitF M.succ d).card := by
    refine sum_congr rfl fun d hd => ?_
    rw [mem_compl, mem_orbitF] at hd
    simp only [hg]
    rw [ins_orbit_other M hab d hd (fun h => hd (hsc.trans h))]
  rw [hrest]
  -- the split face
  have hO : ∑ d ∈ orbitF M.succ a, g (some (some d)) =
      ∑ t ∈ range L, g (some (some ((M.succ ^ t) a))) := by
    rw [orbitF_eq_image M.succ a, sum_image]
    intro i hi j hj hij
    simp only [coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact pow_inj_lt M.succ a h hj hij
    · exact pow_inj_lt M.succ a h hi hij.symm
  rw [hO, ← sum_range_add_sum_Ico _ hkL.le]
  have h1 : ∑ t ∈ range k, g (some (some ((M.succ ^ t) a))) = k * (1 / (k + 1)) := by
    rw [sum_congr rfl (fun t ht => gA _ ((hAm _).mpr (Or.inr ⟨t, mem_range.mp ht, rfl⟩))),
      sum_const, card_range, nsmul_eq_mul]
  have h2 : ∑ t ∈ Ico k L, g (some (some ((M.succ ^ t) a))) = (L - k : ℕ) * (1 / (L - k + 1 : ℕ)) := by
    rw [sum_congr rfl (fun t ht => gB _ ((hBm _).mpr (Or.inr ⟨t - k,
      by rw [mem_Ico] at ht; omega, by rw [hsk, Nat.sub_add_cancel (mem_Ico.mp ht).1]⟩))),
      sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [h1, h2, gA _ hyA, gB _ hxB]
  have hk1 : (0 : ℚ) < k + 1 := by positivity
  have hk2 : (0 : ℚ) < ((L - k + 1 : ℕ) : ℚ) := by positivity
  push_cast at hk2 ⊢
  field_simp
  ring

lemma ins_euler (hsc : M.succ.SameCycle a b) (he : M.Euler) : (M.ins hab).Euler := by
  obtain ⟨-, -, -, -, -, -, hf⟩ := ins_split M hab hsc
  unfold Euler at he ⊢
  have hD : Fintype.card (M.ins hab).D = Fintype.card M.D + 2 := by
    show Fintype.card (Option (Option M.D)) = _
    simp
  have hW : Fintype.card (M.ins hab).W = Fintype.card M.W := rfl
  have : ((M.ins hab).nfaces : ℤ) = M.nfaces + 1 := by exact_mod_cast hf
  rw [hD, hW, this]; push_cast; linarith

lemma ins_faces3 (hsc : M.succ.SameCycle a b) (h3 : M.Faces3) (h1 : M.succ a ≠ b)
    (h2 : M.succ b ≠ a) : (M.ins hab).Faces3 := by
  obtain ⟨k, hk0, hkL, hk, hA, hB, -⟩ := ins_split M hab hsc
  set L := (orbitF M.succ a).card
  have hk2 : 2 ≤ k := by
    by_contra h
    have : k = 1 := by omega
    rw [this, pow_one] at hk; exact h1 hk
  have hbO : orbitF M.succ b = orbitF M.succ a := orbitF_eq M.succ ((mem_orbitF M.succ).mpr hsc)
  have hba : (M.succ ^ (L - k)) b = a := by
    rw [← hk, ← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hkL.le, pow_card_orbitF]
  have hLb : (orbitF M.succ b).card = L := by rw [hbO]
  have hLk : 2 ≤ L - k := by
    by_contra h
    have : L - k = 1 := by omega
    rw [this, pow_one] at hba; exact h2 hba
  have hsk : ∀ t, (M.succ ^ t) b = (M.succ ^ (t + k)) a := by
    intro t; rw [← hk, ← Perm.mul_apply, ← pow_add]
  obtain ⟨-, hAm⟩ := ins_orbit M hab a k hk0 hkL (Or.inl ⟨rfl, hk⟩) (fun s hs hsk' =>
    ⟨pow_ne_self M.succ a hs (by omega), by rw [← hk]; exact pow_inj_lt M.succ a hsk' hkL⟩)
  obtain ⟨-, hBm⟩ := ins_orbit M hab b (L - k) (by omega) (by omega) (Or.inr ⟨rfl, hba⟩)
    (fun s hs hs' => ⟨by rw [hsk]; exact pow_ne_self M.succ a (by omega) (by omega),
      pow_ne_self M.succ b hs (by omega)⟩)
  have inA : ∀ z ∈ orbitF (M.ins hab).succ (some (some a)),
      3 ≤ (orbitF (M.ins hab).succ z).card := fun z hz => by rw [orbitF_eq _ hz, hA]; omega
  have inB : ∀ z ∈ orbitF (M.ins hab).succ (some (some b)),
      3 ≤ (orbitF (M.ins hab).succ z).card := fun z hz => by rw [orbitF_eq _ hz, hB]; omega
  intro z
  rcases z with _ | _ | d
  · exact inB _ ((hBm _).mpr (Or.inl (by rw [if_pos hba])))
  · exact inA _ ((hAm _).mpr (Or.inl (by rw [if_neg (by rw [hk]; exact Ne.symm hab)])))
  · by_cases hd : M.succ.SameCycle a d
    · obtain ⟨t, ht, rfl⟩ := exists_lt_card M.succ hd
      by_cases htk : t < k
      · exact inA _ ((hAm _).mpr (Or.inr ⟨t, htk, rfl⟩))
      · exact inB _ ((hBm _).mpr (Or.inr ⟨t - k, by omega, by rw [hsk, Nat.sub_add_cancel (by omega)]⟩))
    · show 3 ≤ (orbitF (M.ins hab).succ (some (some d))).card
      rw [ins_orbit_other M hab d hd (fun h => hd (hsc.trans h))]
      exact h3 d

/-! ### Local axioms of a `k`-plane good planarization -/

/-- The crossings on owner `e`. -/
def dumOf (e : M.E) : Finset M.W :=
  univ.filter fun w => ¬ M.real w ∧ ∃ d, M.tail d = w ∧ M.own d = e

/-- The local axioms. -/
structure Local (k : ℕ) : Prop where
  deg4 : ∀ d, ¬ M.real (M.tail d) → (univ.filter fun d' => M.tail d' = M.tail d).card = 4
  dummy_used : ∀ w, ¬ M.real w → ∃ d, M.tail d = w
  rot_cyc : ∀ d d', M.tail d = M.tail d' → M.rot.SameCycle d d'
  alt : ∀ d, ¬ M.real (M.tail d) → M.own (M.rot d) ≠ M.own d
  straight : ∀ d, ¬ M.real (M.tail d) → M.own (M.rot (M.rot d)) = M.own d
  real_inj : ∀ d d', M.real (M.tail d) → M.tail d = M.tail d' → M.own d = M.own d' → d = d'
  kplanar : ∀ e, (M.dumOf e).card ≤ k
  once : ∀ e f, e ≠ f → (M.dumOf e ∩ M.dumOf f).card ≤ 1
  adj : ∀ e f, e ≠ f → (∃ d d', M.real (M.tail d) ∧ M.tail d = M.tail d' ∧ M.own d = e ∧
    M.own d' = f) → Disjoint (M.dumOf e) (M.dumOf f)
  ends : ∀ e, (univ.filter fun d => M.real (M.tail d) ∧ M.own d = e).card = 2
  noloop : ∀ d, M.tail d ≠ M.head d
  /-- Owners are paths: a potential along each owner changes sign at every crossing. -/
  mono : ∀ e, ∃ t : M.W → ℚ, ∀ d, ¬ M.real (M.tail d) → M.own d = e →
    (t (M.head d) - t (M.tail d)) * (t (M.head (M.rot (M.rot d))) - t (M.tail d)) < 0

section InsLocal

variable {a b : M.D} (hab : a ≠ b) (ra : M.real (M.tail a)) (rb : M.real (M.tail b))
  (hu : M.tail a ≠ M.tail b)

include ra rb in
lemma ins_tail_real_new (z : Option (Option M.D)) (hz : ¬ M.real (insTail M a b z)) :
    ∃ d, z = some (some d) := by
  rcases z with _ | _ | d
  · exact absurd ra hz
  · exact absurd rb hz
  · exact ⟨d, rfl⟩

include ra rb in
lemma ins_rot_dummy (d : M.D) (hd : ¬ M.real (M.tail d)) :
    insRotF M a b (some (some d)) = some (some (M.rot d)) := by
  simp only [insRotF]
  have h1 : M.rot d ≠ a := fun h => hd (by rw [← M.tail_rot d, h]; exact ra)
  have h2 : M.rot d ≠ b := fun h => hd (by rw [← M.tail_rot d, h]; exact rb)
  rw [if_neg h1, if_neg h2]

include ra rb in
lemma ins_dumOf (e : M.E) : (M.ins hab).dumOf (some e) = M.dumOf e := by
  ext w
  simp only [dumOf, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hw, z, hz, he⟩
    obtain ⟨d, rfl⟩ := ins_tail_real_new M ra rb z (by rw [hz]; exact hw)
    exact ⟨hw, d, hz, Option.some.inj he⟩
  · rintro ⟨hw, d, hd, he⟩
    exact ⟨hw, some (some d), hd, by rw [← he]; rfl⟩

include ra rb in
lemma ins_dumOf_none : (M.ins hab).dumOf none = ∅ := by
  ext w
  simp only [dumOf, mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false, not_and,
    not_exists]
  intro hw z hz he
  obtain ⟨d, rfl⟩ := ins_tail_real_new M ra rb z (by rw [hz]; exact hw)
  simp [insOwn] at he

include ra rb hu in
lemma ins_local {k : ℕ} (hL : M.Local k) : (M.ins hab).Local k := by
  have tailD : ∀ z, ¬ M.real (insTail M a b z) → ∃ d, z = some (some d) ∧ ¬ M.real (M.tail d) :=
    fun z hz => by
      obtain ⟨d, rfl⟩ := ins_tail_real_new M ra rb z hz
      exact ⟨d, rfl, hz⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨d, rfl, hd⟩ := tailD z hz
    rw [← hL.deg4 d hd]
    show (univ.filter fun z' : Option (Option M.D) => insTail M a b z' = M.tail d).card = _
    rw [← Finset.card_map ⟨fun d : M.D => (some (some d) : Option (Option M.D)),
      fun x y h => Option.some.inj (Option.some.inj h)⟩]
    congr 1
    ext z'
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro h
      obtain ⟨d', rfl, -⟩ := tailD z' (by rw [h]; exact hd)
      exact ⟨d', h, rfl⟩
    · rintro ⟨d', h, rfl⟩; exact h
  · intro w hw
    obtain ⟨d, hd⟩ := hL.dummy_used w hw
    exact ⟨some (some d), hd⟩
  · -- rotation still transitive at each vertex
    have step : ∀ d : M.D, (insRot M hab).SameCycle (some (some d)) (some (some (M.rot d))) := by
      intro d
      by_cases h1 : M.rot d = a
      · have e1 : insRot M hab (some (some d)) = none := by
          simp [insRot, insRotF, h1]
        have e2 : insRot M hab none = some (some (M.rot d)) := by
          simp [insRot, insRotF, h1]
        exact ⟨2, by rw [zpow_ofNat, pow_two, Perm.mul_apply, e1, e2]⟩
      · by_cases h2 : M.rot d = b
        · have e1 : insRot M hab (some (some d)) = some none := by
            simp [insRot, insRotF, h2, Ne.symm hab]
          have e2 : insRot M hab (some none) = some (some (M.rot d)) := by
            simp [insRot, insRotF, h2]
          exact ⟨2, by rw [zpow_ofNat, pow_two, Perm.mul_apply, e1, e2]⟩
        · exact ⟨1, by
            rw [zpow_one]; simp [insRot, insRotF, h1, h2]⟩
    have stepn : ∀ (n : ℕ) (d : M.D),
        (insRot M hab).SameCycle (some (some d)) (some (some ((M.rot ^ n) d))) := by
      intro n
      induction n with
      | zero => intro d; exact Perm.SameCycle.refl _ _
      | succ n ih =>
        intro d
        refine (ih d).trans ?_
        rw [pow_succ', Perm.mul_apply]
        exact step _
    have old : ∀ d d' : M.D, M.tail d = M.tail d' →
        (insRot M hab).SameCycle (some (some d)) (some (some d')) := by
      intro d d' h
      obtain ⟨n, hn⟩ := (hL.rot_cyc d d' h).exists_nat_pow_eq
      rw [← hn]; exact stepn n d
    have rep : ∀ z : Option (Option M.D), ∃ d : M.D, M.tail d = insTail M a b z ∧
        (insRot M hab).SameCycle z (some (some d)) := by
      intro z
      rcases z with _ | _ | d
      · exact ⟨a, rfl, ⟨1, by rw [zpow_one]; rfl⟩⟩
      · exact ⟨b, rfl, ⟨1, by rw [zpow_one]; rfl⟩⟩
      · exact ⟨d, rfl, Perm.SameCycle.refl _ _⟩
    intro z z' h
    obtain ⟨d, hd, hzd⟩ := rep z
    obtain ⟨d', hd', hzd'⟩ := rep z'
    exact hzd.trans ((old d d' (by rw [hd, hd']; exact h)).trans hzd'.symm)
  · intro z hz
    obtain ⟨d, rfl, hd⟩ := tailD z hz
    show insOwn M (insRotF M a b (some (some d))) ≠ insOwn M (some (some d))
    rw [ins_rot_dummy M ra rb d hd]
    simp only [insOwn, ne_eq, Option.some.injEq]
    exact hL.alt d hd
  · intro z hz
    obtain ⟨d, rfl, hd⟩ := tailD z hz
    have hd' : ¬ M.real (M.tail (M.rot d)) := by rw [M.tail_rot]; exact hd
    show insOwn M (insRotF M a b (insRotF M a b (some (some d)))) = insOwn M (some (some d))
    rw [ins_rot_dummy M ra rb d hd, ins_rot_dummy M ra rb _ hd']
    simp only [insOwn]
    rw [hL.straight d hd]
  · intro z z' hr ht ho
    rcases z with _ | _ | d <;> rcases z' with _ | _ | d'
    · rfl
    · exact absurd ht hu
    · exact absurd ho (by simp [insOwn])
    · exact absurd ht.symm hu
    · rfl
    · exact absurd ho (by simp [insOwn])
    · exact absurd ho (by simp [insOwn])
    · exact absurd ho (by simp [insOwn])
    · rw [hL.real_inj d d' hr ht (Option.some.inj ho)]
  · intro e
    rcases e with _ | e
    · rw [ins_dumOf_none M hab ra rb]; simp
    · rw [ins_dumOf M hab ra rb]; exact hL.kplanar e
  · intro e f hef
    rcases e with _ | e
    · rw [ins_dumOf_none M hab ra rb]; simp
    rcases f with _ | f
    · rw [ins_dumOf_none M hab ra rb]; simp
    rw [ins_dumOf M hab ra rb, ins_dumOf M hab ra rb]
    exact hL.once e f (fun h => hef (by rw [h]))
  · intro e f hef hadj
    rcases e with _ | e
    · rw [ins_dumOf_none M hab ra rb]; simp
    rcases f with _ | f
    · rw [ins_dumOf_none M hab ra rb]; simp
    rw [ins_dumOf M hab ra rb, ins_dumOf M hab ra rb]
    refine hL.adj e f (fun h => hef (by rw [h])) ?_
    obtain ⟨z, z', hr, ht, he, hf⟩ := hadj
    rcases z with _ | _ | d
    · exact absurd he (by simp [insOwn])
    · exact absurd he (by simp [insOwn])
    rcases z' with _ | _ | d'
    · exact absurd hf (by simp [insOwn])
    · exact absurd hf (by simp [insOwn])
    exact ⟨d, d', hr, ht, Option.some.inj he, Option.some.inj hf⟩
  · intro e
    have key : (univ.filter fun z : Option (Option M.D) => M.real (insTail M a b z) ∧
        insOwn M z = e).card = 2 := by
      rcases e with _ | e
      · have : (univ.filter fun z : Option (Option M.D) => M.real (insTail M a b z) ∧
            insOwn M z = none) = {none, some none} := by
          ext z; rw [Finset.mem_filter]
          rcases z with _ | _ | d <;> simp [insTail, insOwn, ra, rb]
        rw [this, card_insert_of_notMem (by simp), card_singleton]
      · rw [← hL.ends e, ← Finset.card_image_of_injective _
          (f := fun d : M.D => (some (some d) : Option (Option M.D)))
          (fun x y h => Option.some.inj (Option.some.inj h))]
        congr 1
        ext z
        rw [Finset.mem_filter, Finset.mem_image]
        rcases z with _ | _ | d <;> simp [insTail, insOwn]
    convert key using 3
  · intro z
    rcases z with _ | _ | d
    · exact hu
    · exact fun h => hu h.symm
    · exact hL.noloop d
  · intro e
    rcases e with _ | e
    · refine ⟨fun _ => 0, fun z hz ho => ?_⟩
      obtain ⟨d, rfl, -⟩ := tailD z hz
      exact absurd ho (by simp [insOwn])
    · obtain ⟨t, ht⟩ := hL.mono e
      refine ⟨t, fun z hz ho => ?_⟩
      obtain ⟨d, rfl, hd⟩ := tailD z hz
      have hd' : ¬ M.real (M.tail (M.rot d)) := by rw [M.tail_rot]; exact hd
      have e2 : (M.ins hab).rot ((M.ins hab).rot (some (some d))) = some (some (M.rot (M.rot d))) := by
        show insRotF M a b (insRotF M a b (some (some d))) = _
        rw [ins_rot_dummy M ra rb d hd, ins_rot_dummy M ra rb _ hd']
      rw [e2]
      exact ht d hd (Option.some.inj ho)

end InsLocal

end Insert

/-! ### Filling -/

/-- `M` is *filled*: any two distinct real vertices on a common face are joined by an
uncrossed edge segment (a dart between them) on that face's boundary. -/
def Filled : Prop :=
  ∀ a b, M.succ.SameCycle a b → M.real (M.tail a) → M.real (M.tail b) → M.tail a ≠ M.tail b →
    M.succ a = b ∨ M.succ b = a

lemma exists_filled_aux {k : ℕ} : ∀ (N : ℕ) (M : PMap.{u}),
    (6 * (Fintype.card M.W : ℤ) - Fintype.card M.D) ≤ N → M.Euler → M.Faces3 → M.Local k →
    ∃ M' : PMap.{u}, M'.Euler ∧ M'.Faces3 ∧ M'.Local k ∧ M'.Filled ∧
      (univ.filter M'.real).card = (univ.filter M.real).card ∧
      Fintype.card M.E ≤ Fintype.card M'.E := by
  intro N
  induction N with
  | zero =>
    intro M hN he h3 _
    have := card_D_le M he h3
    push_cast at hN; omega
  | succ N ih =>
    intro M hN he h3 hl
    by_cases hF : M.Filled
    · exact ⟨M, he, h3, hl, hF, rfl, le_rfl⟩
    simp only [Filled, not_forall, not_or] at hF
    obtain ⟨a, b, hsc, ra, rb, hu, h1, h2⟩ := hF
    have hab : a ≠ b := fun h => hu (by rw [h])
    obtain ⟨M', he', h3', hl', hF', hr', hE'⟩ := ih (M.ins hab)
      (by
        have : Fintype.card (M.ins hab).D = Fintype.card M.D + 2 := by
          show Fintype.card (Option (Option M.D)) = _; simp
        have hW : Fintype.card (M.ins hab).W = Fintype.card M.W := rfl
        rw [this, hW]; push_cast at hN ⊢; linarith)
      (ins_euler M hab hsc he) (ins_faces3 M hab hsc h3 h1 h2) (ins_local M hab ra rb hu hl)
    refine ⟨M', he', h3', hl', hF', hr', le_trans ?_ hE'⟩
    show Fintype.card M.E ≤ Fintype.card (Option M.E); simp

/-- **Filling.** Every map satisfying Euler, `Faces3` and the local `k`-plane axioms can be
completed, by inserting uncrossed face chords (possibly parallel edges), to a filled map with
the same real vertices and at least as many edges. -/
theorem exists_filled {k : ℕ} (M : PMap.{u}) (he : M.Euler) (h3 : M.Faces3) (hl : M.Local k) :
    ∃ M' : PMap.{u}, M'.Euler ∧ M'.Faces3 ∧ M'.Local k ∧ M'.Filled ∧
      (univ.filter M'.real).card = (univ.filter M.real).card ∧
      Fintype.card M.E ≤ Fintype.card M'.E :=
  exists_filled_aux (6 * (Fintype.card M.W : ℤ) - Fintype.card M.D).toNat M (Int.self_le_toNat _) he h3 hl

end PMap

end OMA.AlbertsonFoundations.Maps

namespace OMA.AlbertsonFoundations.Maps.PMap

variable (M : PMap.{u})

/-- **Orbit charge on a plane map.** With `R` the darts with real tail:
`|D| + R − 4F ≤ 4·n_R − 8`, i.e. `Σ_faces (|f| + r(f) − 4) ≤ 4 n_R − 8`. -/
theorem charge {k : ℕ} (he : M.Euler) (hl : M.Local k) :
    (Fintype.card M.D : ℤ) + (univ.filter fun d => M.real (M.tail d)).card - 4 * M.nfaces ≤
      4 * (univ.filter M.real).card - 8 := by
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
  have hD := card_filter_add_card_filter_not (s := (univ : Finset M.D))
    (fun d => M.real (M.tail d))
  have hW := card_filter_add_card_filter_not (s := (univ : Finset M.W)) M.real
  rw [card_univ] at hD hW
  unfold Euler at he
  have hD' : (Fintype.card M.D : ℤ) = (univ.filter fun d => M.real (M.tail d)).card +
      4 * (univ.filter fun w => ¬ M.real w).card := by
    rw [← hD, hX]; push_cast; ring
  have hW' : (Fintype.card M.W : ℤ) = (univ.filter M.real).card +
      (univ.filter fun w => ¬ M.real w).card := by
    rw [← hW]; push_cast; ring
  linarith

/-- In a map with the local axioms, the darts with real tail number `2|E|`. -/
lemma card_real_darts {k : ℕ} (hl : M.Local k) :
    (univ.filter fun d => M.real (M.tail d)).card = 2 * Fintype.card M.E := by
  rw [card_eq_sum_card_fiberwise (f := M.own) (t := univ) (fun _ _ => mem_univ _)]
  rw [sum_congr rfl (g := fun _ => 2), sum_const, smul_eq_mul, card_univ, mul_comm]
  intro e _
  rw [← hl.ends e, filter_filter]

end OMA.AlbertsonFoundations.Maps.PMap
