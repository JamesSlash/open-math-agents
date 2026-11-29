import Albertson.PMap

/-!
# Cycle counts of permutations and the genus bound for combinatorial maps

`cyc π` is the number of cycles of `π` (fixed points included).  Main results:
* `card_merge`: adding one identification between two classes lowers the class count by one;
* `cyc_swap_merge` / `cyc_swap_split`: `swap a b * π` merges/splits cycles;
* `genus_bound`: `cyc α + cyc β + cyc (α * β) ≤ |X| + 2 · #components⟨α, β⟩`
  (a combinatorial map has genus `≥ 0`).
These are used to show that faces of a planarization with the Euler count are simple cycles.
-/

set_option linter.unusedSectionVars false

open Finset Equiv Classical
noncomputable section

namespace OMA.AlbertsonFoundations.PermCount

variable {X : Type*} [Fintype X]

/-- Merging two classes of a setoid lowers the number of classes by one. -/
lemma card_merge (r r' : Setoid X) (hle : r ≤ r') {a b : X} (hab : r' a b) (hnab : ¬ r a b)
    (hdesc : ∀ x y, r' x y → r x y ∨ ((r x a ∨ r x b) ∧ (r y a ∨ r y b))) :
    Fintype.card (Quotient r) = Fintype.card (Quotient r') + 1 := by
  let f : Quotient r → Quotient r' := Quotient.map id (fun x y h => hle h)
  have hf : ∀ x, f (Quotient.mk r x) = Quotient.mk r' x := fun x => rfl
  set qb := Quotient.mk r b
  have hinj : Set.InjOn f ((univ.erase qb : Finset (Quotient r)) : Set (Quotient r)) := by
    intro q1 h1 q2 h2 he
    induction q1 using Quotient.inductionOn with
    | h x =>
    induction q2 using Quotient.inductionOn with
    | h y =>
    simp only [coe_erase, coe_univ, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and,
      qb] at h1 h2
    rw [hf, hf, Quotient.eq] at he
    apply Quotient.sound
    rcases hdesc x y he with h | ⟨hx, hy⟩
    · exact h
    · have hx' : ¬ r x b := fun h => h1 (Quotient.sound h)
      have hy' : ¬ r y b := fun h => h2 (Quotient.sound h)
      have ha : r x a := hx.resolve_right hx'
      have hb : r y a := hy.resolve_right hy'
      exact r.trans ha (r.symm hb)
  have himg : (univ.erase qb).image f = univ := by
    rw [eq_univ_iff_forall]
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
    by_cases hx : r x b
    · refine mem_image.mpr ⟨Quotient.mk r a, mem_erase.mpr ⟨fun h => hnab (Quotient.exact h), mem_univ _⟩, ?_⟩
      rw [hf]; exact Quotient.sound (r'.trans hab (r'.symm (hle hx)))
    · exact mem_image.mpr ⟨Quotient.mk r x, mem_erase.mpr ⟨fun h => hx (Quotient.exact h), mem_univ _⟩, rfl⟩
  have h1 := card_image_of_injOn hinj
  rw [himg, card_univ, card_erase_of_mem (mem_univ _), card_univ] at h1
  have : 0 < Fintype.card (Quotient r) := Fintype.card_pos_iff.mpr ⟨qb⟩
  omega

open Discharge2 Maps

/-- Number of cycles (fixed points included). -/
def cyc (π : Perm X) : ℕ := Fintype.card (Quotient (Perm.SameCycle.setoid π))

lemma pow_mem_of_inv (f : Perm X) (S : Set X) (h : ∀ x ∈ S, f x ∈ S) :
    ∀ n : ℕ, ∀ x ∈ S, (f ^ n) x ∈ S
  | 0, _, hx => hx
  | n + 1, x, hx => by
    rw [pow_succ', Perm.mul_apply]; exact h _ (pow_mem_of_inv f S h n x hx)

lemma pow_agree (f g : Perm X) (S : Set X) (hS : ∀ x ∈ S, f x ∈ S) (hfg : ∀ x ∈ S, g x = f x) :
    ∀ n : ℕ, ∀ x ∈ S, (g ^ n) x = (f ^ n) x
  | 0, _, _ => rfl
  | n + 1, x, hx => by
    rw [pow_succ', Perm.mul_apply, pow_agree f g S hS hfg n x hx, pow_succ', Perm.mul_apply]
    exact hfg _ (pow_mem_of_inv f S hS n x hx)

lemma pow_swap_eq (π : Perm X) {a b : X} (hnab : ¬ π.SameCycle a b) :
    ∀ i, i < (orbitF π a).card → ((swap a b * π) ^ i) a = (π ^ i) a
  | 0, _ => rfl
  | i + 1, hi => by
    rw [pow_succ', Perm.mul_apply, pow_swap_eq π hnab i (by omega), pow_succ' π, Perm.mul_apply,
      Perm.mul_apply]
    apply swap_apply_of_ne_of_ne
    · intro h
      have h' : (π ^ (i + 1)) a = a := by rw [pow_succ', Perm.mul_apply]; exact h
      have := card_orbitF_le π a (Nat.succ_pos i) h'
      omega
    · intro h
      exact hnab ⟨((i + 1 : ℕ) : ℤ), by rw [zpow_natCast, pow_succ', Perm.mul_apply]; exact h⟩

lemma sc_of_swap (π : Perm X) {a b : X} (hnab : ¬ π.SameCycle a b) {z : X}
    (hz : π.SameCycle a z) : (swap a b * π).SameCycle a z := by
  obtain ⟨k, hk, rfl⟩ := exists_lt_card π hz
  exact ⟨(k : ℤ), by rw [zpow_natCast, pow_swap_eq π hnab k hk]⟩

/-- `swap a b * π` merges the (distinct) cycles of `a` and `b`. -/
theorem cyc_swap_merge (π : Perm X) {a b : X} (hnab : ¬ π.SameCycle a b) :
    cyc π = cyc (swap a b * π) + 1 := by
  set π' := swap a b * π with hπ'
  let U : Set X := {x | π.SameCycle a x ∨ π.SameCycle b x}
  have haU : a ∈ U := Or.inl (Perm.SameCycle.refl _ _)
  have hbU : b ∈ U := Or.inr (Perm.SameCycle.refl _ _)
  have hU : ∀ x ∈ U, π x ∈ U := fun x hx =>
    hx.imp (fun h => Perm.sameCycle_apply_right.mpr h) (fun h => Perm.sameCycle_apply_right.mpr h)
  have hU' : ∀ x ∈ U, π' x ∈ U := by
    intro x hx
    have := hU x hx
    show swap a b (π x) ∈ U
    rw [swap_apply_def]; split_ifs
    · exact hbU
    · exact haU
    · exact this
  have hC : ∀ x ∈ Uᶜ, π x ∈ Uᶜ := fun x hx h =>
    hx (h.imp (fun h => Perm.sameCycle_apply_right.mp h) (fun h => Perm.sameCycle_apply_right.mp h))
  have hCa : ∀ x ∈ Uᶜ, π' x = π x := by
    intro x hx
    have h := hC x hx
    show swap a b (π x) = π x
    apply swap_apply_of_ne_of_ne
    · intro e; rw [e] at h; exact h haU
    · intro e; rw [e] at h; exact h hbU
  have hnba : ¬ π.SameCycle b a := fun h => hnab h.symm
  have hsw : swap b a * π = π' := by rw [swap_comm]
  have Ha : ∀ z, π.SameCycle a z → π'.SameCycle a z := fun z hz => sc_of_swap π hnab hz
  have Hb : ∀ z, π.SameCycle b z → π'.SameCycle b z := fun z hz => hsw ▸ sc_of_swap π hnba hz
  have hab : π'.SameCycle a b := by
    have hk := card_orbitF_pos π a
    obtain ⟨j, hj⟩ : ∃ j, (orbitF π a).card = j + 1 := ⟨(orbitF π a).card - 1, by omega⟩
    refine ⟨((j + 1 : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast, pow_succ', Perm.mul_apply, pow_swap_eq π hnab j (by omega)]
    have e : π ((π ^ j) a) = a := by
      rw [← Perm.mul_apply, ← pow_succ', ← hj, pow_card_orbitF]
    rw [Perm.mul_apply, e, swap_apply_left]
  apply card_merge (Perm.SameCycle.setoid π) (Perm.SameCycle.setoid π') (a := a) (b := b)
  · intro x y (h : π.SameCycle x y)
    show π'.SameCycle x y
    by_cases hx : x ∈ U
    · rcases hx with hx | hx
      · exact (Ha x hx).symm.trans (Ha y (hx.trans h))
      · exact (Hb x hx).symm.trans (Hb y (hx.trans h))
    · obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
      exact ⟨(n : ℤ), by rw [zpow_natCast, pow_agree π π' Uᶜ hC hCa n x hx]⟩
  · exact hab
  · exact hnab
  · intro x y (h : π'.SameCycle x y)
    by_cases hx : x ∈ U
    · right
      obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
      have hy := pow_mem_of_inv π' U hU' n x hx
      exact ⟨hx.imp Perm.SameCycle.symm Perm.SameCycle.symm,
        hy.imp Perm.SameCycle.symm Perm.SameCycle.symm⟩
    · left
      obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
      exact ⟨(n : ℤ), by rw [zpow_natCast, ← pow_agree π π' Uᶜ hC hCa n x hx]⟩

/-- After `swap a b * π` with `a ≠ b` on one cycle, `a` and `b` lie on different cycles. -/
lemma not_sc_swap (π : Perm X) {a b : X} (hne : a ≠ b) (h : π.SameCycle a b) :
    ¬ (swap a b * π).SameCycle a b := by
  have hex : ∃ j, 0 < j ∧ (π ^ j) a = b := by
    obtain ⟨k, -, hk⟩ := exists_lt_card π h
    refine ⟨k, Nat.pos_of_ne_zero fun h0 => ?_, hk⟩
    subst h0; exact hne hk
  let j := Nat.find hex
  have hj : 0 < j ∧ (π ^ j) a = b := Nat.find_spec hex
  have hmin : ∀ i, 0 < i → i < j → (π ^ i) a ≠ b := fun i hi hij hb =>
    Nat.find_min hex hij ⟨hi, hb⟩
  let T : Set X := {x | ∃ i < j, (π ^ i) a = x}
  have hT : ∀ x ∈ T, (swap a b * π) x ∈ T := by
    rintro x ⟨i, hi, rfl⟩
    rw [Perm.mul_apply, ← Perm.mul_apply π, ← pow_succ']
    by_cases hij : i + 1 = j
    · rw [hij, hj.2, swap_apply_right]; exact ⟨0, hj.1, rfl⟩
    · have h1 : (π ^ (i + 1)) a ≠ b := hmin (i + 1) (Nat.succ_pos i) (by omega)
      have h2 : (π ^ (i + 1)) a ≠ a := by
        intro ha
        apply hmin (j - (i + 1)) (by omega) (by omega)
        have : (π ^ (j - (i + 1))) ((π ^ (i + 1)) a) = (π ^ j) a := by
          rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
        rw [ha] at this; rw [this, hj.2]
      rw [swap_apply_of_ne_of_ne h2 h1]; exact ⟨i + 1, by omega, rfl⟩
  have hbT : b ∉ T := by
    rintro ⟨i, hi, hb⟩
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact hne hb
    · exact hmin i hpos hi hb
  intro hs
  obtain ⟨n, hn⟩ := hs.exists_nat_pow_eq
  exact hbT (hn ▸ pow_mem_of_inv _ T hT n a ⟨0, hj.1, rfl⟩)

/-- `swap a b * π` splits the common cycle of `a ≠ b`. -/
theorem cyc_swap_split (π : Perm X) {a b : X} (hne : a ≠ b) (h : π.SameCycle a b) :
    cyc (swap a b * π) = cyc π + 1 := by
  have := cyc_swap_merge (swap a b * π) (not_sc_swap π hne h)
  rwa [← mul_assoc, swap_mul_self, one_mul] at this

/-- In general `swap a b * π` changes the cycle count by at most one upward. -/
theorem cyc_swap_le (π : Perm X) (a b : X) : cyc (swap a b * π) ≤ cyc π + 1 := by
  by_cases hab : a = b
  · subst hab; rw [swap_self, ← Perm.one_def, one_mul]; omega
  by_cases h : π.SameCycle a b
  · rw [cyc_swap_split π hab h]
  · have := cyc_swap_merge π h; omega

/-! ### Components and the genus bound -/

/-- Generators of the component relation of `⟨α, β⟩`. -/
def gen (α β : Perm X) (x y : X) : Prop := y = α x ∨ y = β x

/-- Components of the action of `⟨α, β⟩`. -/
def conn (α β : Perm X) : Setoid X := Relation.EqvGen.setoid (gen α β)

lemma conn_iff (α β : Perm X) (x y : X) : conn α β x y ↔ Relation.EqvGen (gen α β) x y := Iff.rfl

/-- Number of components. -/
def comp (α β : Perm X) : ℕ := Fintype.card (Quotient (conn α β))

lemma conn_le (α β : Perm X) (s : Setoid X) (h : ∀ x, s x (α x) ∧ s x (β x)) :
    ∀ x y, conn α β x y → s x y := by
  intro x y hxy
  rw [conn_iff] at hxy
  induction hxy with
  | rel x y h' => rcases h' with rfl | rfl
                  · exact (h x).1
                  · exact (h x).2
  | refl x => exact s.refl x
  | symm x y _ ih => exact s.symm ih
  | trans x y z _ _ ih1 ih2 => exact s.trans ih1 ih2

lemma conn_a (α β : Perm X) (x : X) : conn α β x (α x) := Relation.EqvGen.rel _ _ (Or.inl rfl)
lemma conn_b (α β : Perm X) (x : X) : conn α β x (β x) := Relation.EqvGen.rel _ _ (Or.inr rfl)

lemma sc_le_conn (α β : Perm X) {x y : X} (h : (α * β).SameCycle x y) : conn α β x y := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  induction n with
  | zero => exact (conn α β).refl x
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    refine (conn α β).trans (ih ⟨n, by rw [zpow_natCast]⟩) ?_
    rw [Perm.mul_apply]
    exact (conn α β).trans (conn_b α β _) (conn_a α β _)

lemma cyc_le (π : Perm X) : cyc π ≤ Fintype.card X :=
  Fintype.card_le_of_surjective (Quotient.mk _) Quotient.mk_surjective

lemma eq_one_of_cyc (π : Perm X) (h : cyc π = Fintype.card X) : π = 1 := by
  have hinj : Function.Injective (Quotient.mk (Perm.SameCycle.setoid π)) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨Quotient.mk_surjective, h.symm⟩ |>.1
  ext x
  have : Quotient.mk (Perm.SameCycle.setoid π) (π x) = Quotient.mk _ x :=
    Quotient.sound (Perm.SameCycle.symm (Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ _)))
  simpa using hinj this

lemma card_eq_of_setoid_eq {r r' : Setoid X} (h : r = r') :
    Fintype.card (Quotient r) = Fintype.card (Quotient r') := by subst h; rfl

lemma cyc_one : cyc (1 : Perm X) = Fintype.card X := by
  unfold cyc
  refine (Fintype.card_congr (Equiv.ofBijective (Quotient.mk _) ⟨?_, Quotient.mk_surjective⟩)).symm
  intro x y h
  obtain ⟨n, hn⟩ := (Quotient.exact h : Perm.SameCycle 1 x y)
  simpa using hn

lemma comp_one (α : Perm X) : comp α 1 = cyc α := by
  unfold comp cyc
  apply card_eq_of_setoid_eq
  ext x y
  constructor
  · intro h
    exact conn_le α 1 (Perm.SameCycle.setoid α) (fun x =>
      ⟨Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl α x), Perm.SameCycle.refl _ _⟩) x y h
  · intro h
    have h' : α.SameCycle x y := h
    have := sc_le_conn α 1 (by simpa using h')
    exact this

lemma conn_ab_of (α β : Perm X) {a : X} : conn α β a (β a) := conn_b α β a

/-- **Genus bound** (a combinatorial map has genus `≥ 0`):
`cyc α + cyc β + cyc (α β) ≤ |X| + 2 · #components`. -/
theorem genus_bound (α : Perm X) : ∀ (m : ℕ) (β : Perm X), Fintype.card X - cyc β = m →
    cyc α + cyc β + cyc (α * β) ≤ Fintype.card X + 2 * comp α β := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro β hm
  by_cases h1 : β = 1
  · subst h1; rw [cyc_one, mul_one, comp_one]; omega
  obtain ⟨a, ha⟩ : ∃ a, β a ≠ a := by
    by_contra h; push Not at h; exact h1 (Perm.ext h)
  set b := β a with hb
  set β₀ := β * swap a b with hβ₀
  have e1 : β₀ = swap b (β b) * β := by rw [hβ₀, mul_swap_eq_swap_mul]
  have hbb : b ≠ β b := by
    intro h; apply ha; exact (β.injective h).symm
  have hc0 : cyc β₀ = cyc β + 1 := by
    rw [e1]; exact cyc_swap_split β hbb (Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ _))
  have hβ : β = β₀ * swap a b := by rw [hβ₀, mul_assoc, swap_mul_self, mul_one]
  set π := α * β₀ with hπ
  have hαβ : α * β = swap (π a) (π b) * π := by
    rw [hβ, ← mul_assoc, ← hπ, mul_swap_eq_swap_mul]
  have hle0 := cyc_le β₀
  have hm' : Fintype.card X - cyc β₀ < m := by omega
  have IH := ih _ hm' β₀ rfl
  rw [← hπ] at IH
  -- β₀ steps are β-connected and vice versa
  have b0a : β₀ a = β b := by rw [hβ₀, Perm.mul_apply, swap_apply_left]
  have b0b : β₀ b = b := by rw [hβ₀, Perm.mul_apply, swap_apply_right]
  have b0x : ∀ x, x ≠ a → x ≠ b → β₀ x = β x := by
    intro x hxa hxb; rw [hβ₀, Perm.mul_apply, swap_apply_of_ne_of_ne hxa hxb]
  have hle : ∀ x y, conn α β₀ x y → conn α β x y := by
    apply conn_le α β₀ (conn α β)
    intro x
    refine ⟨conn_a α β x, ?_⟩
    by_cases hxa : x = a
    · subst hxa; rw [b0a]; exact (conn α β).trans (conn_b α β _) (conn_b α β _)
    by_cases hxb : x = b
    · rw [hxb, b0b]
    rw [b0x x hxa hxb]; exact conn_b α β x
  have hab : conn α β a b := conn_b α β a
  have hcyc := cyc_swap_le π (π a) (π b)
  rw [← hαβ] at hcyc
  by_cases h0 : conn α β₀ a b
  · have hge : ∀ x y, conn α β x y → conn α β₀ x y := by
      apply conn_le α β (conn α β₀)
      intro x
      refine ⟨conn_a α β₀ x, ?_⟩
      by_cases hxa : x = a
      · subst hxa
        have : β x = β₀ b := by rw [b0b]
        rw [this, b0b]; exact h0
      by_cases hxb : x = b
      · rw [hxb]
        have : β b = β₀ a := by rw [b0a]
        rw [this]; exact (conn α β₀).trans ((conn α β₀).symm h0) (conn_b α β₀ a)
      rw [← b0x x hxa hxb]; exact conn_b α β₀ x
    have hcomp : comp α β₀ = comp α β := by
      unfold comp; apply card_eq_of_setoid_eq
      ext x y; exact ⟨hle x y, hge x y⟩
    rw [hcomp] at IH
    omega
  · -- `a`, `b` in different components of `⟨α, β₀⟩`
    let G : X → Prop := fun x => conn α β₀ x a ∨ conn α β₀ x b
    have hG : ∀ x y, conn α β₀ x y → G y → G x := fun x y h hy =>
      hy.imp (fun h' => (conn α β₀).trans h h') (fun h' => (conn α β₀).trans h h')
    let Q : Setoid X := {
      r := fun x y => conn α β₀ x y ∨ (G x ∧ G y)
      iseqv := {
        refl := fun x => Or.inl ((conn α β₀).refl x)
        symm := fun h => h.imp (conn α β₀).symm (fun h => ⟨h.2, h.1⟩)
        trans := by
          rintro x y z (h1 | ⟨g1, g2⟩) (h2 | ⟨g3, g4⟩)
          · exact Or.inl ((conn α β₀).trans h1 h2)
          · exact Or.inr ⟨hG x y h1 g3, g4⟩
          · exact Or.inr ⟨g1, hG z y ((conn α β₀).symm h2) g2⟩
          · exact Or.inr ⟨g1, g4⟩ } }
    have hdesc : ∀ x y, conn α β x y → Q x y := by
      apply conn_le α β Q
      intro x
      refine ⟨Or.inl (conn_a α β₀ x), ?_⟩
      by_cases hxa : x = a
      · subst hxa
        exact Or.inr ⟨Or.inl ((conn α β₀).refl _), Or.inr ((conn α β₀).refl _)⟩
      by_cases hxb : x = b
      · rw [hxb]
        have : β b = β₀ a := by rw [b0a]
        rw [this]
        exact Or.inr ⟨Or.inr ((conn α β₀).refl _), Or.inl ((conn α β₀).symm (conn_b α β₀ a))⟩
      rw [← b0x x hxa hxb]; exact Or.inl (conn_b α β₀ x)
    have hcomp : comp α β₀ = comp α β + 1 :=
      card_merge (conn α β₀) (conn α β) hle hab h0 (fun x y h => hdesc x y h)
    have hnsc : ¬ π.SameCycle (π a) (π b) := by
      intro hs
      have h' := sc_le_conn α β₀ hs
      have ha' : conn α β₀ a (π a) := (conn α β₀).trans (conn_b α β₀ a) (conn_a α β₀ _)
      have hb' : conn α β₀ b (π b) := (conn α β₀).trans (conn_b α β₀ b) (conn_a α β₀ _)
      exact h0 ((conn α β₀).trans ha' ((conn α β₀).trans h' ((conn α β₀).symm hb')))
    have hm2 := cyc_swap_merge π hnsc
    rw [← hαβ] at hm2
    omega

/-- Connected maps (`comp = 1`) have genus `≥ 0`. -/
theorem genus_bound' (α β : Perm X) :
    cyc α + cyc β + cyc (α * β) ≤ Fintype.card X + 2 * comp α β :=
  genus_bound α _ β rfl

end OMA.AlbertsonFoundations.PermCount

#print axioms OMA.AlbertsonFoundations.PermCount.genus_bound'
