import Albertson.Alternation
import Albertson.OrbitCharge

/-!
# 2-planar discharging (local part)

Local combinatorics of the plane planarization `S.DH` of a clean, good, 2-planar drawing `D`.
The scheme (see PLAN.md, "Switch") is:
* R1: 0-real triangles take 1/3 per side;
* R2: 1-real triangles take 2/5 through their dummy–dummy side;
* R3: DDD corners take 1/5 from the opposite corner.
Here we prove the structural facts it needs.
-/

set_option linter.unusedSectionVars false

open Finset Classical Equiv

universe u

namespace OMA.AlbertsonFoundations.Discharge2

open PieceTrack KPlanar

/-! ### Generic facts about orbits of a permutation -/

section Perm

variable {α : Type*} [Fintype α] (c : Perm α)

/-- The orbit of `x` as a finset. -/
noncomputable def orbitF (x : α) : Finset α := univ.filter fun y => c.SameCycle x y

lemma mem_orbitF {x y : α} : y ∈ orbitF c x ↔ c.SameCycle x y := by simp [orbitF]

lemma self_mem_orbitF (x : α) : x ∈ orbitF c x := (mem_orbitF c).mpr (Perm.SameCycle.refl _ _)

lemma pow_mem_orbitF (x : α) (n : ℕ) : (c ^ n) x ∈ orbitF c x :=
  (mem_orbitF c).mpr ⟨(n : ℤ), by simp [zpow_natCast]⟩

lemma apply_mem_orbitF {x y : α} (h : y ∈ orbitF c x) : c y ∈ orbitF c x := by
  rw [mem_orbitF] at h ⊢; exact Perm.sameCycle_apply_right.mpr h

lemma orbitF_eq {x y : α} (h : y ∈ orbitF c x) : orbitF c y = orbitF c x := by
  rw [mem_orbitF] at h
  ext z; simp only [mem_orbitF]
  exact ⟨fun hz => h.trans hz, fun hz => h.symm.trans hz⟩

lemma pow_mod_of (x : α) {p : ℕ} (h : (c ^ p) x = x) (n : ℕ) :
    (c ^ n) x = (c ^ (n % p)) x := by
  have hq : ∀ q : ℕ, (c ^ (p * q)) x = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, h, ih]
  conv_lhs => rw [← Nat.mod_add_div n p, pow_add, Perm.mul_apply, hq]

lemma card_orbitF_le (x : α) {p : ℕ} (hp : 0 < p) (h : (c ^ p) x = x) :
    (orbitF c x).card ≤ p := by
  have hsub : orbitF c x ⊆ (range p).image (fun k => (c ^ k) x) := by
    intro y hy
    rw [mem_orbitF] at hy
    obtain ⟨n, rfl⟩ := hy.exists_nat_pow_eq
    rw [pow_mod_of c x h n]
    exact mem_image.mpr ⟨n % p, mem_range.mpr (Nat.mod_lt _ hp), rfl⟩
  exact (card_le_card hsub).trans (card_image_le.trans (by simp))

lemma pow_card_orbitF (x : α) : (c ^ (orbitF c x).card) x = x := by
  by_cases hx : c x = x
  · have : orbitF c x = {x} := by
      ext y; simp only [mem_orbitF, mem_singleton]
      exact ⟨fun h => (h.eq_of_left hx).symm, fun h => h ▸ Perm.SameCycle.refl _ _⟩
    rw [this, card_singleton, pow_one, hx]
  · have hs : orbitF c x = (c.cycleOf x).support := by
      ext y; rw [mem_orbitF, Perm.mem_support_cycleOf_iff' hx]
    rw [hs]
    have := c.pow_mod_card_support_cycleOf_self_apply ((c.cycleOf x).support.card) x
    simpa using this.symm

lemma pow_ne_self (x : α) {i : ℕ} (hi0 : 0 < i) (hi : i < (orbitF c x).card) :
    (c ^ i) x ≠ x := fun h => absurd (card_orbitF_le c x hi0 h) (by omega)

lemma pow_inj_lt (x : α) {i j : ℕ} (hij : i < j) (hj : j < (orbitF c x).card) :
    (c ^ i) x ≠ (c ^ j) x := by
  intro h
  apply pow_ne_self c x (i := j - i) (by omega) (by omega)
  apply (c ^ i).injective
  rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hij.le, h]

lemma sum_orbitF_shift {β : Type*} [AddCommMonoid β] (x : α) (F : α → β) :
    ∑ y ∈ orbitF c x, F (c y) = ∑ y ∈ orbitF c x, F y := by
  refine Finset.sum_nbij' (fun y => c y) (fun y => c.symm y) ?_ ?_ ?_ ?_ ?_
  · intro y hy; exact apply_mem_orbitF c hy
  · intro y hy
    rw [mem_orbitF] at hy ⊢
    have : c.SameCycle x (c (c.symm y)) := by simpa using hy
    exact Perm.sameCycle_apply_right.mp this
  · intro y _; simp
  · intro y _; simp
  · intro y _; rfl

lemma card_orbitF_pos (x : α) : 0 < (orbitF c x).card := card_pos.mpr ⟨x, self_mem_orbitF c x⟩

/-- Small orbits, explicitly. -/
lemma orbit3 (x : α) (h3 : (orbitF c x).card = 3) :
    c (c (c x)) = x ∧ c x ≠ x ∧ c (c x) ≠ x ∧ c (c x) ≠ c x := by
  have hp := pow_card_orbitF c x
  rw [h3] at hp
  have h1 := pow_ne_self c x (i := 1) (by norm_num) (by omega)
  have h2 := pow_ne_self c x (i := 2) (by norm_num) (by omega)
  have h12 := pow_inj_lt c x (i := 1) (j := 2) (by norm_num) (by omega)
  simp only [pow_succ, pow_zero, one_mul, Perm.mul_apply] at hp h1 h2 h12
  exact ⟨hp, h1, h2, Ne.symm h12⟩

lemma orbit3_eq (x : α) (h3 : (orbitF c x).card = 3) :
    orbitF c x = {x, c x, c (c x)} := by
  obtain ⟨-, h1, h2, h21⟩ := orbit3 c x h3
  symm
  apply eq_of_subset_of_card_le
  · intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact self_mem_orbitF c _
    · exact apply_mem_orbitF c (self_mem_orbitF c _)
    · exact apply_mem_orbitF c (apply_mem_orbitF c (self_mem_orbitF c _))
  · rw [h3, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simpa using h21.symm
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨h1.symm, h2.symm⟩

lemma orbit4 (x : α) (h4 : (orbitF c x).card = 4) :
    c (c (c (c x))) = x ∧ orbitF c x = {x, c x, c (c x), c (c (c x))} ∧
      c x ≠ x ∧ c (c x) ≠ x ∧ c (c (c x)) ≠ x ∧ c (c x) ≠ c x ∧
      c (c (c x)) ≠ c x ∧ c (c (c x)) ≠ c (c x) := by
  have hp := pow_card_orbitF c x
  rw [h4] at hp
  have h1 := pow_ne_self c x (i := 1) (by norm_num) (by omega)
  have h2 := pow_ne_self c x (i := 2) (by norm_num) (by omega)
  have h3 := pow_ne_self c x (i := 3) (by norm_num) (by omega)
  have h12 := pow_inj_lt c x (i := 1) (j := 2) (by norm_num) (by omega)
  have h13 := pow_inj_lt c x (i := 1) (j := 3) (by norm_num) (by omega)
  have h23 := pow_inj_lt c x (i := 2) (j := 3) (by norm_num) (by omega)
  simp only [pow_succ, pow_zero, one_mul, Perm.mul_apply] at hp h1 h2 h3 h12 h13 h23
  refine ⟨hp, ?_, h1, h2, h3, Ne.symm h12, Ne.symm h13, Ne.symm h23⟩
  symm
  apply eq_of_subset_of_card_le
  · intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact self_mem_orbitF c _
    · exact apply_mem_orbitF c (self_mem_orbitF c _)
    · exact apply_mem_orbitF c (apply_mem_orbitF c (self_mem_orbitF c _))
    · exact apply_mem_orbitF c (apply_mem_orbitF c (apply_mem_orbitF c (self_mem_orbitF c _)))
  · rw [h4, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simpa using h23
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨h12, h13⟩
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨h1.symm, h2.symm, h3.symm⟩

lemma sum_orbit4 {β : Type*} [AddCommMonoid β] (x : α) (h4 : (orbitF c x).card = 4)
    (f : α → β) :
    ∑ y ∈ orbitF c x, f y = f x + (f (c x) + (f (c (c x)) + f (c (c (c x))))) := by
  obtain ⟨-, hO, n1, n2, n3, n21, n31, n32⟩ := orbit4 c x h4
  rw [hO, sum_insert, sum_insert, sum_insert, sum_singleton]
  · simpa using n32.symm
  · simp only [mem_insert, mem_singleton, not_or]; exact ⟨n21.symm, n31.symm⟩
  · simp only [mem_insert, mem_singleton, not_or]; exact ⟨n1.symm, n2.symm, n3.symm⟩

/-- A transitive permutation of a 4-element type. -/
lemma cyc4 {T : Type*} [Fintype T] (c : Perm T) (hT : Fintype.card T = 4)
    (htr : ∀ x y, ∃ n : ℕ, (c ^ n) x = y) (x : T) :
    c x ≠ x ∧ c (c x) ≠ x ∧ c (c (c (c x))) = x := by
  have hO : orbitF c x = univ := by
    ext y; simp only [mem_orbitF, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := htr x y
    exact ⟨(n : ℤ), by simpa [zpow_natCast] using hn⟩
  have h4 : (orbitF c x).card = 4 := by rw [hO, card_univ, hT]
  obtain ⟨hp, -, h1, h2, -⟩ := orbit4 c x h4
  exact ⟨h1, h2, hp⟩

end Perm

/-! ### The planarization -/

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
  {D : OrdinaryPolygonalDrawing G} (S : PState G D) (P : PlaneFaceData S.H S.DH)

/-- Dummy vertices. -/
def IsD (w : S.W) : Prop := w ∉ Set.range S.ι

/-- The clockwise rotation successor, as a function on darts. -/
noncomputable def nx (d : S.H.Dart) : S.H.Dart := (P.clockwiseNext d.toProd.1 ⟨d, rfl⟩).1

lemma nx_fst (d : S.H.Dart) : (nx S P d).toProd.1 = d.toProd.1 := (P.clockwiseNext _ _).2

lemma nx_val (z : S.W) (x : {d : S.H.Dart // d.toProd.1 = z}) :
    nx S P x.1 = (P.clockwiseNext z x).1 := by
  obtain ⟨d, rfl⟩ := x; rfl

lemma sc_eq (d : S.H.Dart) : P.successor d = nx S P d.symm := P.successor_eq_clockwiseNext d

lemma sc_fst (d : S.H.Dart) : (P.successor d).toProd.1 = d.toProd.2 := P.successor_tail d

/-- The owner (an edge of `G`) of a dart. -/
noncomputable def own' (d : S.H.Dart) : G.edgeFinset := S.own (P.dartEdge d)

lemma dartEdge_symm (d : S.H.Dart) : P.dartEdge d.symm = P.dartEdge d :=
  Subtype.ext (by rw [P.dartEdge_eq, P.dartEdge_eq, SimpleGraph.Dart.edge_symm])

lemma own_symm (d : S.H.Dart) : own' S P d.symm = own' S P d := by
  unfold own'; rw [dartEdge_symm]

lemma fst_mem (d : S.H.Dart) : d.toProd.1 ∈ (P.dartEdge d).1 := by
  rw [P.dartEdge_eq]; exact Sym2.mem_mk_left _ _

lemma snd_mem (d : S.H.Dart) : d.toProd.2 ∈ (P.dartEdge d).1 := by
  rw [P.dartEdge_eq]; exact Sym2.mem_mk_right _ _

lemma card_rot (z : S.W) (hz : IsD S z) :
    Fintype.card {d : S.H.Dart // d.toProd.1 = z} = 4 := by
  rw [Fintype.card_subtype, ← S.deg_dummy z hz, ← S.H.dart_fst_fiber_card_eq_degree z]

lemma rot_facts (d : S.H.Dart) (hz : IsD S d.toProd.1) :
    nx S P d ≠ d ∧ nx S P (nx S P d) ≠ d ∧ nx S P (nx S P (nx S P (nx S P d))) = d := by
  set z := d.toProd.1
  obtain ⟨h1, h2, h4⟩ := cyc4 (P.clockwiseNext z) (card_rot S z hz)
    (fun x y => P.clockwiseNext_transitive z x y) ⟨d, rfl⟩
  have e1 : nx S P d = (P.clockwiseNext z ⟨d, rfl⟩).1 := nx_val S P z ⟨d, rfl⟩
  have e2 : nx S P (nx S P d) = (P.clockwiseNext z (P.clockwiseNext z ⟨d, rfl⟩)).1 := by
    rw [e1, nx_val S P z]
  have e4 : nx S P (nx S P (nx S P (nx S P d))) = (P.clockwiseNext z (P.clockwiseNext z
      (P.clockwiseNext z (P.clockwiseNext z ⟨d, rfl⟩)))).1 := by
    rw [e2, nx_val S P z, nx_val S P z]
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; exact fun h => h1 (Subtype.ext h)
  · rw [e2]; exact fun h => h2 (Subtype.ext h)
  · rw [e4, h4]

lemma nx_inj {a b : S.H.Dart} (h : nx S P a = nx S P b) : a = b := by
  have hf : a.toProd.1 = b.toProd.1 := by rw [← nx_fst S P a, ← nx_fst S P b, h]
  have h' : (P.clockwiseNext a.toProd.1 ⟨a, rfl⟩).1 = (P.clockwiseNext a.toProd.1 ⟨b, hf.symm⟩).1 := by
    rw [← nx_val S P, ← nx_val S P]; exact h
  have := (P.clockwiseNext a.toProd.1).injective (Subtype.ext h')
  exact congrArg Subtype.val this

variable (hcl : Clean.Clean D)

include hcl in
lemma alt' (d : S.H.Dart) (hz : IsD S d.toProd.1) : own' S P (nx S P d) ≠ own' S P d :=
  Alternation.alternation S P hcl d.toProd.1 hz ⟨d, rfl⟩

include hcl in
lemma own_nx2 (d : S.H.Dart) (hz : IsD S d.toProd.1) :
    own' S P (nx S P (nx S P d)) = own' S P d := by
  obtain ⟨g, h, -, -, hinc, -, -⟩ := S.dummy d.toProd.1 hz
  have m0 := hinc _ (fst_mem S P d)
  have m1 := hinc _ (by rw [← nx_fst S P d]; exact fst_mem S P (nx S P d))
  have m2 := hinc _ (by rw [← nx_fst S P d, ← nx_fst S P (nx S P d)];
                        exact fst_mem S P (nx S P (nx S P d)))
  have a1 := alt' S P hcl d hz
  have a2 := alt' S P hcl (nx S P d) (by rw [nx_fst]; exact hz)
  unfold own' at a1 a2 ⊢
  rcases m0 with h0 | h0 <;> rcases m1 with h1 | h1 <;> rcases m2 with h2 | h2 <;>
    simp_all

lemma vp_mem_ec (w : S.W) (hw : IsD S w) (e : S.H.edgeFinset) (he : w ∈ e.1) :
    S.DH.vertexPlacement w ∈ edgeCrossings D (S.own e) := by
  obtain ⟨g, h, hgh, -, -, cg, ch⟩ := S.dummy w hw
  obtain ⟨eg, heg⟩ := card_pos.mp (by rw [cg]; norm_num :
    0 < (univ.filter fun e : S.H.edgeFinset => w ∈ e.1 ∧ S.own e = g).card)
  obtain ⟨eh, heh⟩ := card_pos.mp (by rw [ch]; norm_num :
    0 < (univ.filter fun e : S.H.edgeFinset => w ∈ e.1 ∧ S.own e = h).card)
  simp only [mem_filter, mem_univ, true_and] at heg heh
  have pg := S.dummy_pos w hw eg heg.1
  have ph := S.dummy_pos w hw eh heh.1
  rw [heg.2] at pg; rw [heh.2] at ph
  unfold edgeCrossings
  exact mem_filter.mpr ⟨(D.crossingSet_spec _).mpr ⟨g, h, hgh, pg, ph⟩, S.dummy_pos w hw e he⟩

variable (hk : IsKPlanar D 2)

include hk in
lemma three_dummies (A : G.edgeFinset) (w₁ w₂ w₃ : S.W) (h₁ : IsD S w₁) (h₂ : IsD S w₂)
    (h₃ : IsD S w₃) (e₁ e₂ e₃ : S.H.edgeFinset) (m₁ : w₁ ∈ e₁.1) (m₂ : w₂ ∈ e₂.1)
    (m₃ : w₃ ∈ e₃.1) (o₁ : S.own e₁ = A) (o₂ : S.own e₂ = A) (o₃ : S.own e₃ = A)
    (n12 : w₁ ≠ w₂) (n13 : w₁ ≠ w₃) (n23 : w₂ ≠ w₃) : False := by
  have p1 := vp_mem_ec S w₁ h₁ e₁ m₁; rw [o₁] at p1
  have p2 := vp_mem_ec S w₂ h₂ e₂ m₂; rw [o₂] at p2
  have p3 := vp_mem_ec S w₃ h₃ e₃ m₃; rw [o₃] at p3
  have inj := S.DH.vertexPlacement_injective
  have hsub : ({S.DH.vertexPlacement w₁, S.DH.vertexPlacement w₂, S.DH.vertexPlacement w₃} :
      Finset _) ⊆ edgeCrossings D A := by
    intro p hp; simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hc := card_le_card hsub
  rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] at hc
  · have := hk A; omega
  · simp only [mem_singleton]; exact fun h => n23 (inj h)
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h => n12 (inj h), fun h => n13 (inj h)⟩

include hk in
/-- At a dummy, if one piece of an owner runs to another dummy, the other piece of the same owner
ends at a real vertex. -/
lemma kmid (e e' : S.H.Dart) (hf : e.toProd.1 = e'.toProd.1) (hz : IsD S e.toProd.1)
    (hne : e ≠ e') (ho : own' S P e = own' S P e') (hd : IsD S e.toProd.2) :
    ¬ IsD S e'.toProd.2 := by
  intro hd'
  refine three_dummies S hk (own' S P e) e.toProd.1 e.toProd.2 e'.toProd.2 hz hd hd'
    (P.dartEdge e) (P.dartEdge e) (P.dartEdge e') (fst_mem S P e) (snd_mem S P e)
    (snd_mem S P e') rfl rfl ho.symm e.fst_ne_snd (hf ▸ e'.fst_ne_snd) ?_
  intro h
  exact hne (SimpleGraph.Dart.ext _ _ (Prod.ext hf h))

include hcl hk in
/-- **Opposite corners.** If the corner opposite to the corner of `d` at its head is DDD, then the
corner of `d` is RDR. -/
lemma opp_corner (d : S.H.Dart) (hz : IsD S d.toProd.2)
    (h2 : IsD S (nx S P (nx S P d.symm)).toProd.2)
    (h3 : IsD S (nx S P (nx S P (nx S P d.symm))).toProd.2) :
    ¬ IsD S d.toProd.1 ∧ ¬ IsD S (P.successor d).toProd.2 := by
  have hz0 : IsD S d.symm.toProd.1 := hz
  have hz1 : IsD S (nx S P d.symm).toProd.1 := by rw [nx_fst]; exact hz
  constructor
  · have := kmid S P hk (nx S P (nx S P d.symm)) d.symm (by rw [nx_fst, nx_fst])
      (by rw [nx_fst, nx_fst]; exact hz0) (rot_facts S P d.symm hz0).2.1
      (own_nx2 S P hcl d.symm hz0) h2
    exact this
  · rw [sc_eq]
    exact kmid S P hk (nx S P (nx S P (nx S P d.symm))) (nx S P d.symm)
      (by rw [nx_fst, nx_fst]) (by rw [nx_fst, nx_fst, nx_fst]; exact hz0)
      (rot_facts S P _ hz1).2.1 (own_nx2 S P hcl _ hz1) h3


/-! ### Faces (successor orbits) -/

/-- Number of darts with real tail in a set of darts. -/
noncomputable def rc (O : Finset S.H.Dart) : ℕ := (O.filter fun x => ¬ IsD S x.toProd.1).card

/-- 0-real triangle. -/
def T0 (e : S.H.Dart) : Prop :=
  (orbitF P.successor e).card = 3 ∧ rc S (orbitF P.successor e) = 0

/-- 1-real triangle. -/
def T1 (e : S.H.Dart) : Prop :=
  (orbitF P.successor e).card = 3 ∧ rc S (orbitF P.successor e) = 1

lemma tails_dummy {O : Finset S.H.Dart} (h : rc S O = 0) : ∀ x ∈ O, IsD S x.toProd.1 := by
  intro x hx
  unfold rc at h
  rw [card_eq_zero, filter_eq_empty_iff] at h
  exact not_not.mp (h hx)

lemma real_of {w : S.W} (h : ¬ IsD S w) : ∃ v, S.ι v = w := by
  unfold IsD at h; push_neg at h; exact h

lemma pred_eq (e : S.H.Dart) (hz : IsD S e.toProd.1) :
    P.successor (nx S P (nx S P (nx S P e))).symm = e := by
  rw [sc_eq, SimpleGraph.Dart.symm_symm]; exact (rot_facts S P e hz).2.2

lemma sc_symm (e : S.H.Dart) : P.successor e.symm = nx S P e := by
  rw [sc_eq, SimpleGraph.Dart.symm_symm]

include hcl hk in
lemma across (d : S.H.Dart) (hz0 : IsD S d.toProd.1) (hz1 : IsD S d.toProd.2) :
    (IsD S (P.successor d).toProd.2 → ¬ IsD S (nx S P (nx S P (nx S P d.symm))).toProd.2) ∧
    (IsD S (nx S P (nx S P (nx S P d))).toProd.2 → ¬ IsD S (nx S P d).toProd.2) := by
  have h0 : IsD S d.symm.toProd.1 := hz1
  have h1 : IsD S (nx S P d.symm).toProd.1 := by rw [nx_fst]; exact h0
  have h1' : IsD S (nx S P d).toProd.1 := by rw [nx_fst]; exact hz0
  constructor
  · intro hd
    rw [sc_eq] at hd
    exact kmid S P hk (nx S P d.symm) (nx S P (nx S P (nx S P d.symm))) (by simp only [nx_fst])
      h1 (rot_facts S P _ h1).2.1.symm (own_nx2 S P hcl _ h1).symm hd
  · intro hd
    exact kmid S P hk (nx S P (nx S P (nx S P d))) (nx S P d) (by simp only [nx_fst])
      (by rw [nx_fst, nx_fst]; exact h1') (rot_facts S P _ h1').2.1 (own_nx2 S P hcl _ h1') hd

lemma tri_across (x : S.H.Dart) (hz1 : IsD S x.toProd.2)
    (h3 : (orbitF P.successor x.symm).card = 3) :
    (nx S P (nx S P (nx S P x.symm))).toProd.2 = (nx S P x).toProd.2 := by
  obtain ⟨hcyc, -, -, -⟩ := orbit3 P.successor x.symm h3
  have hp := pred_eq S P x.symm hz1
  have : (nx S P (nx S P (nx S P x.symm))).symm = P.successor (P.successor x.symm) := by
    apply P.successor.injective; rw [hp, hcyc]
  have h' := congrArg (fun d : S.H.Dart => d.toProd.1) this
  rw [sc_fst, sc_symm] at h'
  exact h'

lemma sameCycle_pred (y : S.H.Dart) : P.successor.SameCycle (P.successor y) y :=
  (Perm.sameCycle_apply_right.mpr (Perm.SameCycle.refl _ _) : P.successor.SameCycle y _).symm

include hcl hk in
/-- **Across a 0-real triangle** lie two distinct real vertices. -/
lemma p2 (e : S.H.Dart) (h : T0 S P e) : 2 ≤ rc S (orbitF P.successor e.symm) := by
  obtain ⟨h3, h0⟩ := h
  have hall := tails_dummy S h0
  obtain ⟨hcyc, -, -, -⟩ := orbit3 P.successor e h3
  have m0 := self_mem_orbitF P.successor e
  have m1 := apply_mem_orbitF _ m0
  have m2 := apply_mem_orbitF _ m1
  have hz0 : IsD S e.toProd.1 := hall _ m0
  have hz1 : IsD S e.toProd.2 := by rw [← sc_fst S P e]; exact hall _ m1
  have hz2 : IsD S (P.successor e).toProd.2 := by rw [← sc_fst S P]; exact hall _ m2
  have hpred : P.successor (P.successor e) = (nx S P (nx S P (nx S P e))).symm := by
    apply P.successor.injective; rw [hcyc, pred_eq S P e hz0]
  have hz3 : IsD S (nx S P (nx S P (nx S P e))).toProd.2 := by
    have := hall _ m2; rw [hpred] at this; exact this
  have hy := (across S P hcl hk e hz0 hz1).1 hz2
  have hq := (across S P hcl hk e hz0 hz1).2 hz3
  set y := nx S P (nx S P (nx S P e.symm)) with hydef
  set q := nx S P e with hqdef
  have my : y.symm ∈ orbitF P.successor e.symm := by
    rw [mem_orbitF]
    have hs := sameCycle_pred S P y.symm
    rw [pred_eq S P e.symm hz1] at hs
    exact hs
  have mq : P.successor q ∈ orbitF P.successor e.symm := by
    rw [hqdef, ← sc_symm]
    exact apply_mem_orbitF _ (apply_mem_orbitF _ (self_mem_orbitF _ _))
  -- the two real tails differ
  have hne : y.toProd.2 ≠ q.toProd.2 := by
    intro heq
    have h1 : IsD S (nx S P e.symm).toProd.1 := by rw [nx_fst]; exact hz1
    have oy : own' S P y = own' S P (P.successor e) := by
      rw [hydef, own_nx2 S P hcl _ h1, sc_eq]
    have hq1 : IsD S (nx S P e).toProd.1 := by rw [nx_fst]; exact hz0
    have oq : own' S P q = own' S P (P.successor (P.successor e)) := by
      rw [hpred, own_symm, hqdef, ← own_nx2 S P hcl _ hq1]
    have hBC : own' S P (P.successor (P.successor e)) ≠ own' S P (P.successor e) := by
      have := alt' S P hcl (P.successor e).symm hz2
      rw [← sc_eq, own_symm] at this; exact this
    obtain ⟨g, h, -, hd, hinc, -, -⟩ := S.dummy _ hz2
    have iB := hinc _ (snd_mem S P (P.successor e))
    have iC := hinc _ (by have := fst_mem S P (P.successor (P.successor e)); rwa [sc_fst] at this)
    obtain ⟨b, hb⟩ := real_of S hy
    have bB : b ∈ (own' S P y).1 := S.real_mem b _ (by rw [hb]; exact snd_mem S P y)
    have bC : b ∈ (own' S P q).1 := S.real_mem b _ (by rw [hb, heq]; exact snd_mem S P q)
    rw [oy] at bB; rw [oq] at bC
    unfold own' at bB bC hBC
    rcases iB with hB | hB <;> rcases iC with hC | hC <;> rw [hB] at bB hBC <;>
      rw [hC] at bC hBC
    · exact hBC rfl
    · exact hd b bB bC
    · exact hd b bC bB
    · exact hBC rfl
  unfold rc
  refine Finset.one_lt_card.mpr ⟨y.symm, ?_, P.successor q, ?_, ?_⟩
  · exact mem_filter.mpr ⟨my, hy⟩
  · refine mem_filter.mpr ⟨mq, ?_⟩; rw [sc_fst]; exact hq
  · intro h
    have := congrArg (fun d : S.H.Dart => d.toProd.1) h
    rw [sc_fst] at this
    exact hne this

variable (hg : PlanarizeGood.Good D)

include hcl hk hg in
/-- **Across the dummy–dummy side of a 1-real triangle** there is no deficient triangle. -/
lemma p3 (e : S.H.Dart) (h : T1 S P e) (hz0 : IsD S e.toProd.1) (hz1 : IsD S e.toProd.2) :
    ¬ T0 S P e.symm ∧ ¬ T1 S P e.symm := by
  obtain ⟨h3, h1⟩ := h
  constructor
  · intro h0
    have := p2 S P hcl hk e.symm h0
    rw [SimpleGraph.Dart.symm_symm] at this; omega
  · rintro ⟨h3', h1'⟩
    obtain ⟨hcyc, -, -, -⟩ := orbit3 _ e h3
    have hO := orbit3_eq _ e h3
    have ha : ¬ IsD S (P.successor e).toProd.2 := by
      intro hd
      have : rc S (orbitF P.successor e) = 0 := by
        unfold rc; rw [hO, card_eq_zero, filter_eq_empty_iff]
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact not_not.mpr hz0
        · rw [sc_fst]; exact not_not.mpr hz1
        · rw [sc_fst]; exact not_not.mpr hd
      omega
    have hO' := orbit3_eq _ e.symm h3'
    have ht : ¬ IsD S (nx S P e).toProd.2 := by
      intro hd
      have : rc S (orbitF P.successor e.symm) = 0 := by
        unfold rc; rw [hO', card_eq_zero, filter_eq_empty_iff]
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact not_not.mpr hz1
        · rw [sc_fst]; exact not_not.mpr hz0
        · rw [sc_fst, sc_symm]; exact not_not.mpr hd
      omega
    have htri := tri_across S P e hz1 h3'
    have hpred : P.successor (P.successor e) = (nx S P (nx S P (nx S P e))).symm := by
      apply P.successor.injective; rw [hcyc, pred_eq S P e hz0]
    set y := nx S P (nx S P (nx S P e.symm)) with hydef
    set q := nx S P e with hqdef
    have h1s : IsD S (nx S P e.symm).toProd.1 := by rw [nx_fst]; exact hz1
    have hq1 : IsD S (nx S P e).toProd.1 := by rw [nx_fst]; exact hz0
    have oy : own' S P y = own' S P (P.successor e) := by
      rw [hydef, own_nx2 S P hcl _ h1s, sc_eq]
    have oq : own' S P q = own' S P (P.successor (P.successor e)) := by
      rw [hpred, own_symm, hqdef, ← own_nx2 S P hcl _ hq1]
    have hat : (P.successor e).toProd.2 ≠ q.toProd.2 := by
      intro heq
      apply (rot_facts S P _ h1s).2.1
      apply SimpleGraph.Dart.ext
      refine Prod.ext (by rw [nx_fst, nx_fst, nx_fst]) ?_
      rw [htri, ← heq, sc_eq]
    obtain ⟨a, ha'⟩ := real_of S ha
    obtain ⟨t, ht'⟩ := real_of S ht
    have hat' : a ≠ t := fun h => hat (by rw [← ha', ← ht', h])
    have aB1 : a ∈ (own' S P (P.successor e)).1 :=
      S.real_mem a _ (by rw [ha']; exact snd_mem S P _)
    have tB1 : t ∈ (own' S P (P.successor e)).1 := by
      rw [← oy]; exact S.real_mem t _ (by rw [ht', ← htri]; exact snd_mem S P _)
    have tB0 : t ∈ (own' S P (P.successor (P.successor e))).1 := by
      rw [← oq]; exact S.real_mem t _ (by rw [ht']; exact snd_mem S P _)
    have aB0 : a ∈ (own' S P (P.successor (P.successor e))).1 :=
      S.real_mem a _ (by rw [ha', ← sc_fst S P (P.successor e)]; exact fst_mem S P _)
    have hB : own' S P (P.successor (P.successor e)) = own' S P (P.successor e) := by
      apply Subtype.ext
      rw [(Sym2.mem_and_mem_iff hat').mp ⟨aB0, tB0⟩, (Sym2.mem_and_mem_iff hat').mp ⟨aB1, tB1⟩]
    have hAB : own' S P (P.successor e) ≠ own' S P e := by
      have := alt' S P hcl e.symm hz1
      rw [← sc_eq, own_symm] at this; exact this
    have p0A := S.dummy_pos _ hz0 (P.dartEdge e) (fst_mem S P e)
    have p1A := S.dummy_pos _ hz1 (P.dartEdge e) (snd_mem S P e)
    have p0B := S.dummy_pos _ hz0 (P.dartEdge q) (by rw [← nx_fst S P e]; exact fst_mem S P _)
    have p1B := S.dummy_pos _ hz1 (P.dartEdge (P.successor e))
      (by rw [← sc_fst S P e]; exact fst_mem S P _)
    change _ ∈ (D.edgeArc (own' S P q)).relativeInterior at p0B
    change _ ∈ (D.edgeArc (own' S P (P.successor e))).relativeInterior at p1B
    rw [oq, hB] at p0B
    have := hg.2 _ _ hAB _ _ p0B p0A p1B p1A
    exact e.fst_ne_snd (S.DH.vertexPlacement_injective this)

include hcl hk in
/-- **In a 0-real quadrilateral**, two opposite sides are not both demanded. -/
lemma p4 (e : S.H.Dart) (h4 : (orbitF P.successor e).card = 4)
    (h0 : rc S (orbitF P.successor e) = 0) :
    ¬ ((T0 S P e.symm ∨ T1 S P e.symm) ∧
      (T0 S P (P.successor (P.successor e)).symm ∨ T1 S P (P.successor (P.successor e)).symm)) := by
  rintro ⟨hA, hC⟩
  obtain ⟨hcyc, -, n1, -, -, -, -, -⟩ := orbit4 _ e h4
  have hall := tails_dummy S h0
  set e1 := P.successor e with he1
  set e2 := P.successor e1 with he2
  set e3 := P.successor e2 with he3
  have m0 := self_mem_orbitF P.successor e
  have m1 : e1 ∈ _ := apply_mem_orbitF _ m0
  have m2 : e2 ∈ _ := apply_mem_orbitF _ m1
  have m3 : e3 ∈ _ := apply_mem_orbitF _ m2
  have z0 : IsD S e.toProd.1 := hall _ m0
  have z1 : IsD S e.toProd.2 := by rw [← sc_fst S P e]; exact hall _ m1
  have z2 : IsD S e1.toProd.2 := by rw [← sc_fst S P e1]; exact hall _ m2
  have z3 : IsD S e2.toProd.2 := by rw [← sc_fst S P e2]; exact hall _ m3
  have z2' : IsD S e2.toProd.1 := hall _ m2
  have nT0 : ∀ x ∈ orbitF P.successor e, ¬ T0 S P x.symm := by
    intro x hx h
    have := p2 S P hcl hk x.symm h
    rw [SimpleGraph.Dart.symm_symm, orbitF_eq _ hx] at this; omega
  have hA' : T1 S P e.symm := hA.resolve_left (nT0 e m0)
  have hC' : T1 S P e2.symm := hC.resolve_left (nT0 e2 m2)
  have tA := tri_across S P e z1 hA'.1
  have tC := tri_across S P e2 z3 hC'.1
  have rA := (across S P hcl hk e z0 z1).1 (by rw [← he1]; exact z2)
  have rC := (across S P hcl hk e2 z2' z3).1 (by rw [← he3, ← sc_fst S P e3, hcyc]; exact z0)
  -- predecessors
  have pe : e3 = (nx S P (nx S P (nx S P e))).symm := by
    apply P.successor.injective; rw [hcyc, pred_eq S P e z0]
  have pe2 : e1 = (nx S P (nx S P (nx S P e2))).symm := by
    apply P.successor.injective; rw [pred_eq S P e2 z2']
  have h1s : IsD S (nx S P e.symm).toProd.1 := by rw [nx_fst]; exact z1
  have h2s : IsD S (nx S P e2.symm).toProd.1 := by rw [nx_fst]; exact z3
  have hq0 : IsD S (nx S P e).toProd.1 := by rw [nx_fst]; exact z0
  have hq2 : IsD S (nx S P e2).toProd.1 := by rw [nx_fst]; exact z2'
  have oy0 : own' S P (nx S P (nx S P (nx S P e.symm))) = own' S P e1 := by
    rw [own_nx2 S P hcl _ h1s, he1, sc_eq]
  have oq0 : own' S P (nx S P e) = own' S P e3 := by
    rw [pe, own_symm, ← own_nx2 S P hcl _ hq0]
  have oy2 : own' S P (nx S P (nx S P (nx S P e2.symm))) = own' S P e3 := by
    rw [own_nx2 S P hcl _ h2s, he3, sc_eq]
  have oq2 : own' S P (nx S P e2) = own' S P e1 := by
    rw [pe2, own_symm, ← own_nx2 S P hcl _ hq2]
  obtain ⟨r1, hr1⟩ := real_of S rA
  obtain ⟨r2, hr2⟩ := real_of S rC
  have r1B : r1 ∈ (own' S P e1).1 := by
    rw [← oy0]; exact S.real_mem r1 _ (by rw [hr1]; exact snd_mem S P _)
  have r1D : r1 ∈ (own' S P e3).1 := by
    rw [← oq0]; exact S.real_mem r1 _ (by rw [hr1, tA]; exact snd_mem S P _)
  have r2D : r2 ∈ (own' S P e3).1 := by
    rw [← oy2]; exact S.real_mem r2 _ (by rw [hr2]; exact snd_mem S P _)
  have r2B : r2 ∈ (own' S P e1).1 := by
    rw [← oq2]; exact S.real_mem r2 _ (by rw [hr2, tC]; exact snd_mem S P _)
  have hr12 : r1 ≠ r2 := by
    intro h
    subst h
    have hm1 : S.ι r1 ∈ (P.dartEdge (nx S P (nx S P (nx S P e.symm)))).1 := by
      rw [hr1]; exact snd_mem S P _
    have hm2 : S.ι r1 ∈ (P.dartEdge (nx S P e2)).1 := by rw [hr2, tC]; exact snd_mem S P _
    have := S.real_inj r1 _ _ hm1 hm2 (by
      change own' S P _ = own' S P _; rw [oy0, oq2])
    have hed := congrArg Subtype.val this
    rw [P.dartEdge_eq, P.dartEdge_eq] at hed
    have hs : (nx S P (nx S P (nx S P e.symm))).toProd.2 = (nx S P e2).toProd.2 := by
      rw [← tC, ← hr2, ← hr1]
    have hfst : (nx S P (nx S P (nx S P e.symm))).toProd.1 = (nx S P e2).toProd.1 := by
      have h' : s((nx S P (nx S P (nx S P e.symm))).toProd.1,
          (nx S P (nx S P (nx S P e.symm))).toProd.2) =
          s((nx S P e2).toProd.1, (nx S P (nx S P (nx S P e.symm))).toProd.2) := by
        conv_rhs => rw [hs]
        exact hed
      exact Sym2.congr_left.mp h'
    rw [nx_fst, nx_fst, nx_fst, nx_fst, he2, sc_fst] at hfst
    have : e1.toProd.1 = e1.toProd.2 := by rw [he1, sc_fst]; exact hfst
    exact e1.fst_ne_snd this
  have hBD : own' S P e3 = own' S P e1 := by
    apply Subtype.ext
    rw [(Sym2.mem_and_mem_iff hr12).mp ⟨r1D, r2D⟩, (Sym2.mem_and_mem_iff hr12).mp ⟨r1B, r2B⟩]
  have e3s : e3.toProd.2 = e.toProd.1 := by rw [← sc_fst S P e3, hcyc]
  refine three_dummies S hk (own' S P e1) e.toProd.1 e1.toProd.1 e1.toProd.2 z0
    (by rw [he1, sc_fst]; exact z1) z2 (P.dartEdge e3) (P.dartEdge e1) (P.dartEdge e1)
    (by rw [← e3s]; exact snd_mem S P e3) (fst_mem S P e1) (snd_mem S P e1) hBD rfl rfl
    (by rw [he1, sc_fst]; exact e.fst_ne_snd) ?_ e1.fst_ne_snd
  intro h
  apply (rot_facts S P e.symm z1).1
  rw [← sc_eq]
  apply SimpleGraph.Dart.ext
  exact Prod.ext (sc_fst S P e) h.symm

/-- No face has fewer than three sides. -/
lemma orbit_ge3 (hconn : S.H.Connected) (hW : 3 ≤ Fintype.card S.W) (e : S.H.Dart) :
    3 ≤ (orbitF P.successor e).card := by
  by_contra hlt
  push_neg at hlt
  have hp := pow_card_orbitF P.successor e
  have hpos := card_orbitF_pos P.successor e
  interval_cases hc : (orbitF P.successor e).card
  · simp only [pow_one] at hp
    have := sc_fst S P e; rw [hp] at this; exact e.fst_ne_snd this
  · simp only [pow_succ, pow_zero, one_mul, Perm.mul_apply] at hp
    have hse : P.successor e = e.symm := by
      apply SimpleGraph.Dart.ext
      refine Prod.ext (sc_fst S P e) ?_
      have := sc_fst S P (P.successor e); rw [hp] at this; exact this.symm
    have iso1 : nx S P e.symm = e.symm := by rw [← sc_eq]; exact hse
    have iso2 : nx S P e = e := by rw [← sc_symm, ← hse, hp]
    have all : ∀ (d : S.H.Dart), nx S P d = d → ∀ d' : S.H.Dart, d'.toProd.1 = d.toProd.1 →
        d' = d := by
      intro d hd d' hd'
      have := (P.clockwiseNext_eq_self_iff_isolated d.toProd.1 ⟨d, rfl⟩).mp
        (Subtype.ext hd) ⟨d', hd'⟩
      exact congrArg Subtype.val this
    let T : Set S.W := {e.toProd.1, e.toProd.2}
    have closed : ∀ a b, S.H.Adj a b → a ∈ T → b ∈ T := by
      intro a b hab ha
      rcases ha with rfl | rfl
      · have := all e iso2 ⟨(e.toProd.1, b), hab⟩ rfl
        right; exact (congrArg (fun d : S.H.Dart => d.toProd.2) this : _)
      · have := all e.symm iso1 ⟨(e.toProd.2, b), hab⟩ rfl
        left; exact (congrArg (fun d : S.H.Dart => d.toProd.2) this : _)
    have hwalk : ∀ (a b : S.W) (p : S.H.Walk a b), a ∈ T → b ∈ T := by
      intro a b p
      induction p with
      | nil => exact id
      | cons h p ih => exact fun ha => ih (closed _ _ h ha)
    obtain ⟨w, hw⟩ : ∃ w, w ∉ T := by
      by_contra hall; push_neg at hall
      have : (univ : Finset S.W) ⊆ {e.toProd.1, e.toProd.2} := fun w _ => by
        have := hall w; simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at this
        simp [this]
      have := (card_le_card this).trans (card_le_two)
      rw [card_univ] at this; omega
    obtain ⟨p⟩ := hconn.preconnected e.toProd.1 w
    exact hw (hwalk _ _ p (Or.inl rfl))


/-! ### The discharging sum (all quantities scaled by 15) -/

/-- R1/R2: what the face of `e` receives through side `e`. -/
noncomputable def sig (e : S.H.Dart) : ℤ :=
  if T0 S P e then 5 else if T1 S P e ∧ IsD S e.toProd.1 ∧ IsD S e.toProd.2 then 6 else 0

/-- R3: what the face of `e` receives at the corner after `e` (a DDD corner). -/
noncomputable def kap (e : S.H.Dart) : ℤ :=
  if IsD S e.toProd.1 ∧ IsD S e.toProd.2 ∧ IsD S (P.successor e).toProd.2 then 3 else 0

/-- The dart entering the opposite corner. -/
noncomputable def phi (e : S.H.Dart) : S.H.Dart := (nx S P (nx S P e.symm)).symm

noncomputable def rr (e : S.H.Dart) : ℤ := if ¬ IsD S e.toProd.1 then 1 else 0
noncomputable def DDi (e : S.H.Dart) : ℤ := if IsD S e.toProd.1 ∧ IsD S e.toProd.2 then 1 else 0
noncomputable def Dfst (e : S.H.Dart) : ℤ := if IsD S e.toProd.1 then 1 else 0
noncomputable def RDRi (e : S.H.Dart) : ℤ :=
  if ¬ IsD S e.toProd.1 ∧ IsD S e.toProd.2 ∧ ¬ IsD S (P.successor e).toProd.2 then 1 else 0

/-- The final charge of a dart. -/
noncomputable def val (e : S.H.Dart) : ℤ :=
  15 + 9 * rr S e + sig S P e - sig S P e.symm + kap S P e - kap S P (phi S P e)

lemma sig_nonneg (e : S.H.Dart) : 0 ≤ sig S P e := by unfold sig; split_ifs <;> norm_num
lemma kap_nonneg (e : S.H.Dart) : 0 ≤ kap S P e := by unfold kap; split_ifs <;> norm_num

lemma sig_symm_le (e : S.H.Dart) : sig S P e.symm ≤ 6 * DDi S e := by
  unfold sig DDi
  by_cases h0 : T0 S P e.symm
  · have hall := tails_dummy S h0.2
    have a := hall _ (self_mem_orbitF _ _)
    have b := hall _ (apply_mem_orbitF _ (self_mem_orbitF P.successor e.symm))
    rw [sc_fst] at b
    rw [if_pos h0, if_pos ⟨b, a⟩]; norm_num
  · rw [if_neg h0]
    split_ifs with h1 h2 <;> try norm_num
    exact h2 ⟨h1.2.2, h1.2.1⟩

include hcl hk in
lemma kap_phi_le (e : S.H.Dart) : kap S P (phi S P e) ≤ 3 * RDRi S P e := by
  unfold kap RDRi
  split_ifs with h1 h2
  · norm_num
  · exfalso
    obtain ⟨a, b, c⟩ := h1
    have hz : IsD S e.toProd.2 := by
      have : (phi S P e).toProd.2 = e.toProd.2 := by
        unfold phi; show (nx S P (nx S P e.symm)).toProd.1 = _; rw [nx_fst, nx_fst]; rfl
      rw [← this]; exact b
    have hc : IsD S (nx S P (nx S P (nx S P e.symm))).toProd.2 := by
      unfold phi at c; rw [sc_eq, SimpleGraph.Dart.symm_symm] at c; exact c
    obtain ⟨o1, o2⟩ := opp_corner S P hcl hk e hz a hc
    exact h2 ⟨o1, hz, o2⟩
  · norm_num
  · norm_num

include hcl hk in
lemma val_ge (e : S.H.Dart) :
    15 + 9 * rr S e + sig S P e - 6 * DDi S e + kap S P e - 3 * RDRi S P e ≤ val S P e := by
  unfold val
  have := sig_symm_le S P e
  have := kap_phi_le S P hcl hk e
  linarith

lemma pointwise (e : S.H.Dart) :
    (15 + 9 * rr S e - 6 * DDi S e + kap S P e - 3 * RDRi S P e) - (12 + 12 * rr S e) =
      3 * (DDi S (P.successor e) - DDi S e) + 3 * (Dfst S e - Dfst S (P.successor e)) := by
  unfold rr DDi kap RDRi Dfst
  rw [sc_fst]
  by_cases a : IsD S e.toProd.1 <;> by_cases b : IsD S e.toProd.2 <;>
    by_cases c : IsD S (P.successor e).toProd.2 <;> simp [a, b, c] <;> norm_num

lemma orbit_identity (x : S.H.Dart) :
    ∑ e ∈ orbitF P.successor x,
        (15 + 9 * rr S e - 6 * DDi S e + kap S P e - 3 * RDRi S P e) =
      ∑ e ∈ orbitF P.successor x, (12 + 12 * rr S e) := by
  have h1 := sum_orbitF_shift P.successor x (DDi S)
  have h2 := sum_orbitF_shift P.successor x (Dfst S)
  rw [← sub_eq_zero, ← sum_sub_distrib]
  simp_rw [pointwise S P]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_sub_distrib, h1, h2]
  ring

lemma sum_rr (O : Finset S.H.Dart) : ∑ e ∈ O, rr S e = rc S O := by
  unfold rr rc; rw [sum_boole]

lemma two_le_rc {O : Finset S.H.Dart} {a b : S.H.Dart} (ha : a ∈ O) (hb : b ∈ O) (hab : a ≠ b)
    (ra : ¬ IsD S a.toProd.1) (rb : ¬ IsD S b.toProd.1) : 2 ≤ rc S O :=
  Finset.one_lt_card.mpr ⟨a, mem_filter.mpr ⟨ha, ra⟩, b, mem_filter.mpr ⟨hb, rb⟩, hab⟩

include hcl hk hg in
/-- **Every face ends with charge ≥ 60** (i.e. `≥ 4` before scaling). -/
lemma orbit_main (hconn : S.H.Connected) (hW : 3 ≤ Fintype.card S.W) (x : S.H.Dart) :
    60 ≤ ∑ e ∈ orbitF P.successor x, val S P e := by
  set O := orbitF P.successor x with hOdef
  have hlow : ∑ e ∈ O, (15 + 9 * rr S e + sig S P e - 6 * DDi S e + kap S P e - 3 * RDRi S P e)
      ≤ ∑ e ∈ O, val S P e := sum_le_sum fun e _ => val_ge S P hcl hk e
  have hid := orbit_identity S P x
  have hsig : 0 ≤ ∑ e ∈ O, sig S P e := sum_nonneg fun e _ => sig_nonneg S P e
  have hsplit : ∑ e ∈ O, (15 + 9 * rr S e + sig S P e - 6 * DDi S e + kap S P e - 3 * RDRi S P e)
      = ∑ e ∈ O, (15 + 9 * rr S e - 6 * DDi S e + kap S P e - 3 * RDRi S P e) +
        ∑ e ∈ O, sig S P e := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun e _ => by ring
  have hval : ∑ e ∈ O, (12 + 12 * rr S e) = 12 * O.card + 12 * rc S O := by
    rw [sum_add_distrib, ← mul_sum, sum_rr]; simp; ring
  have h3 : 3 ≤ O.card := orbit_ge3 S P hconn hW x
  have memO : ∀ e ∈ O, orbitF P.successor e = O := fun e he => orbitF_eq _ he
  by_cases hbig : 5 ≤ O.card + rc S O
  · have : (60 : ℤ) ≤ 12 * O.card + 12 * rc S O := by
      have : ((5 : ℕ) : ℤ) ≤ ((O.card + rc S O : ℕ) : ℤ) := by exact_mod_cast hbig
      push_cast at this; linarith
    linarith
  push_neg at hbig
  have hcases : (O.card = 3 ∧ rc S O = 0) ∨ (O.card = 3 ∧ rc S O = 1) ∨
      (O.card = 4 ∧ rc S O = 0) := by omega
  rcases hcases with ⟨hc, hr⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩
  · -- 0-real triangle: every dart ends with ≥ 20
    have hall := tails_dummy S hr
    have hT0 : ∀ e ∈ O, T0 S P e := fun e he => by
      unfold T0; rw [memO e he]; exact ⟨hc, hr⟩
    have each : ∀ e ∈ O, 20 ≤ val S P e := by
      intro e he
      have hs : sig S P e = 5 := by unfold sig; rw [if_pos (hT0 e he)]
      have hs' : sig S P e.symm = 0 := by
        have h2 := p2 S P hcl hk e (hT0 e he)
        unfold sig
        rw [if_neg (fun h => by rw [h.2] at h2; omega), if_neg (fun h => by rw [h.1.2] at h2; omega)]
      have hk' : kap S P (phi S P e) = 0 := by
        have := kap_phi_le S P hcl hk e
        have hR : RDRi S P e = 0 := by unfold RDRi; rw [if_neg (fun h => h.1 (hall e he))]
        have := kap_nonneg S P (phi S P e)
        linarith
      have hrr : rr S e = 0 := by unfold rr; rw [if_neg (not_not.mpr (hall e he))]
      unfold val; rw [hs, hs', hk', hrr]; have := kap_nonneg S P e; linarith
    calc (60 : ℤ) = ∑ e ∈ O, 20 := by rw [sum_const, hc]; norm_num
      _ ≤ _ := sum_le_sum each
  · -- 1-real triangle
    obtain ⟨r0, hr0⟩ := card_eq_one.mp hr
    have hr0m : r0 ∈ O.filter fun x => ¬ IsD S x.toProd.1 := by rw [hr0]; exact mem_singleton_self _
    rw [mem_filter] at hr0m
    have only : ∀ e ∈ O, ¬ IsD S e.toProd.1 → e = r0 := by
      intro e he hre
      have : e ∈ O.filter fun x => ¬ IsD S x.toProd.1 := mem_filter.mpr ⟨he, hre⟩
      rw [hr0] at this; exact mem_singleton.mp this
    have hcr0 : (orbitF P.successor r0).card = 3 := by rw [memO r0 hr0m.1]; exact hc
    obtain ⟨-, n1, n2, -⟩ := orbit3 _ r0 hcr0
    set es := P.successor r0
    have mes : es ∈ O := apply_mem_orbitF _ hr0m.1
    have mes2 : P.successor es ∈ O := apply_mem_orbitF _ mes
    have d1 : IsD S es.toProd.1 := by
      by_contra h; exact n1 (only es mes h)
    have d2 : IsD S es.toProd.2 := by
      rw [← sc_fst]; by_contra h; exact n2 (only _ mes2 h)
    have hT1 : ∀ e ∈ O, T1 S P e := fun e he => by
      unfold T1; rw [memO e he]; exact ⟨hc, hr⟩
    have hses : sig S P es = 6 := by
      unfold sig
      rw [if_neg (fun h => by have := (hT1 es mes).2; rw [h.2] at this; omega),
        if_pos ⟨hT1 es mes, d1, d2⟩]
    have hs' : ∀ e ∈ O, sig S P e.symm = 0 := by
      intro e he
      by_cases hdd : IsD S e.toProd.1 ∧ IsD S e.toProd.2
      · obtain ⟨n0, n1'⟩ := p3 S P hcl hk hg e (hT1 e he) hdd.1 hdd.2
        unfold sig; rw [if_neg n0, if_neg (fun h => n1' h.1)]
      · have := sig_symm_le S P e
        have h0 : DDi S e = 0 := by unfold DDi; rw [if_neg hdd]
        have := sig_nonneg S P e.symm
        linarith
    have hk' : ∀ e ∈ O, kap S P (phi S P e) = 0 := by
      intro e he
      have hR : RDRi S P e = 0 := by
        unfold RDRi
        rw [if_neg]
        rintro ⟨a, -, c⟩
        have hce : (orbitF P.successor e).card = 3 := by rw [memO e he]; exact hc
        obtain ⟨-, -, m2, -⟩ := orbit3 _ e hce
        have := two_le_rc S he (apply_mem_orbitF _ (apply_mem_orbitF _ he)) (Ne.symm m2) a
          (by rw [sc_fst]; exact c)
        omega
      have := kap_phi_le S P hcl hk e
      have := kap_nonneg S P (phi S P e)
      linarith
    have each : ∀ e ∈ O, 15 + 9 * rr S e + sig S P e ≤ val S P e := by
      intro e he
      unfold val; rw [hs' e he, hk' e he]; have := kap_nonneg S P e; linarith
    have hsum := sum_le_sum each
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_rr, hr, sum_const, hc] at hsum
    have hge : 6 ≤ ∑ e ∈ O, sig S P e := by
      rw [← hses]; exact single_le_sum (fun e _ => sig_nonneg S P e) mes
    simp at hsum
    linarith
  · -- 0-real quadrilateral
    have hall := tails_dummy S hr
    obtain ⟨hcyc, hO4, n1, n2, n3, n21, n31, n32⟩ := orbit4 _ x (by rw [← hOdef]; exact hc)
    have hk' : ∀ e ∈ O, kap S P (phi S P e) = 0 := by
      intro e he
      have hR : RDRi S P e = 0 := by unfold RDRi; rw [if_neg (fun h => h.1 (hall e he))]
      have := kap_phi_le S P hcl hk e
      have := kap_nonneg S P (phi S P e)
      linarith
    have hkap : ∀ e ∈ O, kap S P e = 3 := by
      intro e he
      unfold kap
      rw [if_pos ⟨hall e he, by rw [← sc_fst]; exact hall _ (apply_mem_orbitF _ he),
        by rw [← sc_fst]; exact hall _ (apply_mem_orbitF _ (apply_mem_orbitF _ he))⟩]
    have hrr : ∀ e ∈ O, rr S e = 0 := fun e he => by
      unfold rr; rw [if_neg (not_not.mpr (hall e he))]
    have each : ∀ e ∈ O, 18 - sig S P e.symm ≤ val S P e := by
      intro e he
      unfold val; rw [hk' e he, hkap e he, hrr e he]; have := sig_nonneg S P e; linarith
    have hsum := sum_le_sum each
    rw [sum_sub_distrib, sum_const, hc] at hsum
    -- opposite sides are not both demanded
    have dem : ∀ e : S.H.Dart, sig S P e.symm ≠ 0 → T0 S P e.symm ∨ T1 S P e.symm := by
      intro e h
      unfold sig at h
      split_ifs at h with h0 h1
      · exact Or.inl h0
      · exact Or.inr h1.1
      · exact absurd rfl h
    have hx4 : (orbitF P.successor (P.successor x)).card = 4 := by
      rw [memO _ (apply_mem_orbitF _ (self_mem_orbitF _ _))]; exact hc
    have hx0 : rc S (orbitF P.successor (P.successor x)) = 0 := by
      rw [memO _ (apply_mem_orbitF _ (self_mem_orbitF _ _))]; exact hr
    have pA := p4 S P hcl hk x (by rw [← hOdef]; exact hc) (by rw [← hOdef]; exact hr)
    have pB := p4 S P hcl hk (P.successor x) hx4 hx0
    have b6 : ∀ e : S.H.Dart, sig S P e.symm ≤ 6 := fun e => by
      have := sig_symm_le S P e; unfold DDi at this; split_ifs at this <;> linarith
    have pair : ∀ a b : S.H.Dart, ¬ ((T0 S P a.symm ∨ T1 S P a.symm) ∧
        (T0 S P b.symm ∨ T1 S P b.symm)) → sig S P a.symm + sig S P b.symm ≤ 6 := by
      intro a b hab
      by_cases ha : sig S P a.symm = 0
      · rw [ha]; linarith [b6 b]
      · by_cases hb : sig S P b.symm = 0
        · rw [hb]; linarith [b6 a]
        · exact absurd ⟨dem a ha, dem b hb⟩ hab
    have hsO : ∑ e ∈ O, sig S P e.symm ≤ 12 := by
      rw [sum_orbit4 P.successor x (by rw [← hOdef]; exact hc) (fun e => sig S P e.symm)]
      have := pair x (P.successor (P.successor x)) pA
      have := pair (P.successor x) (P.successor (P.successor (P.successor x))) pB
      linarith
    simp only [nsmul_eq_mul] at hsum
    norm_num at hsum
    linarith

/-! ### Global sums -/

lemma sum_sig_symm : ∑ e : S.H.Dart, sig S P e.symm = ∑ e, sig S P e :=
  Fintype.sum_bijective _ SimpleGraph.Dart.symm_involutive.bijective _ _ (fun _ => rfl)

lemma phi_inj : Function.Injective (phi S P) := by
  intro a b h
  unfold phi at h
  have h1 := SimpleGraph.Dart.symm_involutive.injective h
  have := nx_inj S P (nx_inj S P h1)
  exact SimpleGraph.Dart.symm_involutive.injective this

lemma sum_kap_phi : ∑ e : S.H.Dart, kap S P (phi S P e) = ∑ e, kap S P e :=
  Fintype.sum_bijective _ (Finite.injective_iff_bijective.mp (phi_inj S P)) _ _ (fun _ => rfl)

lemma sum_val : ∑ e : S.H.Dart, val S P e = 15 * Fintype.card S.H.Dart +
    9 * (univ.filter fun d : S.H.Dart => d.toProd.1 ∈ Set.range S.ι).card := by
  unfold val
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, ← mul_sum]
  rw [sum_sig_symm, sum_kap_phi]
  have : ∑ e : S.H.Dart, rr S e =
      ((univ.filter fun d : S.H.Dart => d.toProd.1 ∈ Set.range S.ι).card : ℤ) := by
    simp only [rr, IsD, not_not]; rw [sum_boole]
  rw [this]; simp; ring

lemma sum_orbits (F : S.H.Dart → ℤ) (h : ∀ x, 60 ≤ ∑ e ∈ orbitF P.successor x, F e) :
    60 * (Fintype.card (OrbitCharge.Orbit S.H S.DH P) : ℤ) ≤ ∑ e, F e := by
  rw [← Finset.sum_fiberwise (s := univ)
    (g := fun e => (Quotient.mk _ e : OrbitCharge.Orbit S.H S.DH P)) F]
  rw [Fintype.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  induction q using Quotient.inductionOn with
  | h x =>
    have hq : (univ.filter fun e => (Quotient.mk _ e : OrbitCharge.Orbit S.H S.DH P) =
        Quotient.mk _ x) = orbitF P.successor x := by
      ext e; simp only [mem_filter, mem_univ, true_and, mem_orbitF]
      rw [Quotient.eq]
      exact ⟨fun h => Perm.SameCycle.symm h, fun h => Perm.SameCycle.symm h⟩
    rw [hq]; simpa using h x

end OMA.AlbertsonFoundations.Discharge2
