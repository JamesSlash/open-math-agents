import Albertson.Trails

/-!
# The configuration inequality `ConfigC` (Goetze–Hoffmann–Rutter–Ueckerdt, arXiv 2503.08365, 9.C)

Claims of `T2` outer darts: a `T2` dart `z` is *claimed by* the face of `rev z`. We count
`T2` darts whose reverse lies in a `T1` (configurations KD), a `Q1` (KC) or a `Q2` (KA) face.
Workhorse: a dart `p` from a real vertex through one crossing to a real vertex spans a `T2`.
-/

set_option linter.unusedSectionVars false

open Finset Classical Equiv
noncomputable section

universe u

namespace OMA.AlbertsonFoundations.Maps.PMap

open Discharge2

variable (M : PMap.{u})

/-- Real → crossing → real along a face is a `T2` triangle (strong filling + adjacency). -/
lemma t2_of {k : ℕ} (hl : M.Local k) (hf : M.Filled) (h3 : M.Faces3) {p : M.D}
    (hR : M.real (M.tail p)) (hz : ¬ M.real (M.head p)) (hv : M.real (M.head (M.succ p))) :
    M.Ty 3 2 p := by
  have hne : M.own (M.succ p) ≠ M.own p := by
    have := hl.alt (M.rev p) hz
    rwa [M.own_rev] at this
  have hRv : M.tail p ≠ M.head (M.succ p) := by
    intro heq
    have hd := hl.adj (M.own p) (M.own (M.succ p)) hne.symm
      ⟨p, M.rev (M.succ p), hR, heq, rfl, M.own_rev _⟩
    have m1 : M.head p ∈ M.dumOf (M.own p) := by
      have := mem_dumOf M (e := M.own p) (x := M.rev p) hz (M.own_rev p); exact this
    have m2 : M.head p ∈ M.dumOf (M.own (M.succ p)) := by
      have := mem_dumOf M (e := M.own (M.succ p)) (x := M.succ p)
        (by rw [tail_succ]; exact hz) rfl
      rwa [tail_succ] at this
    exact Finset.disjoint_left.mp hd m1 m2
  have hsc : M.succ.SameCycle p (M.succ (M.succ p)) := ⟨2, by simp [pow_succ]⟩
  have hb : M.real (M.tail (M.succ (M.succ p))) := by rw [tail_succ]; exact hv
  rcases hf p _ hsc hR hb (by rw [tail_succ]; exact hRv) with h | h
  · exfalso
    have := M.succ.injective h
    have h2 : M.tail (M.succ p) = M.tail p := by rw [← this]
    rw [tail_succ] at h2; exact hz (h2 ▸ hR)
  · have hfs : M.fs p = 3 := by
      apply le_antisymm
      · exact card_orbitF_le M.succ p (by norm_num) (by simpa [pow_succ] using h)
      · exact h3 p
    refine ⟨hfs, ?_⟩
    unfold fr
    rw [orbit3_eq M.succ p hfs]
    obtain ⟨-, h1, h2, h21⟩ := orbit3 M.succ p hfs
    rw [filter_insert, filter_insert, filter_singleton]
    simp only [tail_succ, if_pos hR, if_neg hz, if_pos hv]
    rw [card_insert_of_notMem (by simp [Ne.symm h2]), card_singleton]

lemma succ_rev_succ (d : M.D) : M.succ (M.rev (M.succ d)) = M.strt d := by
  rw [succ_apply, M.rev_rev, succ_apply]; rfl

/-- KD: a `T1` triangle has a `T2` neighbour across one of its two outer sides. -/
lemma t1_side (hl : M.Local 3) (hf : M.Filled) (h3 : M.Faces3) {d : M.D} (h : M.Ty 3 1 d)
    (hd : M.Inner d) :
    M.Ty 3 2 (M.rev (M.succ d)) ∨ M.Ty 3 2 (M.rev (M.succ.symm d)) := by
  have hv := tri_corner_real M h hd
  by_cases hA : M.real (M.head (M.strt d))
  · left
    apply t2_of M hl hf h3
    · show M.real (M.head (M.succ d)); rw [head_succ_fs3 M h.1]; exact hv
    · show ¬ M.real (M.tail (M.rev (M.rev (M.succ d))))
      rw [M.rev_rev, tail_succ]; exact hd.2
    · rw [succ_rev_succ]; exact hA
  · right
    set p := M.rev (M.rot.symm (M.rot.symm d)) with hp
    have hsp : M.succ p = M.rev (M.succ.symm d) := by
      rw [hp, succ_apply, M.rev_rev, Equiv.apply_symm_apply, pred_eq, M.rev_rev]
    have htp : M.head p = M.tail d := by
      show M.tail (M.rev (M.rev _)) = _
      rw [M.rev_rev]
      have e1 := M.tail_rot (M.rot.symm (M.rot.symm d))
      have e2 := M.tail_rot (M.rot.symm d)
      rw [Equiv.apply_symm_apply] at e1 e2
      rw [← e1, e2]
    by_cases hB : M.real (M.tail p)
    · have hT := t2_of M hl hf h3 hB (by rw [htp]; exact hd.1)
        (by rw [hsp, head_rev]; exact hv)
      rw [← hsp]; exact (ty_of_mem M (apply_mem_orbitF M.succ (self_mem_orbitF M.succ p))).mpr hT
    · exfalso
      have hs : M.strt p = d := by
        rw [hp]; unfold strt; rw [M.rev_rev, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      refine no_straight4 M hl p hB (by rw [htp]; exact hd.1) (by rw [hs]; exact hd.2) ?_
      rw [hs]; exact hA

lemma fr_two {d y1 y2 : M.D} (h1 : y1 ∈ orbitF M.succ d) (h2 : y2 ∈ orbitF M.succ d) (hne : y1 ≠ y2)
    (r1 : M.real (M.tail y1)) (r2 : M.real (M.tail y2)) : 2 ≤ M.fr d := by
  unfold fr
  rw [← card_pair hne]
  apply card_le_card
  intro x hx; simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact mem_filter.mpr ⟨h1, r1⟩
  · exact mem_filter.mpr ⟨h2, r2⟩

lemma t0_tail {d y : M.D} (h : M.Ty 3 0 d) (hy : y ∈ orbitF M.succ d) : ¬ M.real (M.tail y) :=
  (M.fr_eq_zero.mp h.2) y hy

lemma mem_s (d : M.D) : M.succ d ∈ orbitF M.succ d := apply_mem_orbitF _ (self_mem_orbitF _ d)
lemma mem_s2 (d : M.D) : M.succ (M.succ d) ∈ orbitF M.succ d := apply_mem_orbitF _ (mem_s M d)
lemma mem_s3 (d : M.D) : M.succ (M.succ (M.succ d)) ∈ orbitF M.succ d :=
  apply_mem_orbitF _ (mem_s2 M d)
lemma mem_pred (d : M.D) : M.succ.symm d ∈ orbitF M.succ d := by
  rw [mem_orbitF]; exact ⟨-1, by simp [zpow_neg]⟩

/-- KC: the far end of a `T0` trail in a `Q1` cell `d` is next to a `T2` across `rev (s² d)`. -/
lemma kc (hl : M.Local 3) (hf : M.Filled) (h3 : M.Faces3) {d : M.D} (hd : M.Inner d)
    (h : M.Ty 4 1 d) (h' : M.Ty 3 0 (M.tau d)) : M.Ty 3 2 (M.rev (M.succ (M.succ d))) := by
  obtain ⟨o4, -, n1, n2, n3, n21, n31, n32⟩ := orbit4 M.succ d h.1
  have hpred : M.succ.symm d = M.succ (M.succ (M.succ d)) := by
    apply M.succ.injective; rw [succ_pred]; exact o4.symm
  have hq : ¬ M.Q0 d := fun h0 => by rw [Q0, h.2] at h0; exact absurd h0.2 (by norm_num)
  have hfr : M.fr d = 1 := h.2
  obtain ⟨hτi, -⟩ := tau_spec M hl hd
  have hτt : ∀ y ∈ orbitF M.succ (M.tau d), ¬ M.real (M.tail y) := fun y hy => t0_tail M h' hy
  by_cases hc : M.real (M.head (M.succ d))
  · -- case 2: corners y z R x with d = y→z
    have hx : ¬ M.real (M.tail (M.succ.symm d)) := by
      intro hr
      have := fr_two M (mem_s2 M d) (mem_pred M d) (by rw [hpred]; exact n32.symm)
        (by rw [tail_succ]; exact hc) hr
      omega
    obtain ⟨m, hm0, hm, hw⟩ := walk_tau M hl hd
    have hsτ : ¬ M.real (M.head (M.succ (M.tau d))) := by
      rw [← tail_succ]; exact hτt _ (mem_s2 M _)
    have hm1 : m = 1 := by
      by_contra hm1
      refine no_straight4 M hl (M.succ.symm d) hx (hm 0 hm0) (hm 1 (by omega)) ?_
      rcases Nat.lt_or_ge 2 m with h2 | h2
      · exact hm 2 h2
      · have : m = 2 := by omega
        subst this
        rw [show M.strt (M.strt (M.succ.symm d)) = M.walk (M.succ.symm d) 2 from rfl, hw]
        exact hsτ
    subst hm1
    have hw1 : M.strt (M.succ.symm d) = M.succ (M.tau d) := hw
    set q := M.rev (M.rot.symm (M.rev (M.succ (M.succ d)))) with hqdef
    have hsq : M.succ q = M.rev (M.succ (M.succ d)) := by
      rw [hqdef, succ_apply, M.rev_rev, Equiv.apply_symm_apply]
    have hsq' : M.strt q = M.succ.symm d := by
      rw [hpred, hqdef]; unfold strt; rw [M.rev_rev, Equiv.apply_symm_apply]; rfl
    have hhq : M.head q = M.tail (M.succ.symm d) := by
      rw [← tail_succ, hsq, hpred, tail_succ]; rfl
    have hR : M.real (M.tail q) := by
      by_contra hr
      refine no_straight4 M hl q hr (by rw [hhq]; exact hx) ?_ ?_
      · rw [hsq', head_pred]; exact hd.1
      · rw [hsq', hw1]; exact hsτ
    have hT := t2_of M hl hf h3 hR (by rw [hhq]; exact hx)
      (by rw [hsq, head_rev, tail_succ]; exact hc)
    rw [← hsq]; exact (ty_of_mem M (mem_s M q)).mpr hT
  · -- case 1: corners x y z R with d = x→y
    have hR : M.real (M.tail (M.succ (M.succ (M.succ d)))) := by
      by_contra hr
      have : M.fr d = 0 := by
        rw [fr_eq_zero, (orbit4 M.succ d h.1).2.1]
        intro y hy; simp only [mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact hd.1
        · rw [tail_succ]; exact hd.2
        · rw [tail_succ]; exact hc
        · exact hr
      omega
    have hi : M.Inner (M.tau d) := hτi
    obtain ⟨m, hm0, hm, hw⟩ := walk_tau M hl hi
    rw [tau_tau M hq] at hw
    have hz0 : ¬ M.real (M.tail (M.succ.symm (M.tau d))) := hτt _ (mem_pred M _)
    have hm1 : m = 1 := by
      by_contra hm1
      refine no_straight4 M hl _ hz0 (hm 0 hm0) (hm 1 (by omega)) ?_
      rcases Nat.lt_or_ge 2 m with h2 | h2
      · exact hm 2 h2
      · have : m = 2 := by omega
        subst this
        rw [show M.strt (M.strt (M.succ.symm (M.tau d))) = M.walk (M.succ.symm (M.tau d)) 2
          from rfl, hw]
        exact hc
    subst hm1
    have hw1 : M.strt (M.succ.symm (M.tau d)) = M.succ d := hw
    have hv : M.real (M.head (M.strt (M.succ d))) := by
      by_contra hv
      refine no_straight4 M hl _ hz0 (hm 0 hm0) ?_ ?_
      · rw [hw1]; exact hc
      · rw [hw1]; exact hv
    apply t2_of M hl hf h3
    · show M.real (M.head (M.succ (M.succ d))); rw [← tail_succ]; exact hR
    · rw [head_rev, tail_succ]; exact hc
    · rw [succ_rev_succ]; exact hv

lemma tail_rot_pow (d : M.D) (n : ℕ) : M.tail ((M.rot ^ n) d) = M.tail d := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Perm.mul_apply, M.tail_rot, ih]

/-- At a crossing the rotation has order four. -/
lemma rot4 {k : ℕ} (hl : M.Local k) {d : M.D} (hd : ¬ M.real (M.tail d)) :
    M.rot (M.rot (M.rot (M.rot d))) = d := by
  have ho : orbitF M.rot d = univ.filter fun y => M.tail y = M.tail d := by
    ext y; simp only [mem_orbitF, mem_filter, mem_univ, true_and]
    constructor
    · intro h; obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq; exact tail_rot_pow M d n
    · intro h; exact hl.rot_cyc d y h.symm
  have hc : (orbitF M.rot d).card = 4 := by rw [ho]; exact hl.deg4 d hd
  have := pow_card_orbitF M.rot d
  rw [hc] at this; simpa [pow_succ] using this

lemma rot_symm_eq {k : ℕ} (hl : M.Local k) {d : M.D} (hd : ¬ M.real (M.tail d)) :
    M.rot.symm d = M.rot (M.rot (M.rot d)) := by
  apply M.rot.injective; rw [Equiv.apply_symm_apply, rot4 M hl hd]

/-- A bounding edge entering a trail at `d` through two crossings ends right after. -/
lemma far_real (hl : M.Local 3) {d : M.D} (hd : M.Inner d) (hq : ¬ M.Q0 d)
    (h0 : ¬ M.real (M.tail (M.succ.symm (M.tau d)))) (h1 : ¬ M.real (M.head (M.succ d))) :
    M.real (M.head (M.strt (M.succ d))) := by
  obtain ⟨hτi, -⟩ := tau_spec M hl hd
  obtain ⟨m, hm0, hm, hw⟩ := walk_tau M hl hτi
  rw [tau_tau M hq] at hw
  have hm1 : m = 1 := by
    by_contra hm1
    refine no_straight4 M hl _ h0 (hm 0 hm0) (hm 1 (by omega)) ?_
    rcases Nat.lt_or_ge 2 m with h2 | h2
    · exact hm 2 h2
    · have : m = 2 := by omega
      subst this
      rw [show M.strt (M.strt (M.succ.symm (M.tau d))) = M.walk (M.succ.symm (M.tau d)) 2
        from rfl, hw]
      exact h1
  subst hm1
  have hw1 : M.strt (M.succ.symm (M.tau d)) = M.succ d := hw
  by_contra hv
  refine no_straight4 M hl _ h0 (hm 0 hm0) ?_ ?_
  · rw [hw1]; exact h1
  · rw [hw1]; exact hv

lemma fr_rev_zero (hl : M.Local 3) {d : M.D} (hd : M.Inner d) (h' : M.Ty 5 0 (M.tau d)) :
    M.fr (M.rev d) = 0 := by
  by_cases hq : M.Q0 (M.rev d)
  · exact hq.2
  · have : M.tau d = M.rev d := by unfold tau; rw [if_pos hq]
    rw [← this]; exact h'.2

/-- KA claim of a `T0`–`P0` trail end `d`. -/
def claimA (d : M.D) : M.D :=
  if M.real (M.head (M.strt d)) then M.rot.symm (M.rot.symm (M.succ.symm d))
  else M.rev (M.strt (M.succ d))

lemma tail_rot_symm (x : M.D) : M.tail (M.rot.symm x) = M.tail x := by
  rw [← M.tail_rot, Equiv.apply_symm_apply]

lemma own_rot2_symm {k : ℕ} (hl : M.Local k) {x : M.D} (hx : ¬ M.real (M.tail x)) :
    M.own (M.rot.symm (M.rot.symm x)) = M.own x := by
  have h := hl.straight (M.rot.symm (M.rot.symm x)) (by rw [tail_rot_symm, tail_rot_symm]; exact hx)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h; exact h.symm

/-- Two owners crossing at `x` have no common real endpoint. -/
lemma ends_ne {k : ℕ} (hl : M.Local k) {a b : M.D} (hne : M.own a ≠ M.own b)
    (ha : M.real (M.tail a)) {x : M.W} (hxa : x ∈ M.dumOf (M.own a)) (hxb : x ∈ M.dumOf (M.own b)) :
    M.tail a ≠ M.tail b := by
  intro heq
  exact disjoint_left.mp (hl.adj _ _ hne ⟨a, b, ha, heq, rfl, rfl⟩) hxa hxb

lemma ka (hl : M.Local 3) (hf : M.Filled) (h3 : M.Faces3) {d : M.D} (hd : M.Inner d)
    (h : M.Ty 3 0 d) (h' : M.Ty 5 0 (M.tau d)) :
    M.Ty 3 2 (M.claimA d) ∧ ¬ (M.real (M.tail (M.claimA d)) ∧ M.real (M.head (M.claimA d))) ∧
      2 ≤ M.fr (M.rev (M.claimA d)) := by
  have hq : ¬ M.Q0 d := fun h0 => by rw [Q0, h.1] at h0; exact absurd h0.1 (by norm_num)
  have hT : ∀ y ∈ orbitF M.succ d, ¬ M.real (M.tail y) := fun y hy => t0_tail M h hy
  have hpr : M.succ.symm d = M.succ (M.succ d) := pred_of_fs3 M h.1
  have hX : ¬ M.real (M.tail (M.succ.symm d)) := hT _ (mem_pred M d)
  have hXs : ¬ M.real (M.head (M.succ d)) := by rw [← tail_succ]; exact hT _ (mem_s2 M d)
  have hv : M.real (M.head (M.strt (M.succ d))) :=
    far_real M hl hd hq ((M.fr_eq_zero.mp h'.2) _ (mem_pred M _)) hXs
  set rq := M.rot.symm (M.rot.symm (M.succ.symm d)) with hrq
  have htrq : M.tail rq = M.tail (M.succ.symm d) := by rw [hrq, tail_rot_symm, tail_rot_symm]
  have hsq : M.strt (M.rev rq) = M.succ.symm d := by
    unfold strt; rw [M.rev_rev, hrq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hpd : M.succ.symm d = M.rot (M.rev (M.succ d)) := by rw [hpr, succ_apply]
  have hu : M.real (M.head rq) := by
    by_contra hu
    refine no_straight4 M hl (M.rev rq) hu (by rw [head_rev, htrq]; exact hX) ?_ ?_
    · rw [hsq, head_pred]; exact hd.1
    · rw [hsq, strt_pred, ← tail_succ]
      exact (M.fr_eq_zero.mp (fr_rev_zero M hl hd h')) _ (mem_s2 M _)
  have hXr : ¬ M.real (M.tail (M.rev (M.succ d))) := hXs
  have hrq3 : rq = M.succ (M.rev (M.strt (M.succ d))) := by
    rw [succ_apply, M.rev_rev, hrq, hpd, Equiv.symm_apply_apply, rot_symm_eq M hl hXr]; rfl
  have hp0 : M.Ty 3 2 (M.rev (M.strt (M.succ d))) := by
    apply t2_of M hl hf h3
    · exact hv
    · rw [head_rev, tail_strt]; exact hXs
    · rw [← hrq3]; exact hu
  by_cases hw : M.real (M.head (M.strt d))
  · have hc : M.claimA d = rq := by unfold claimA; rw [if_pos hw]
    rw [hc]
    refine ⟨?_, fun hh => hX (htrq ▸ hh.1), ?_⟩
    · rw [hrq3]; exact (ty_of_mem M (mem_s M _)).mpr hp0
    · have hs1 : M.succ (M.rev rq) = M.rev (M.succ d) := by
        rw [succ_apply, M.rev_rev, hrq, Equiv.apply_symm_apply, hpd, Equiv.symm_apply_apply]
      have hs3 : M.tail (M.succ (M.succ (M.succ (M.rev rq)))) = M.head (M.strt d) := by
        rw [hs1, succ_rev_succ, tail_succ]
      refine fr_two M (self_mem_orbitF _ _) (mem_s3 M _) ?_ hu (by rw [hs3]; exact hw)
      intro heq
      have h2 : M.tail (M.rev rq) = M.tail (M.rev (M.strt d)) := by
        rw [heq, hs3]; rfl
      have hne : M.own (M.rev rq) ≠ M.own (M.rev (M.strt d)) := by
        rw [M.own_rev, M.own_rev, hrq, own_rot2_symm M hl hX, own_strt M hl d hd.2]
        intro he
        have := hl.alt (M.rev (M.succ.symm d))
          (by show ¬ M.real (M.head _); rw [head_pred]; exact hd.1)
        rw [← succ_apply, succ_pred, M.own_rev] at this; exact this he.symm
      refine ends_ne M hl hne hu (x := M.tail d) ?_ ?_ h2
      · rw [M.own_rev, hrq, own_rot2_symm M hl hX]
        have := mem_dumOf M (x := M.rev (M.succ.symm d)) (e := M.own (M.succ.symm d))
          (by show ¬ M.real (M.head _); rw [head_pred]; exact hd.1) (M.own_rev _)
        rwa [show M.tail (M.rev (M.succ.symm d)) = M.tail d from head_pred M d] at this
      · rw [M.own_rev, own_strt M hl d hd.2]; exact mem_dumOf M hd.1 rfl
  · have hc : M.claimA d = M.rev (M.strt (M.succ d)) := by unfold claimA; rw [if_neg hw]
    rw [hc]
    refine ⟨hp0, fun hh => hXs (by rw [head_rev, tail_strt] at hh; exact hh.2), ?_⟩
    have hp : ¬ M.real (M.tail d) := hd.1
    set y1 := M.rev (M.strt (M.rev d)) with hy1
    have hw' : M.real (M.tail y1) := by
      by_contra hr
      have hs : M.strt y1 = d := by
        rw [hy1]; unfold strt; rw [M.rev_rev, M.rev_rev]; exact rot4 M hl hp
      refine no_straight4 M hl y1 hr ?_ (by rw [hs]; exact hd.2) (by rw [hs]; exact hw)
      rw [hy1, head_rev, tail_strt, head_rev]; exact hp
    have hs2 : M.succ (M.succ y1) = M.strt (M.succ d) := by
      have e1 : M.succ y1 = M.rev (M.succ.symm d) := by
        rw [hy1, succ_apply, M.rev_rev, pred_eq, M.rev_rev, rot_symm_eq M hl hp]
        unfold strt; rw [M.rev_rev]
      rw [e1, succ_apply, M.rev_rev, hpd]; rfl
    rw [M.rev_rev, ← hs2, fr_succ, fr_succ]
    have hs3 : M.tail (M.succ (M.succ (M.succ y1))) = M.head (M.strt (M.succ d)) := by
      rw [tail_succ, hs2]
    refine fr_two M (self_mem_orbitF _ _) (mem_s3 M _) ?_ hw' (by rw [hs3]; exact hv)
    intro heq
    have h2 : M.tail y1 = M.tail (M.rev (M.strt (M.succ d))) := by rw [heq, hs3]; rfl
    have hne : M.own y1 ≠ M.own (M.rev (M.strt (M.succ d))) := by
      rw [hy1, M.own_rev, M.own_rev, own_strt M hl (M.rev d) (by rw [head_rev]; exact hp),
        own_strt M hl (M.succ d) hXs, M.own_rev]
      have := hl.alt (M.rev d) hd.2
      rw [M.own_rev] at this; exact fun he => this (he ▸ rfl)
    refine ends_ne M hl hne hw' (x := M.head d) ?_ ?_ h2
    · rw [hy1, M.own_rev, own_strt M hl (M.rev d) (by rw [head_rev]; exact hp)]
      exact mem_dumOf M (x := M.rev d) hd.2 rfl
    · rw [M.own_rev, own_strt M hl (M.succ d) hXs]
      have := mem_dumOf M (x := M.succ d) (by rw [tail_succ]; exact hd.2) rfl
      rwa [tail_succ] at this

/-! ### Saturated `P0` cells -/

/-- Crossing-even trail ends from a `P0` cell (as in the `ConfigC` sum). -/
def SE (y : M.D) : Prop := M.Ty 3 0 y ∨ M.Ty 5 0 y ∨ M.Ty 3 1 y

/-- Extra crossing on `own x` beyond `tail x` / beyond `head x`. -/
def XB (x : M.D) : Prop := ¬ M.real (M.head (M.strt (M.rev x)))
def XF (x : M.D) : Prop := ¬ M.real (M.head (M.strt x))

lemma strt_rev_rev (x : M.D) : M.strt (M.rev x) = M.rot (M.rot x) := by
  unfold strt; rw [M.rev_rev]

lemma p0_tail {d y : M.D} (h : M.Ty 5 0 d) (hy : y ∈ orbitF M.succ d) : ¬ M.real (M.tail y) :=
  (M.fr_eq_zero.mp h.2) y hy

lemma p0_head {d : M.D} (h : M.Ty 5 0 d) : ¬ M.real (M.head d) := by
  rw [← tail_succ]; exact p0_tail M h (mem_s M d)

lemma not_XB_XF (hl : M.Local 3) {x : M.D} (h : M.Ty 5 0 x) : ¬ (M.XB x ∧ M.XF x) := by
  rintro ⟨hb, hf⟩
  have hx : ¬ M.real (M.tail x) := p0_tail M h (self_mem_orbitF _ _)
  have hs : M.strt (M.rev (M.strt (M.rev x))) = x := by
    rw [strt_rev_rev, strt_rev_rev, rot4 M hl hx]
  refine no_straight4 M hl (M.rev (M.strt (M.rev x))) hb ?_ (by rw [hs]; exact p0_head M h)
    (by rw [hs]; exact hf)
  rw [head_rev, tail_strt, head_rev]; exact hx

/-- The four darts of the face across `x` around its two crossing corners. -/
lemma across (hl : M.Local 3) {x : M.D} (h : M.Ty 5 0 x) :
    M.succ (M.rev (M.strt (M.rev (M.succ x)))) = M.rev x ∧
      M.succ (M.rev x) = M.strt (M.succ.symm x) := by
  have hx : ¬ M.real (M.tail x) := p0_tail M h (self_mem_orbitF _ _)
  have hsx : ¬ M.real (M.tail (M.succ x)) := p0_tail M h (mem_s M x)
  constructor
  · rw [succ_apply, M.rev_rev, strt_rev_rev, ← rot_symm_eq M hl hsx, succ_apply,
      Equiv.symm_apply_apply]
  · rw [strt_pred]

lemma sat_local (hl : M.Local 3) {x : M.D} (h : M.Ty 5 0 x) (hS : M.SE (M.tau x)) :
    (M.XF (M.succ.symm x) ↔ M.XB (M.succ x)) ∧
      (¬ M.XF (M.succ.symm x) → ¬ M.XB (M.succ x) → M.Ty 3 1 (M.rev x)) := by
  obtain ⟨a1, a2⟩ := across M hl h
  set y := M.rev (M.strt (M.rev (M.succ x))) with hy
  have hty : M.tail y = M.head (M.strt (M.rev (M.succ x))) := rfl
  have h3y : M.tail (M.succ (M.succ (M.succ y))) = M.head (M.strt (M.succ.symm x)) := by
    rw [a1, a2, tail_succ]
  have hmem : M.rev x ∈ orbitF M.succ y := by rw [← a1]; exact mem_s M y
  have hfr_eq : M.fr (M.rev x) = M.fr y := fr_of_mem M hmem
  have hfs_eq : M.fs (M.rev x) = M.fs y := fs_of_mem M hmem
  -- if a real corner exists then the trail ends at `rev x`
  have key : (M.real (M.tail y) ∨ M.real (M.tail (M.succ (M.succ (M.succ y))))) →
      M.tau x = M.rev x ∧ 1 ≤ M.fr y := by
    intro hr
    have h1 : 1 ≤ M.fr y := by
      unfold fr; apply card_pos.mpr
      rcases hr with hr | hr
      · exact ⟨y, mem_filter.mpr ⟨self_mem_orbitF _ _, hr⟩⟩
      · exact ⟨_, mem_filter.mpr ⟨mem_s3 M y, hr⟩⟩
    refine ⟨?_, h1⟩
    have hq : ¬ M.Q0 (M.rev x) := fun hq => by
      have := hq.2; rw [hfr_eq] at this; omega
    unfold tau; rw [if_pos hq]
  have hS' : ∀ (hr : M.real (M.tail y) ∨ M.real (M.tail (M.succ (M.succ (M.succ y))))),
      M.fs y = 3 := by
    intro hr
    obtain ⟨ht, h1⟩ := key hr
    rw [ht] at hS
    rcases hS with c | c | c
    · have := c.2; rw [hfr_eq] at this; omega
    · have := c.2; rw [hfr_eq] at this; omega
    · rw [← hfs_eq]; exact c.1
  constructor
  · unfold XF XB
    rw [← h3y, ← hty]
    constructor
    · intro hq hp
      have h3 := hS' (Or.inl hp)
      have := (orbit3 M.succ y h3).1
      rw [this] at hq; exact hq hp
    · intro hp hq
      have h3 := hS' (Or.inr hq)
      have := (orbit3 M.succ y h3).1
      rw [this] at hq; exact hp hq
  · intro hq hp
    simp only [XF, XB, not_not] at hq hp
    obtain ⟨ht, h1⟩ := key (Or.inl hp)
    rw [ht] at hS
    rcases hS with c | c | c
    · have := c.2; rw [hfr_eq] at this; omega
    · have := c.2; rw [hfr_eq] at this; omega
    · exact c

/-- At a good corner the `T1` across `x` has `T2` cells on both outer sides. -/
lemma dbl (hl : M.Local 3) (hf : M.Filled) (h3 : M.Faces3) {x : M.D} (h : M.Ty 5 0 x)
    (b0 : ¬ M.XB x) (f0 : ¬ M.XF x) (fm : ¬ M.XF (M.succ.symm x)) (bp : ¬ M.XB (M.succ x)) :
    M.Ty 3 2 (M.rev (M.succ (M.rev x))) ∧ M.Ty 3 2 (M.rev (M.succ.symm (M.rev x))) := by
  simp only [XB, XF, not_not] at b0 f0 fm bp
  have hx : ¬ M.real (M.tail x) := p0_tail M h (self_mem_orbitF _ _)
  have hsx : ¬ M.real (M.tail (M.succ x)) := p0_tail M h (mem_s M x)
  obtain ⟨a1, a2⟩ := across M hl h
  constructor
  · rw [a2]
    apply t2_of M hl hf h3
    · show M.real (M.head _); exact fm
    · rw [head_rev, strt_pred, tail_succ, head_rev]; exact hx
    · rw [succ_apply, M.rev_rev, strt_pred, succ_apply, M.rev_rev, ← strt_rev_rev]; exact b0
  · set w := M.rev (M.strt x) with hw
    have hT := t2_of M hl hf h3 (p := w) f0
      (by rw [hw, head_rev, tail_strt]; exact p0_head M h)
      (by rw [hw, succ_apply, M.rev_rev]; unfold strt
          rw [← strt_rev_rev, ← succ_apply]; exact bp)
    have : M.rev (M.succ.symm (M.rev x)) = M.succ w := by
      rw [pred_eq, M.rev_rev, hw, succ_apply, M.rev_rev, rot_symm_eq M hl
        (by show ¬ M.real (M.head x); exact p0_head M h)]
      rfl
    rw [this]; exact (ty_of_mem M (mem_s M w)).mpr hT

theorem good5 : ∀ B F : Fin 5 → Bool, (∀ j, ¬(B j = true ∧ F j = true)) →
    (∀ i, F (i - 1) = B (i + 1)) →
      ∃ i, B i = false ∧ F i = false ∧ F (i - 1) = false ∧ B (i + 1) = false := by
  decide

/-- Saturated `P0` face: every trail end is crossing-even. -/
def Sat (d : M.D) : Prop := M.Ty 5 0 d ∧ ∀ y ∈ orbitF M.succ d, M.SE (M.tau y)

lemma exists_good (hl : M.Local 3) {d : M.D} (hs : M.Sat d) :
    ∃ x ∈ orbitF M.succ d, ¬ M.XB x ∧ ¬ M.XF x ∧ ¬ M.XF (M.succ.symm x) ∧ ¬ M.XB (M.succ x) := by
  have h5 : (M.succ ^ 5) d = d := by
    have := pow_card_orbitF M.succ d; rwa [show (orbitF M.succ d).card = 5 from hs.1.1] at this
  let dd : Fin 5 → M.D := fun i => (M.succ ^ (i : ℕ)) d
  have hmem : ∀ i, dd i ∈ orbitF M.succ d := fun i => pow_mem_orbitF M.succ d _
  have hty : ∀ i, M.Ty 5 0 (dd i) := fun i => (ty_of_mem M (hmem i)).mpr hs.1
  have hsucc : ∀ i, M.succ (dd i) = dd (i + 1) := by
    intro i
    show M.succ ((M.succ ^ (i : ℕ)) d) = (M.succ ^ ((i + 1 : Fin 5) : ℕ)) d
    rw [Fin.val_add, show ((1 : Fin 5) : ℕ) = 1 from rfl, ← pow_mod_of M.succ d h5,
      pow_succ', Perm.mul_apply]
  have hpred : ∀ i, M.succ.symm (dd i) = dd (i - 1) := by
    intro i
    rw [Equiv.symm_apply_eq, hsucc, sub_add_cancel]
  obtain ⟨i, b0, f0, fm, bp⟩ := good5 (fun i => decide (M.XB (dd i))) (fun i => decide (M.XF (dd i)))
    (fun j hj => not_XB_XF M hl (hty j) ⟨of_decide_eq_true hj.1, of_decide_eq_true hj.2⟩)
    (fun i => by
      have := (sat_local M hl (hty i) (hs.2 _ (hmem i))).1
      rw [hpred, hsucc] at this
      exact Bool.decide_congr this)
  refine ⟨dd i, hmem i, of_decide_eq_false b0, of_decide_eq_false f0, ?_, ?_⟩
  · rw [hpred]; exact of_decide_eq_false fm
  · rw [hsucc]; exact of_decide_eq_false bp

/-! ### Counting the claims -/

/-- Claimable `T2` darts: those with a crossing endpoint (two per `T2`). -/
def Cl (z : M.D) : Prop := M.Ty 3 2 z ∧ ¬ (M.real (M.tail z) ∧ M.real (M.head z))

lemma succ_ne_self (h3 : M.Faces3) (x : M.D) : M.succ x ≠ x := by
  intro h
  have := card_orbitF_le M.succ x (p := 1) (by norm_num) (by simpa using h)
  have := h3 x; omega

lemma one_dummy_end (h3 : M.Faces3) {z : M.D} (h : M.fr (M.rev z) ≤ 1) :
    ¬ (M.real (M.tail z) ∧ M.real (M.head z)) := by
  rintro ⟨a, b⟩
  have := fr_two M (self_mem_orbitF _ (M.rev z)) (mem_s M (M.rev z))
    (succ_ne_self M h3 _).symm b (by rw [tail_succ, head_rev]; exact a)
  omega

lemma sum_ind_card (P : M.D → Prop) : ∑ d, ind (P d) = ((univ.filter P).card : ℚ) := by
  rw [Finset.natCast_card_filter]; rfl

lemma sum_ind_rev (P : M.D → Prop) : ∑ d, ind (P (M.rev d)) = ∑ d, ind (P d) :=
  Equiv.sum_comp M.rev (fun d => ind (P d))

lemma cl_face (d : M.D) :
    ∑ y ∈ orbitF M.succ d, ind (M.Cl y) ≤ ∑ y ∈ orbitF M.succ d, 2 * ind (M.Ty 3 2 y) / (M.fs y : ℚ) := by
  rw [sum_cnt_face M 2 d]
  by_cases h : M.Ty 3 2 d
  · rw [ind_true h, sum_orbit3 M d h.1]
    have hfr := h.2
    unfold fr at hfr
    rw [card_filter, sum_orbit3 M d h.1] at hfr
    have e2 : M.head (M.succ (M.succ d)) = M.tail d := by
      rw [← tail_succ, (orbit3 M.succ d h.1).1]
    unfold Cl
    simp only [tail_succ] at hfr ⊢
    rw [e2]
    by_cases a : M.real (M.tail d) <;> by_cases b : M.real (M.head d) <;>
      by_cases c : M.real (M.head (M.succ d)) <;> simp_all [ind] <;> (try split_ifs) <;> norm_num
  · rw [ind_false h]
    have : ∀ y ∈ orbitF M.succ d, ind (M.Cl y) = 0 := fun y hy =>
      ind_false (fun hc => h ((ty_of_mem M hy).mp hc.1))
    rw [sum_congr rfl this]; simp

lemma cl_total : ∑ z, ind (M.Cl z) ≤ 2 * M.cnt (M.Ty 3 2) := by
  rw [cnt_eq_sum]; exact sum_le_of_faces M _ _ (cl_face M)

lemma cl_split :
    ∑ z, ind (M.Cl z ∧ M.Ty 3 1 (M.rev z)) + ∑ z, ind (M.Cl z ∧ M.Ty 4 1 (M.rev z)) +
      ∑ z, ind (M.Cl z ∧ 2 ≤ M.fr (M.rev z)) ≤ ∑ z, ind (M.Cl z) := by
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun z _ => ind3_le _ _ _ _ ?_ ?_ ?_
  · rintro ⟨a, b⟩; have := a.1; rw [b.1] at this; norm_num at this
  · rintro ⟨a, b⟩; rw [a.2] at b; omega
  · rintro ⟨a, b⟩; rw [a.2] at b; omega

lemma strt_inj {x y : M.D} (h : M.strt x = M.strt y) : x = y := by
  unfold strt at h; exact M.rev.injective (M.rot.injective (M.rot.injective h))

lemma kc_count (hl : M.Local 3) (hf : M.Filled) (h3 : M.Faces3) :
    M.NT (M.Ty 4 1) (M.Ty 3 0) ≤ ∑ z, ind (M.Cl z ∧ M.Ty 4 1 (M.rev z)) := by
  unfold NT; rw [sum_ind_card, sum_ind_card]
  exact_mod_cast card_le_card_of_injOn (fun d => M.rev (M.succ (M.succ d)))
    (by
      intro d hd
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hd ⊢
      obtain ⟨hte, h41, h30⟩ := hd
      have hT : M.Ty 4 1 (M.succ (M.succ d)) := (ty_of_mem M (mem_s2 M d)).mpr h41
      refine ⟨⟨kc M hl hf h3 hte.1 h41 h30, one_dummy_end M h3 ?_⟩, ?_⟩
      · rw [M.rev_rev, hT.2]
      · rw [M.rev_rev]; exact hT)
    (by
      intro a _ b _ hab
      exact M.succ.injective (M.succ.injective (M.rev.injective hab)))

lemma claimA_tail (hl : M.Local 3) {d : M.D} (hd : M.Inner d) (h : M.Ty 3 0 d)
    (h' : M.Ty 5 0 (M.tau d)) :
    (M.real (M.head (M.strt d)) → ¬ M.real (M.tail (M.claimA d))) ∧
      (¬ M.real (M.head (M.strt d)) → M.real (M.tail (M.claimA d))) := by
  have hq : ¬ M.Q0 d := fun h0 => by rw [Q0, h.1] at h0; exact absurd h0.1 (by norm_num)
  constructor
  · intro hw
    unfold claimA; rw [if_pos hw, tail_rot_symm, tail_rot_symm]
    exact t0_tail M h (mem_pred M d)
  · intro hw
    unfold claimA; rw [if_neg hw]
    show M.real (M.head _)
    refine far_real M hl hd hq ((M.fr_eq_zero.mp h'.2) _ (mem_pred M _)) ?_
    rw [← tail_succ]; exact t0_tail M h (mem_s2 M d)

lemma ka_count (hl : M.Local 3) (hf : M.Filled) (h3 : M.Faces3) :
    M.NT (M.Ty 3 0) (M.Ty 5 0) ≤ ∑ z, ind (M.Cl z ∧ 2 ≤ M.fr (M.rev z)) := by
  unfold NT; rw [sum_ind_card, sum_ind_card]
  exact_mod_cast card_le_card_of_injOn (fun d => M.claimA d)
    (by
      intro d hd
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hd ⊢
      obtain ⟨hte, h30, h50⟩ := hd
      obtain ⟨a, b, c⟩ := ka M hl hf h3 hte.1 h30 h50
      exact ⟨⟨a, b⟩, c⟩)
    (by
      intro a ha b hb hab
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
      have ta := claimA_tail M hl ha.1.1 ha.2.1 ha.2.2
      have tb := claimA_tail M hl hb.1.1 hb.2.1 hb.2.2
      have hab' : M.claimA a = M.claimA b := hab
      by_cases wa : M.real (M.head (M.strt a)) <;> by_cases wb : M.real (M.head (M.strt b))
      · unfold claimA at hab'; rw [if_pos wa, if_pos wb] at hab'
        exact M.succ.symm.injective (M.rot.symm.injective (M.rot.symm.injective hab'))
      · exact absurd (hab' ▸ tb.2 wb) (ta.1 wa)
      · exact absurd (hab' ▸ ta.2 wa) (tb.1 wb)
      · unfold claimA at hab'; rw [if_neg wa, if_neg wb] at hab'
        exact M.succ.injective (strt_inj M (M.rev.injective hab')))

/-- An inner `T1` dart whose two outer sides both face `T2` cells. -/
def D2 (e : M.D) : Prop :=
  M.Inner e ∧ M.Ty 3 1 e ∧ M.Ty 3 2 (M.rev (M.succ e)) ∧ M.Ty 3 2 (M.rev (M.succ.symm e))

lemma kd_face (hl : M.Local 3) (hf : M.Filled) (h3 : M.Faces3) (d : M.D) :
    ∑ y ∈ orbitF M.succ d, (1 * ind (M.Ty 3 1 y) / (M.fs y : ℚ) + ind (M.D2 y)) ≤
      ∑ y ∈ orbitF M.succ d, ind (M.Cl (M.rev y) ∧ M.Ty 3 1 y) := by
  rw [sum_add_distrib, sum_cnt_face M 1 d]
  by_cases h : M.Ty 3 1 d
  · have hn : 0 < M.nI d := by
      have := nI_fr1 M (d := d) h.2 (by rw [h.1]; norm_num); rw [h.1] at this; omega
    obtain ⟨e, he⟩ := card_pos.mp hn
    rw [mem_filter] at he
    obtain ⟨heo, hei⟩ := he
    have hoe := orbitF_eq M.succ heo
    have hte : M.Ty 3 1 e := (ty_of_mem M heo).mpr h
    rw [← hoe, sum_orbit3 M e hte.1, sum_orbit3 M e hte.1, ind_true h]
    have hv := tri_corner_real M hte hei
    have hp := pred_of_fs3 M hte.1
    have n2 : ¬ M.D2 (M.succ e) := fun hD => hD.1.2 (by rw [← tail_succ, ← hp]; exact hv)
    have n3 : ¬ M.D2 (M.succ (M.succ e)) := fun hD => hD.1.1 (by rw [← hp]; exact hv)
    rw [ind_false n2, ind_false n3]
    have hT2 : M.Ty 3 1 (M.succ e) := (ty_of_mem M (mem_s M e)).mpr hte
    have hT3 : M.Ty 3 1 (M.succ (M.succ e)) := (ty_of_mem M (mem_s2 M e)).mpr hte
    have c2 : M.Ty 3 2 (M.rev (M.succ e)) → M.Cl (M.rev (M.succ e)) ∧ M.Ty 3 1 (M.succ e) :=
      fun t => ⟨⟨t, one_dummy_end M h3 (by rw [M.rev_rev, hT2.2])⟩, hT2⟩
    have c3 : M.Ty 3 2 (M.rev (M.succ (M.succ e))) →
        M.Cl (M.rev (M.succ (M.succ e))) ∧ M.Ty 3 1 (M.succ (M.succ e)) :=
      fun t => ⟨⟨t, one_dummy_end M h3 (by rw [M.rev_rev, hT3.2])⟩, hT3⟩
    have hs := t1_side M hl hf h3 hte hei
    rw [hp] at hs
    have g1 := ind_nonneg (M.Cl (M.rev e) ∧ M.Ty 3 1 e)
    by_cases hD : M.D2 e
    · rw [ind_true hD, ind_true (c2 hD.2.2.1), ind_true (c3 (by rw [← hp]; exact hD.2.2.2))]
      linarith
    · rw [ind_false hD]
      rcases hs with t | t
      · rw [ind_true (c2 t)]
        linarith [ind_nonneg (M.Cl (M.rev (M.succ (M.succ e))) ∧ M.Ty 3 1 (M.succ (M.succ e)))]
      · rw [ind_true (c3 t)]
        linarith [ind_nonneg (M.Cl (M.rev (M.succ e)) ∧ M.Ty 3 1 (M.succ e))]
  · rw [ind_false h]
    have : ∀ y ∈ orbitF M.succ d, ind (M.D2 y) = 0 := fun y hy =>
      ind_false (fun hD => h ((ty_of_mem M hy).mp hD.2.1))
    rw [sum_congr rfl this]
    simp only [sum_const_zero, mul_zero, zero_add]
    exact sum_nonneg fun y _ => ind_nonneg _

lemma kd_count (hl : M.Local 3) (hf : M.Filled) (h3 : M.Faces3) :
    M.cnt (M.Ty 3 1) + ∑ e, ind (M.D2 e) ≤ ∑ z, ind (M.Cl z ∧ M.Ty 3 1 (M.rev z)) := by
  have e1 : M.cnt (M.Ty 3 1) + ∑ e, ind (M.D2 e) =
      ∑ y, (1 * ind (M.Ty 3 1 y) / (M.fs y : ℚ) + ind (M.D2 y)) := by
    rw [sum_add_distrib, ← cnt_eq_sum, one_mul]
  have e2 : ∑ z, ind (M.Cl z ∧ M.Ty 3 1 (M.rev z)) = ∑ y, ind (M.Cl (M.rev y) ∧ M.Ty 3 1 y) := by
    rw [← sum_ind_rev M (fun z => M.Cl z ∧ M.Ty 3 1 (M.rev z))]
    exact sum_congr rfl fun y _ => by simp only [M.rev_rev]
  rw [e1, e2]; exact sum_le_of_faces M _ _ (kd_face M hl hf h3)

lemma sat_of_mem {d y : M.D} (hy : y ∈ orbitF M.succ d) : M.Sat y ↔ M.Sat d := by
  unfold Sat; rw [ty_of_mem M hy, orbitF_eq M.succ hy]

lemma sum_face_P (P : M.D → Prop) (hP : ∀ d y, y ∈ orbitF M.succ d → (P y ↔ P d)) (d : M.D) :
    ∑ y ∈ orbitF M.succ d, ind (P y) / (M.fs y : ℚ) = ind (P d) :=
  sum_orbit_const M (fun y => ind (P y)) d (fun y hy => ind_congr (hP d y hy))

/-- Good corner of a saturated `P0`. -/
def G0 (x : M.D) : Prop :=
  M.Sat x ∧ ¬ M.XB x ∧ ¬ M.XF x ∧ ¬ M.XF (M.succ.symm x) ∧ ¬ M.XB (M.succ x)

lemma sat_count (hl : M.Local 3) (hf : M.Filled) (h3 : M.Faces3) :
    M.cnt M.Sat ≤ ∑ e, ind (M.D2 e) := by
  have s1 : M.cnt M.Sat ≤ ∑ x, ind (M.G0 x) := by
    unfold cnt
    refine sum_le_of_faces M _ _ fun d => ?_
    rw [sum_face_P M M.Sat (fun d y hy => sat_of_mem M hy) d]
    by_cases hs : M.Sat d
    · rw [ind_true hs]
      obtain ⟨x, hx, g⟩ := exists_good M hl hs
      have : ind (M.G0 x) = 1 := ind_true ⟨(sat_of_mem M hx).mpr hs, g⟩
      rw [← this]
      exact single_le_sum (f := fun y => ind (M.G0 y)) (fun y _ => ind_nonneg _) hx
    · rw [ind_false hs]; exact sum_nonneg fun y _ => ind_nonneg _
  have s2 : ∑ x, ind (M.G0 x) ≤ ∑ x, ind (M.D2 (M.rev x)) := by
    refine sum_le_sum fun x _ => ind_mono ?_
    rintro ⟨hs, b0, f0, fm, bp⟩
    have h := hs.1
    have hin : M.Inner x := ⟨p0_tail M h (self_mem_orbitF _ _), p0_head M h⟩
    have ⟨t1, t2⟩ := dbl M hl hf h3 h b0 f0 fm bp
    exact ⟨inner_rev M hin, (sat_local M hl h (hs.2 x (self_mem_orbitF _ _))).2 fm bp, t1, t2⟩
  rw [sum_ind_rev M M.D2] at s2
  linarith

lemma ind3_or (a b1 b2 b3 : Prop) (h12 : ¬ (b1 ∧ b2)) (h13 : ¬ (b1 ∧ b3)) (h23 : ¬ (b2 ∧ b3)) :
    ind (a ∧ b1) + ind (a ∧ b2) + ind (a ∧ b3) ≤ ind (a ∧ (b1 ∨ b2 ∨ b3)) := by
  unfold ind; split_ifs <;> norm_num <;> tauto

lemma kpart (hl : M.Local 3) :
    M.NT (M.Ty 3 0) (M.Ty 5 0) + M.NT (M.Ty 5 0) (M.Ty 5 0) + M.NT (M.Ty 3 1) (M.Ty 5 0) -
      4 * M.cnt (M.Ty 5 0) ≤ M.cnt M.Sat := by
  rw [NT_symm M hl (M.Ty 3 0), NT_symm M hl (M.Ty 3 1), NT_assoc, NT_assoc, NT_assoc]
  have p1 : ∑ d, ind ((M.TE d ∧ M.Ty 5 0 d) ∧ M.Ty 3 0 (M.tau d)) +
      ∑ d, ind ((M.TE d ∧ M.Ty 5 0 d) ∧ M.Ty 5 0 (M.tau d)) +
      ∑ d, ind ((M.TE d ∧ M.Ty 5 0 d) ∧ M.Ty 3 1 (M.tau d)) ≤
      ∑ d, ind ((M.TE d ∧ M.Ty 5 0 d) ∧ M.SE (M.tau d)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun d _ => ind3_or _ _ _ _ (ex_ty M (by norm_num) _) (ex_ty M (by norm_num) _)
      (ex_ty M (by norm_num) _)
  have p2 : ∑ d, ind ((M.TE d ∧ M.Ty 5 0 d) ∧ M.SE (M.tau d)) ≤
      ∑ d, (4 * ind (M.Ty 5 0 d) / (M.fs d : ℚ) + ind (M.Sat d) / (M.fs d : ℚ)) := by
    refine sum_le_of_faces M _ _ fun d => ?_
    rw [sum_add_distrib, sum_cnt_face M 4 d, sum_face_P M M.Sat (fun d y hy => sat_of_mem M hy) d]
    by_cases h : M.Ty 5 0 d
    · rw [ind_true h]
      have hc : (orbitF M.succ d).card = 5 := h.1
      by_cases hs : M.Sat d
      · rw [ind_true hs]
        calc ∑ y ∈ orbitF M.succ d, ind ((M.TE y ∧ M.Ty 5 0 y) ∧ M.SE (M.tau y))
            ≤ ∑ y ∈ orbitF M.succ d, (1 : ℚ) := sum_le_sum fun y _ => ind_le_one _
          _ = 4 * 1 + 1 := by rw [sum_const, hc]; norm_num
      · rw [ind_false hs]
        have : ∃ y ∈ orbitF M.succ d, ¬ M.SE (M.tau y) := by
          by_contra hn; push Not at hn; exact hs ⟨h, hn⟩
        obtain ⟨y0, hy0, hn⟩ := this
        rw [← add_sum_erase _ _ hy0, ind_false (fun hh => hn hh.2)]
        calc 0 + ∑ y ∈ (orbitF M.succ d).erase y0, ind ((M.TE y ∧ M.Ty 5 0 y) ∧ M.SE (M.tau y))
            ≤ 0 + ∑ y ∈ (orbitF M.succ d).erase y0, (1 : ℚ) := by
              gcongr with y; exact ind_le_one _
          _ = 4 * 1 + 0 := by rw [sum_const, card_erase_of_mem hy0, hc]; norm_num
    · rw [ind_false h]
      have hs : ¬ M.Sat d := fun hs => h hs.1
      rw [ind_false hs]
      have : ∀ y ∈ orbitF M.succ d, ind ((M.TE y ∧ M.Ty 5 0 y) ∧ M.SE (M.tau y)) = 0 :=
        fun y hy => ind_false (fun hh => h ((ty_of_mem M hy).mp hh.1.2))
      rw [sum_congr rfl this]; simp
  have e : ∑ d, (4 * ind (M.Ty 5 0 d) / (M.fs d : ℚ) + ind (M.Sat d) / (M.fs d : ℚ)) =
      4 * M.cnt (M.Ty 5 0) + M.cnt M.Sat := by
    rw [sum_add_distrib, cnt_eq_sum]; rfl
  linarith

/-- **The configuration inequality (Goetze et al., 9.C).** -/
theorem configC (hl : M.Local 3) (hf : M.Filled) (h3 : M.Faces3) : M.ConfigC := by
  unfold ConfigC
  have := cl_split M
  have := cl_total M
  have := kc_count M hl hf h3
  have := ka_count M hl hf h3
  have := kd_count M hl hf h3
  have := sat_count M hl hf h3
  have := kpart M hl
  linarith

/-! Sanity: the `good5` hypotheses are satisfiable by non-trivial patterns (one extra crossing
beyond a corner, matched by the opposite edge), and the witness is found. -/
example : (∀ j : Fin 5, ¬((decide (j = 2)) = true ∧ (decide (j = 0)) = true)) ∧
    (∀ i : Fin 5, decide (i - 1 = 0) = decide (i + 1 = 2)) := by decide

example : ∃ i : Fin 5, decide (i = 2) = false ∧ decide (i = 0) = false ∧
    decide (i - 1 = 0) = false ∧ decide (i + 1 = 2) = false := ⟨3, by decide⟩
