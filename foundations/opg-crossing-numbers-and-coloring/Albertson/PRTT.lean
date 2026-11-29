import Albertson.Trails

/-!
# The linear crossing bound of Pach–Radoičić–Tardos–Tóth on `3`-plane maps

`3 X ≥ 7 |E| − 25 (n − 2)`, i.e. `cr ≥ 7/3 m − 25/3 (n − 2)` (PRTT 2006, Theorem 2), proved by a
face charging on filled planarizations instead of PRTT's induction: with `d`/`r` the crossing /
real corners of a face, `3X − 7m + 25(n−2) ≥ Σ_f (7d + 9r − 25) / ...` by Euler, only `T0`
(charge −4) and `T1` (−2) are negative, and every trail from them ends in a face `C ∉ {T0,T1,Q0}`
with charge at least `2 · #inner sides`.
-/

set_option linter.unusedSectionVars false

open Finset Classical Equiv
noncomputable section

universe u

namespace OMA.AlbertsonFoundations.Maps.PMap

open Discharge2

variable (M : PMap.{u})

/-- Faces other than `T0`, `T1`, `Q0`. -/
def Oth (d : M.D) : Prop := ¬ M.Ty 3 0 d ∧ ¬ M.Ty 3 1 d ∧ ¬ M.Q0 d

lemma oth_of_mem {d y : M.D} (h : y ∈ orbitF M.succ d) : M.Oth y ↔ M.Oth d := by
  unfold Oth; rw [ty_of_mem M h, ty_of_mem M h, q0_iff_ty, q0_iff_ty, ty_of_mem M h]

lemma nI_le_fs_fr (d : M.D) : M.nI d + M.fr d ≤ M.fs d := by
  have h := card_inner M d
  have : M.fr d ≤ ((orbitF M.succ d).filter
      (fun y => M.real (M.tail y) ∨ M.real (M.head y))).card :=
    card_le_card (monotone_filter_right _ fun y _ h => Or.inl h)
  unfold nI; omega

lemma sum_ind_card' (P : M.D → Prop) : ∑ d, ind (P d) = ((univ.filter P).card : ℚ) := by
  rw [Finset.natCast_card_filter]; rfl

/-- Face charge `7d + 9r − 25`. -/
def chg (d : M.D) : ℚ := 7 * ((M.fs d : ℚ) - M.fr d) + 9 * M.fr d - 25

lemma chg_face (h3 : M.Faces3) (d : M.D) :
    -4 * ind (M.Ty 3 0 d) - 2 * ind (M.Ty 3 1 d) + 2 * (ind (M.Oth d) * M.nI d) ≤ M.chg d := by
  have h1 := h3 d; have h2 := fr_le_fs M d; have h4 := nI_le_fs_fr M d
  have h5 : M.fr d = 0 → M.nI d = M.fs d := nI_fr0 M
  have h6 : 0 < M.fr d → M.fr d < M.fs d → M.nI d + M.fr d + 1 ≤ M.fs d := nI_le M
  unfold chg Oth Q0 ind Ty; unfold fs at *
  generalize (orbitF M.succ d).card = a at *
  generalize M.fr d = b at *
  generalize M.nI d = n at *
  have key : ¬ (a = 3 ∧ b = 0) → ¬ (a = 3 ∧ b = 1) → ¬ (a = 4 ∧ b = 0) → 2 * n + 25 ≤ 7 * a + 2 * b := by
    intro c1 c2 c3
    rcases Nat.eq_zero_or_pos b with hb | hb
    · have := h5 hb; omega
    · rcases Nat.lt_or_ge b a with hba | hba
      · have := h6 hb hba; omega
      · omega
  by_cases c1 : a = 3 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := c1; norm_num
  by_cases c2 : a = 3 ∧ b = 1
  · obtain ⟨rfl, rfl⟩ := c2; norm_num
  by_cases c3 : a = 4 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := c3; norm_num
  rw [if_neg c1, if_neg c2, if_pos ⟨c1, c2, c3⟩]
  have : (2 * n + 25 : ℚ) ≤ 7 * a + 2 * b := by exact_mod_cast key c1 c2 c3
  linarith

lemma chg_sum (hl : M.Local 3) :
    ∑ d, M.chg d / (M.fs d : ℚ) = 18 * M.nE + 28 * M.nX - 25 * M.nfaces := by
  have D : (Fintype.card M.D : ℚ) = 2 * M.nE + 4 * M.nX := by
    rw [← card_real_darts' M hl, ← card_dummy_darts M hl]
    have := card_filter_add_card_filter_not (s := (univ : Finset M.D))
      (fun d => M.real (M.tail d))
    rw [card_univ] at this; exact_mod_cast this.symm
  have e : ∀ d, M.chg d / (M.fs d : ℚ) = 7 + 2 * ((M.fr d : ℚ) / M.fs d) - 25 * (1 / M.fs d) := by
    intro d; have := fs_pos M d; unfold chg; field_simp; ring
  simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_fr M hl, ← nfaces_eq]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  rw [D]; ring

lemma chg_lower (h3 : M.Faces3) :
    ∑ d, ((-4) * ind (M.Ty 3 0 d) / (M.fs d : ℚ) + (-2) * ind (M.Ty 3 1 d) / (M.fs d : ℚ) +
      2 * ind (M.Inner d ∧ M.Oth d)) ≤ ∑ d, M.chg d / (M.fs d : ℚ) := by
  refine sum_le_of_faces M _ _ fun d => ?_
  rw [sum_add_distrib, sum_add_distrib, sum_cnt_face M (-4) d, sum_cnt_face M (-2) d, ← mul_sum,
    sum_inner_P M M.Oth d (fun y hy => oth_of_mem M hy)]
  rw [sum_orbit_const M M.chg d (fun y hy => by unfold chg; rw [fs_of_mem M hy, fr_of_mem M hy])]
  have := chg_face M h3 d
  linarith

lemma trail_inj (h3 : M.Faces3) (hl : M.Local 3) (hp : M.NoParX) :
    ∑ d, ind (M.TE d ∧ (M.Ty 3 0 d ∨ M.Ty 3 1 d)) ≤ ∑ d, ind (M.Inner d ∧ M.Oth d) := by
  rw [sum_ind_card', sum_ind_card']
  exact_mod_cast card_le_card_of_injOn M.tau
    (by
      intro d hd
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hd ⊢
      obtain ⟨hte, ht⟩ := hd
      obtain ⟨hi, hq⟩ := tau_spec M hl hte.1
      have hc : M.Ty 4 1 (M.tau d) ∨ M.Ty 5 0 (M.tau d) ∨ M.Lg (M.tau d) := by
        rcases ht with t | t
        · exact tau_T0 M h3 hl hte.1 t
        · exact tau_T1 M h3 hl hp hte.1 t
      refine ⟨hi, ?_, ?_, hq⟩
      · intro t0
        rcases hc with c | c | c
        · exact ex_ty M (by norm_num) _ ⟨t0, c⟩
        · exact ex_ty M (by norm_num) _ ⟨t0, c⟩
        · exact ex_lg M (by norm_num) _ ⟨t0, c⟩
      · intro t1
        rcases hc with c | c | c
        · exact ex_ty M (by norm_num) _ ⟨t1, c⟩
        · exact ex_ty M (by norm_num) _ ⟨t1, c⟩
        · exact ex_lg M (by norm_num) _ ⟨t1, c⟩)
    (by
      intro a ha b hb hab
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
      have := congrArg M.tau hab
      rwa [tau_tau M ha.1.2, tau_tau M hb.1.2] at this)

lemma trail_ends (h3 : M.Faces3) :
    3 * M.cnt (M.Ty 3 0) + M.cnt (M.Ty 3 1) ≤ ∑ d, ind (M.TE d ∧ (M.Ty 3 0 d ∨ M.Ty 3 1 d)) := by
  have e : 3 * M.cnt (M.Ty 3 0) + M.cnt (M.Ty 3 1) =
      ∑ d, (3 * ind (M.Ty 3 0 d) / (M.fs d : ℚ) + 1 * ind (M.Ty 3 1 d) / (M.fs d : ℚ)) := by
    rw [sum_add_distrib, ← cnt_eq_sum, ← cnt_eq_sum, one_mul]
  rw [e]
  refine sum_le_of_faces M _ _ fun d => ?_
  rw [sum_add_distrib, sum_cnt_face M 3 d, sum_cnt_face M 1 d]
  have s : ∑ y ∈ orbitF M.succ d, (ind (M.TE y ∧ M.Ty 3 0 y) + ind (M.TE y ∧ M.Ty 3 1 y)) ≤
      ∑ y ∈ orbitF M.succ d, ind (M.TE y ∧ (M.Ty 3 0 y ∨ M.Ty 3 1 y)) :=
    sum_le_sum fun y _ => ind2_le _ _ _ (ex_ty M (by norm_num) _)
  rw [sum_add_distrib, sum_te_ty M (by norm_num) d, sum_te_ty M (by norm_num) d] at s
  refine le_trans ?_ s
  by_cases t0 : M.Ty 3 0 d
  · rw [ind_true t0, ind_false (fun t1 => ex_ty M (by norm_num) d ⟨t0, t1⟩), nI_fr0 M t0.2, t0.1]
    norm_num
  · rw [ind_false t0]
    by_cases t1 : M.Ty 3 1 d
    · have := nI_fr1 M t1.2 (by rw [t1.1]; norm_num)
      rw [t1.1] at this
      rw [ind_true t1, show M.nI d = 1 by omega]; norm_num
    · rw [ind_false t1]; norm_num

/-- **PRTT linear bound on `3`-plane filled maps**: `3X ≥ 7|E| − 25(n − 2)`. -/
theorem cross3 (he : M.Euler) (h3 : M.Faces3) (hl : M.Local 3) (hp : M.NoParX) :
    7 * M.nE - 25 * (M.nR - 2) ≤ 3 * M.nX := by
  have A := chg_sum M hl
  have B := chg_lower M h3
  have C := trail_inj M h3 hl hp
  have D := trail_ends M h3
  have E1 : ∑ d, ((-4) * ind (M.Ty 3 0 d) / (M.fs d : ℚ) + (-2) * ind (M.Ty 3 1 d) / (M.fs d : ℚ) +
      2 * ind (M.Inner d ∧ M.Oth d)) =
      -4 * M.cnt (M.Ty 3 0) - 2 * M.cnt (M.Ty 3 1) + 2 * ∑ d, ind (M.Inner d ∧ M.Oth d) := by
    rw [sum_add_distrib, sum_add_distrib, ← cnt_eq_sum, ← cnt_eq_sum, ← mul_sum]; ring
  have W : (Fintype.card M.W : ℚ) = M.nR + M.nX := by
    unfold nR nX
    have := card_filter_add_card_filter_not (s := (univ : Finset M.W)) M.real
    rw [card_univ] at this; exact_mod_cast this.symm
  have Dc : (Fintype.card M.D : ℚ) = 2 * M.nE + 4 * M.nX := by
    rw [← card_real_darts' M hl, ← card_dummy_darts M hl]
    have := card_filter_add_card_filter_not (s := (univ : Finset M.D))
      (fun d => M.real (M.tail d))
    rw [card_univ] at this; exact_mod_cast this.symm
  have Eu : (4 : ℚ) ≤ 2 * (Fintype.card M.W : ℚ) - Fintype.card M.D + 2 * M.nfaces := by
    unfold Euler at he; exact_mod_cast he
  have := cnt_nonneg M (M.Ty 3 0)
  linarith

end OMA.AlbertsonFoundations.Maps.PMap

#print axioms OMA.AlbertsonFoundations.Maps.PMap.cross3
