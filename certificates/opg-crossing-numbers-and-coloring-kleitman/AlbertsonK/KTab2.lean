/-
# Finite facts about Woodall's antidistance `Dt` on the 24 rotations (by `decide +kernel`)
-/
import AlbertsonK.KTab

namespace AlbertsonK.KTab

set_option maxRecDepth 100000

def F24 : List (Fin 24) := List.finRange 24

theorem Dt_self_b : (F24.all fun r => Dt r r == 4) = true := by decide +kernel
theorem Dt_self (r : Fin 24) : Dt r r = 4 := by
  have := Dt_self_b; simp only [F24, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq] at this; exact this r

theorem Dt_symm_b : (F24.all fun r => F24.all fun s => Dt r s == Dt s r) = true := by decide +kernel
theorem Dt_symm (r s : Fin 24) : Dt r s = Dt s r := by
  have := Dt_symm_b; simp only [F24, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq] at this; exact this r s

theorem Dt_par_b : (F24.all fun r => F24.all fun s =>
    (Dt r s % 2 == if sg r == sg s then 0 else 1)) = true := by decide +kernel
theorem Dt_par (r s : Fin 24) : Dt r s % 2 = if sg r = sg s then 0 else 1 := by
  have := Dt_par_b; simp only [F24, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq] at this; simpa using this r s

/-- Antipodal pairs: every third rotation pays at least 4. -/
theorem Dt_anti_b : (F24.all fun r => F24.all fun s => !(Dt r s == 0) ||
    F24.all fun w => decide (4 ≤ Dt r w + Dt s w)) = true := by decide +kernel
theorem Dt_anti (r s w : Fin 24) (h : Dt r s = 0) : 4 ≤ Dt r w + Dt s w := by
  have := Dt_anti_b; simp only [F24, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq] at this
  rcases this r s with h' | h'
  · exact absurd h h'
  · exact h' w

/-- Rotations at antidistance 1 from `ρ`. -/
def N1 (ρ : Fin 24) : List (Fin 24) := F24.filter (fun r => Dt ρ r == 1)

theorem mem_N1 {ρ r : Fin 24} (h : Dt ρ r = 1) : r ∈ N1 ρ := by
  simp [N1, F24, h]

theorem N1_len_b : (F24.all fun ρ => (N1 ρ).length == 5) = true := by decide +kernel
theorem N1_len (ρ : Fin 24) : (N1 ρ).length = 5 := by
  have := N1_len_b; simp only [F24, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq] at this; exact this ρ

theorem N1_nodup (ρ : Fin 24) : (N1 ρ).Nodup := (List.nodup_finRange 24).filter _

/-- Case k = 2: three "full" rotations pairwise at even antidistance ≤ 2, two rotations at
antidistance 1 from all three, themselves at even antidistance ≤ 2: impossible. -/
theorem k2_b : (F24.all fun ρ1 => F24.all fun ρ2 => !(decide (Dt ρ1 ρ2 ≤ 2) && Dt ρ1 ρ2 % 2 == 0) ||
    (N1 ρ1).all fun a => (N1 ρ1).all fun b => (N1 ρ1).all fun c =>
      !(Dt ρ2 a == 1 && Dt ρ2 b == 1 && Dt ρ2 c == 1 &&
        (decide (Dt a b ≤ 2) && Dt a b % 2 == 0) && (decide (Dt a c ≤ 2) && Dt a c % 2 == 0) &&
        (decide (Dt b c ≤ 2) && Dt b c % 2 == 0))) = true := by decide +kernel

theorem k2 (ρ1 ρ2 a b c : Fin 24) (h12 : Dt ρ1 ρ2 ≤ 2) (h12' : Dt ρ1 ρ2 % 2 = 0)
    (h1a : Dt ρ1 a = 1) (h1b : Dt ρ1 b = 1) (h1c : Dt ρ1 c = 1)
    (h2a : Dt ρ2 a = 1) (h2b : Dt ρ2 b = 1) (h2c : Dt ρ2 c = 1)
    (hab : Dt a b ≤ 2) (hab' : Dt a b % 2 = 0) (hac : Dt a c ≤ 2) (hac' : Dt a c % 2 = 0)
    (hbc : Dt b c ≤ 2) (hbc' : Dt b c % 2 = 0) : False := by
  have := k2_b
  simp only [F24, List.all_eq_true, List.mem_finRange, true_implies] at this
  have h := this ρ1 ρ2
  simp only [h12, h12', decide_true, beq_self_eq_true, Bool.and_self, Bool.not_true,
    Bool.false_or, List.all_eq_true] at h
  have h' := h a (mem_N1 h1a) b (mem_N1 h1b) c (mem_N1 h1c)
  simp [h2a, h2b, h2c, hab, hab', hac, hac', hbc, hbc'] at h'

end AlbertsonK.KTab
