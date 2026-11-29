/-
# Near range IV: the routes (Sadhu, Lemma 4.3)

For branch vertices `u ≠ v`: the original edge if adjacent; otherwise `u - x - v` when the two
entrance vertices coincide (`x = F u v = F v u`), else `u - x - p - y - v` with `p` the routing
singleton named by the Shannon colour of the auxiliary edge `xy`.
-/
import AlbertsonComb.Routing3

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace AlbertsonComb

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : ℕ}

/-- Consecutive edges of a vertex list. -/
def ledges : List V → List (Sym2 V)
  | a :: b :: l => s(a, b) :: ledges (b :: l)
  | _ => []

/-- Internal vertices of a vertex list. -/
def inner (l : List V) : List V := l.tail.dropLast

section
variable (h : IsCritical G r) (pv : Fin (3 * qmax (G := G) / 2) → V)

/-- The routing singleton assigned to a missing pair. -/
def colv (e : Sym2 V) : V :=
  if hJ : e ∈ Mset h ∧ ¬ (endsJ h e).IsDiag then pv (col h ⟨e, hJ⟩) else (Quot.out e).1

/-- The route between two branch vertices. -/
def R (u v : V) : List V :=
  if G.Adj u v then [u, v]
  else if F h u v = F h v u then [u, F h u v, v]
  else [u, F h u v, colv h pv s(u, v), F h v u, v]

/-- Routes indexed by unordered pairs. -/
def route (e : Sym2 V) : List V := R h pv (Quot.out e).1 (Quot.out e).2

lemma out_eq (e : Sym2 V) : e = s((Quot.out e).1, (Quot.out e).2) := (Quot.out_eq e).symm

/-- Pairs of distinct branch vertices. -/
def pairs (br : Finset V) : Finset (Sym2 V) := (br.sym2).filter (fun e => ¬ e.IsDiag)

lemma mem_pairs_mk {br : Finset V} {u v : V} : s(u, v) ∈ pairs br ↔ u ∈ br ∧ v ∈ br ∧ u ≠ v := by
  simp [pairs, and_assoc]

variable (hP : ∀ i, pv i ∈ Sg (G := G)) (hinj : Function.Injective pv)

section pair
variable {a b : V} (ha : a ∈ br h) (hb : b ∈ br h) (hab : a ≠ b)
include ha hb hab

lemma nadj_facts (hn : ¬ G.Adj a b) :
    s(a, b) ∈ Mset h ∧ b ∈ A h a ∧ a ∈ A h b ∧ F h a b ∉ br h ∧ F h b a ∉ br h ∧
      G.Adj a (F h a b) ∧ G.Adj b (F h b a) ∧ cmp G (F h a b) = cmp G a ∧
      cmp G (F h b a) = cmp G a := by
  have hM : s(a, b) ∈ Mset h := (mem_Mset_mk h).mpr ⟨ha, hb, hab, hn⟩
  have hM' : s(b, a) ∈ Mset h := by rw [Sym2.eq_swap]; exact hM
  have hbA := A_of_M h hM
  have haA := A_of_M h hM'
  have p1 := F_props h ha hbA
  have p2 := F_props h hb haA
  have hc := cmp_eq_of_not_adj hab hn
  exact ⟨hM, hbA, haA, p1.1, p2.1, p1.2.2, p2.2.2, p1.2.1, p2.2.1.trans hc.symm⟩

include hP in
lemma colv_facts (hn : ¬ G.Adj a b) (hF : F h a b ≠ F h b a) :
    ∃ hJ : s(a, b) ∈ Mset h ∧ ¬ (endsJ h s(a, b)).IsDiag,
      colv h pv s(a, b) = pv (col h ⟨_, hJ⟩) := by
  have hJ : s(a, b) ∈ Mset h ∧ ¬ (endsJ h s(a, b)).IsDiag :=
    ⟨(nadj_facts h ha hb hab hn).1, by rw [endsJ_mk, Sym2.mk_isDiag_iff]; exact hF⟩
  exact ⟨hJ, dif_pos hJ⟩

/-- A vertex of a singleton factor is adjacent to every other vertex. -/
lemma adj_of_Sg {p w : V} (hp : p ∈ Sg (G := G)) (hw : w ≠ p) : G.Adj p w := by
  clear ha hb hab
  by_contra hn
  exact hw (singleton_eq (mem_filter.mp hp).2 (cmp_eq_of_not_adj (Ne.symm hw) hn).symm)

/-- A branch vertex with a non-neighbour in its branch set is not in a singleton factor. -/
lemma not_Sg_of_nadj (hn : ¬ G.Adj a b) : a ∉ Sg (G := G) ∧ b ∉ Sg (G := G) := by
  have hc := cmp_eq_of_not_adj hab hn
  constructor
  · intro hS; exact hab (singleton_eq (mem_filter.mp hS).2 hc.symm).symm
  · intro hS; exact hab (singleton_eq (mem_filter.mp hS).2 hc)

include hP in
lemma R_chain : (R h pv a b).IsChain G.Adj := by
  unfold R
  split_ifs with hadj hF
  · simpa using hadj
  · obtain ⟨-, -, -, -, -, h1, h2, -⟩ := nadj_facts h ha hb hab hadj
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨h1, hF ▸ h2.symm⟩
  · obtain ⟨-, -, -, hx, hy, h1, h2, -⟩ := nadj_facts h ha hb hab hadj
    obtain ⟨hJ, hcv⟩ := colv_facts h pv hP ha hb hab hadj hF
    have hp : colv h pv s(a, b) ∈ Sg (G := G) := hcv ▸ hP _
    have hpbr := Sg_sub h hp
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    refine ⟨h1, (adj_of_Sg h ha hb hab hp (fun e => hx (by rw [e]; exact hpbr))).symm,
      adj_of_Sg h ha hb hab hp (fun e => hy (by rw [e]; exact hpbr)), h2.symm⟩

lemma R_ends : (R h pv a b).head? = some a ∧ (R h pv a b).getLast? = some b := by
  unfold R; split_ifs <;> simp

include hP in
lemma R_nodup : (R h pv a b).Nodup := by
  unfold R
  split_ifs with hadj hF
  · simp [hab]
  · obtain ⟨-, -, -, hx, -, -⟩ := nadj_facts h ha hb hab hadj
    have f1 : a ≠ F h a b := fun e => hx (by rw [← e]; exact ha)
    have f2 : F h a b ≠ b := fun e => hx (by rw [e]; exact hb)
    simp [f1, f2, hab]
  · obtain ⟨-, -, -, hx, hy, -⟩ := nadj_facts h ha hb hab hadj
    obtain ⟨hJ, hcv⟩ := colv_facts h pv hP ha hb hab hadj hF
    have hp : colv h pv s(a, b) ∈ Sg (G := G) := hcv ▸ hP _
    have hpbr := Sg_sub h hp
    obtain ⟨naS, nbS⟩ := not_Sg_of_nadj h ha hb hab hadj
    have f1 : a ≠ F h a b := fun e => hx (by rw [← e]; exact ha)
    have f2 : F h a b ≠ b := fun e => hx (by rw [e]; exact hb)
    have f3 : a ≠ F h b a := fun e => hy (by rw [← e]; exact ha)
    have f4 : F h b a ≠ b := fun e => hy (by rw [e]; exact hb)
    have f5 : a ≠ colv h pv s(a, b) := fun e => naS (by rw [e]; exact hp)
    have f6 : colv h pv s(a, b) ≠ b := fun e => nbS (by rw [← e]; exact hp)
    have f7 : F h a b ≠ colv h pv s(a, b) := fun e => hx (by rw [e]; exact hpbr)
    have f8 : colv h pv s(a, b) ≠ F h b a := fun e => hy (by rw [← e]; exact hpbr)
    simp [f1, f2, f3, f4, f5, f6, f7, f8, hF, hab]

lemma R_inner :
    (G.Adj a b → inner (R h pv a b) = []) ∧
    (¬ G.Adj a b → F h a b = F h b a → inner (R h pv a b) = [F h a b]) ∧
    (¬ G.Adj a b → F h a b ≠ F h b a →
      inner (R h pv a b) = [F h a b, colv h pv s(a, b), F h b a]) := by
  refine ⟨fun hadj => ?_, fun hadj hF => ?_, fun hadj hF => ?_⟩
  · unfold R; simp [hadj, inner]
  · unfold R; simp [hadj, hF, inner]
  · unfold R; simp [hadj, hF, inner]

include hP in
/-- Classification of route edges. -/
lemma R_edge_class {s : Sym2 V} (hs : s ∈ ledges (R h pv a b)) :
    (s(a, b) ∈ G.edgeSet ∧ s = s(a, b)) ∨
    (∃ a' b', s(a', b') = s(a, b) ∧ a' ∈ br h ∧ b' ∈ A h a' ∧ s = s(a', F h a' b')) ∨
    (∃ hJ : s(a, b) ∈ Mset h ∧ ¬ (endsJ h s(a, b)).IsDiag, ∃ x ∈ endsJ h s(a, b),
      s = s(x, pv (col h ⟨_, hJ⟩))) := by
  unfold R at hs
  split_ifs at hs with hadj hF
  · simp only [ledges, List.mem_cons, List.not_mem_nil, or_false] at hs
    exact Or.inl ⟨hadj, hs⟩
  · obtain ⟨-, hbA, haA, -⟩ := nadj_facts h ha hb hab hadj
    simp only [ledges, List.mem_cons, List.not_mem_nil, or_false] at hs
    right; left
    rcases hs with rfl | rfl
    · exact ⟨a, b, rfl, ha, hbA, rfl⟩
    · exact ⟨b, a, Sym2.eq_swap, hb, haA, by rw [hF, Sym2.eq_swap]⟩
  · obtain ⟨-, hbA, haA, -⟩ := nadj_facts h ha hb hab hadj
    obtain ⟨hJ, hcv⟩ := colv_facts h pv hP ha hb hab hadj hF
    simp only [ledges, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨a, b, rfl, ha, hbA, rfl⟩)
    · refine Or.inr (Or.inr ⟨hJ, F h a b, by rw [endsJ_mk]; exact Sym2.mem_mk_left _ _, ?_⟩)
      rw [hcv]
    · refine Or.inr (Or.inr ⟨hJ, F h b a, by rw [endsJ_mk]; exact Sym2.mem_mk_right _ _, ?_⟩)
      rw [hcv, Sym2.eq_swap]
    · exact Or.inr (Or.inl ⟨b, a, Sym2.eq_swap, hb, haA, Sym2.eq_swap⟩)

end pair

end

end AlbertsonComb
