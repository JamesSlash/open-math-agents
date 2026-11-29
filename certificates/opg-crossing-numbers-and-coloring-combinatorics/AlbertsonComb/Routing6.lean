/-
# Near range VI: route counts (Sadhu, Lemmas 4.1/4.3; inputs of Lemma 4.4)

* `ntriv_count`: `4 τ ≤ c(c+1)` (τ = number of nontrivial routes = missing branch pairs);
* passages through a non-branch vertex `x`: `≤ c + 1`, and in total `≤ 2τ`;
* passages through a routing singleton `p`: `2 f_p ≤ c` (a colour class of `J` is a matching
  in `W`), and in total `≤ τ`.
-/
import AlbertsonComb.Routing5

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace AlbertsonComb

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : ℕ}

section
variable (h : IsCritical G r) (pv : Fin (3 * qmax (G := G) / 2) → V)

lemma pairs_filter_eq : (pairs (br h)).filter (· ∉ G.edgeSet) = Mset h := by
  ext e; simp only [pairs, Mset, mem_filter]; tauto

lemma sum_sq_le (s : Finset Gᶜ.ConnectedComponent) (f : Gᶜ.ConnectedComponent → ℕ) :
    ∑ i ∈ s, f i * (f i + 1) ≤ (∑ i ∈ s, f i) * (∑ i ∈ s, f i + 1) := by
  have h1 : ∑ i ∈ s, f i * f i ≤ (∑ i ∈ s, f i) * (∑ i ∈ s, f i) := by
    rw [sum_mul_sum]
    exact sum_le_sum fun i hi => single_le_sum (f := fun j => f i * f j) (fun _ _ => Nat.zero_le _) hi
  have h2 : ∑ i ∈ s, f i * (f i + 1) = ∑ i ∈ s, f i * f i + ∑ i ∈ s, f i := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [h2]; nlinarith

/-- `4τ ≤ c(c+1)` (Sadhu, Lemma 4.1). -/
theorem ntriv_count : 4 * #(Mset h) ≤ (Fintype.card V - r) * (Fintype.card V - r + 1) := by
  let O := ((br h) ×ˢ (br h)).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2)
  have hO2 : #O = 2 * #(Mset h) := by
    rw [card_eq_sum_card_fiberwise (f := fun p => s(p.1, p.2)) (t := Mset h) (fun p hp => by
      have hp' := mem_filter.mp hp
      have hp1 := mem_product.mp hp'.1
      exact (mem_Mset_mk h).mpr ⟨hp1.1, hp1.2, hp'.2.1, hp'.2.2⟩)]
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun e he => ?_
    obtain ⟨a, b, rfl⟩ := Shannon.exists_mk e
    obtain ⟨ha, hb, hab, hn⟩ := (mem_Mset_mk h).mp he
    have : O.filter (fun p => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [O, mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨-, hxy⟩; exact Sym2.eq_iff.mp hxy
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨⟨ha, hb⟩, hab, hn⟩, rfl⟩
        · exact ⟨⟨⟨hb, ha⟩, Ne.symm hab, fun e => hn e.symm⟩, Sym2.eq_swap⟩
    rw [this, card_pair (by simp [hab])]
  have hOs : #O = ∑ i, om G (Ub h i) := by
    rw [card_eq_sum_card_fiberwise (f := fun p => cmp G p.1) (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun i _ => ?_
    unfold om; congr 1
    ext ⟨x, y⟩
    simp only [O, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨hx, hy⟩, hxy, hn⟩, rfl⟩
      have hc := cmp_eq_of_not_adj hxy hn
      rw [mem_br] at hx hy
      exact ⟨⟨hx, by rw [hc]; exact hy⟩, hxy, hn⟩
    · rintro ⟨⟨hx, hy⟩, hxy, hn⟩
      have hcx := cmp_of_mem_Ub h hx
      have hcy := cmp_of_mem_Ub h hy
      refine ⟨⟨⟨(mem_br h).mpr (hcx ▸ hx), (mem_br h).mpr (hcy ▸ hy)⟩, hxy, hn⟩, hcx⟩
  have hsum : 2 * ∑ i, om G (Ub h i) ≤ ∑ i, cs G i * (cs G i + 1) := by
    rw [mul_sum]; exact sum_le_sum fun i _ => om_Ub h i
  have := sum_sq_le univ (cs G)
  rw [sum_cs h] at this
  omega

variable (hP : ∀ i, pv i ∈ Sg (G := G))

include hP in
/-- Internal vertices of a route, by cases. -/
lemma inner_route {e : Sym2 V} (he : e ∈ pairs (br h)) {x : V}
    (hx : x ∈ inner (route h pv e)) :
    e ∈ Mset h ∧ ((x ∉ br h ∧ ∃ a b, e = s(a, b) ∧ F h a b = x) ∨
      ∃ hJ : e ∈ Mset h ∧ ¬ (endsJ h e).IsDiag, x = pv (col h ⟨e, hJ⟩)) := by
  obtain ⟨ha, hb, hab⟩ := out_mem h he
  set a := (Quot.out e).1
  set b := (Quot.out e).2
  have hab' : e = s(a, b) := out_eq e
  obtain ⟨i1, i2, i3⟩ := R_inner h pv ha hb hab
  have hx' : x ∈ inner (R h pv a b) := hx
  by_cases hadj : G.Adj a b
  · rw [i1 hadj] at hx'; simp at hx'
  have hf := nadj_facts h ha hb hab hadj
  have hM : e ∈ Mset h := hab' ▸ hf.1
  refine ⟨hM, ?_⟩
  by_cases hF : F h a b = F h b a
  · rw [i2 hadj hF, List.mem_singleton] at hx'
    exact Or.inl ⟨hx' ▸ hf.2.2.2.1, a, b, hab', hx'.symm⟩
  · rw [i3 hadj hF] at hx'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl | rfl
    · exact Or.inl ⟨hf.2.2.2.1, a, b, hab', rfl⟩
    · right
      obtain ⟨hJ, hcv⟩ := colv_facts h pv hP ha hb hab hadj hF
      have key : ∀ e' (he' : s(a, b) = e') (hJ' : e' ∈ Mset h ∧ ¬ (endsJ h e').IsDiag),
          colv h pv s(a, b) = pv (col h ⟨e', hJ'⟩) := by
        intro e' he' hJ'; subst he'; exact hcv
      have hJe : e ∈ Mset h ∧ ¬ (endsJ h e).IsDiag := hab' ▸ hJ
      exact ⟨hJe, key e hab'.symm hJe⟩
    · exact Or.inl ⟨hf.2.2.2.2.1, b, a, hab'.trans Sym2.eq_swap, rfl⟩

include hP in
lemma inner_trivial {e : Sym2 V} (he : e ∈ pairs (br h)) (hE : e ∈ G.edgeSet) {x : V} :
    x ∉ inner (route h pv e) := fun hx =>
  ((mem_filter.mp (inner_route h pv hP he hx).1).2.2) hE

include hP in
/-- Passages through a non-branch vertex. -/
theorem pass_W {x : V} (hx : x ∉ br h) :
    #((pairs (br h)).filter (fun e => x ∈ inner (route h pv e))) ≤ Fintype.card V - r + 1 := by
  calc _ ≤ #((Mset h).filter (fun e => ∃ a b, e = s(a, b) ∧ F h a b = x)) := by
        refine card_le_card fun e he => ?_
        obtain ⟨hep, hxe⟩ := mem_filter.mp he
        obtain ⟨hM, hcase⟩ := inner_route h pv hP hep hxe
        rcases hcase with ⟨-, hw⟩ | ⟨hJ, rfl⟩
        · exact mem_filter.mpr ⟨hM, hw⟩
        · exact absurd (Sg_sub h (hP _)) hx
    _ ≤ kf G (cmp G x) := card_pass_le h x
    _ ≤ cs G (cmp G x) + 1 := (ns_facts h (by have := part_ge_two_of_W h hx; omega)).2.1
    _ ≤ Fintype.card V - r + 1 := by
        rw [← sum_cs h]; have := single_le_sum (f := cs G) (fun _ _ => Nat.zero_le _)
          (mem_univ (cmp G x)); omega

lemma sum_comm_card {α β : Type*} (s : Finset α) (t : Finset β) (P : α → β → Prop) :
    ∑ x ∈ s, #(t.filter (fun e => P x e)) = ∑ e ∈ t, #(s.filter (fun x => P x e)) := by
  simp only [card_filter]; exact sum_comm

include hP in
theorem sum_W : ∑ x ∈ (br h)ᶜ, #((pairs (br h)).filter (fun e => x ∈ inner (route h pv e))) ≤
    2 * #((pairs (br h)).filter (· ∉ G.edgeSet)) := by
  have hc : ∑ x ∈ (br h)ᶜ, #((pairs (br h)).filter (fun e => x ∈ inner (route h pv e))) =
      ∑ e ∈ pairs (br h), #((br h)ᶜ.filter (fun x => x ∈ inner (route h pv e))) := by
    simp only [card_filter]; exact sum_comm
  rw [hc, mul_comm, ← smul_eq_mul, ← sum_const, sum_filter]
  refine sum_le_sum fun e he => ?_
  split_ifs with hE
  · have : (br h)ᶜ.filter (fun x => x ∈ inner (route h pv e)) = ∅ :=
      filter_eq_empty_iff.mpr fun x _ => inner_trivial h pv hP he hE
    rw [this, card_empty]
  · calc #((br h)ᶜ.filter (fun x => x ∈ inner (route h pv e)))
        ≤ #(({F h (Quot.out e).1 (Quot.out e).2, F h (Quot.out e).2 (Quot.out e).1} : Finset V)) := by
          refine card_le_card fun x hx => ?_
          obtain ⟨hxW, hxi⟩ := mem_filter.mp hx
          obtain ⟨-, hcase⟩ := inner_route h pv hP he hxi
          rcases hcase with ⟨-, a, b, hab, rfl⟩ | ⟨hJ, rfl⟩
          · rw [out_eq e] at hab
            rcases Sym2.eq_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [← h1, ← h2]; simp
            · rw [← h1, ← h2]; simp
          · exact absurd (Sg_sub h (hP _)) (mem_compl.mp hxW)
      _ ≤ 2 := card_le_two

include hP in
lemma inner_P {e : Sym2 V} (he : e ∈ pairs (br h)) {p : V} (hp : p ∈ br h)
    (hpi : p ∈ inner (route h pv e)) :
    ∃ hJ : e ∈ Mset h ∧ ¬ (endsJ h e).IsDiag, p = pv (col h ⟨e, hJ⟩) := by
  obtain ⟨-, hcase⟩ := inner_route h pv hP he hpi
  rcases hcase with ⟨hpW, -⟩ | hJ
  · exact absurd hp hpW
  · exact hJ

variable (hinj : Function.Injective pv)

include hP hinj in
/-- Passages through a routing singleton: a colour class of `J` is a matching on `W`. -/
theorem pass_P {p : V} (hp : p ∈ br h) :
    2 * #((pairs (br h)).filter (fun e => p ∈ inner (route h pv e))) ≤ Fintype.card V - r := by
  let T := (univ : Finset (JE h)).filter (fun J => pv (col h J) = p)
  have h1 : #((pairs (br h)).filter (fun e => p ∈ inner (route h pv e))) ≤ #T := by
    calc _ ≤ #(T.map (Function.Embedding.subtype _)) := by
          refine card_le_card fun e he => ?_
          obtain ⟨hep, hpi⟩ := mem_filter.mp he
          obtain ⟨hJ, hpJ⟩ := inner_P h pv hP hep hp hpi
          exact mem_map.mpr ⟨⟨e, hJ⟩, mem_filter.mpr ⟨mem_univ _, hpJ.symm⟩, rfl⟩
      _ = #T := card_map _
  have hdisj : (T : Set (JE h)).PairwiseDisjoint (fun J => (endsJ h J.1).toFinset) := by
    intro J1 hJ1 J2 hJ2 hne
    rw [Function.onFun, disjoint_left]
    intro x hx1 hx2
    rw [Sym2.mem_toFinset] at hx1 hx2
    have c1 := (mem_filter.mp (mem_coe.mp hJ1)).2
    have c2 := (mem_filter.mp (mem_coe.mp hJ2)).2
    exact col_prop h J1 (mem_univ _) J2 (mem_univ _) hne x hx1 hx2 (hinj (c1.trans c2.symm))
  have h2 : 2 * #T ≤ #(br h)ᶜ := by
    calc 2 * #T = ∑ J ∈ T, #((endsJ h J.1).toFinset) := by
          rw [mul_comm, ← smul_eq_mul, ← sum_const]
          exact sum_congr rfl fun J _ => (Sym2.card_toFinset_of_not_isDiag _ J.2.2).symm
      _ = #(T.biUnion (fun J => (endsJ h J.1).toFinset)) := (card_biUnion hdisj).symm
      _ ≤ #(br h)ᶜ := card_le_card fun x hx => by
          obtain ⟨J, -, hxJ⟩ := mem_biUnion.mp hx
          exact mem_compl.mpr (endsJ_notMem h J.2.1 (Sym2.mem_toFinset.mp hxJ))
  rw [card_W h] at h2; omega

include hP in
theorem sum_P (Ps : Finset V) (hPs : Ps ⊆ br h) :
    ∑ p ∈ Ps, #((pairs (br h)).filter (fun e => p ∈ inner (route h pv e))) ≤
      #((pairs (br h)).filter (· ∉ G.edgeSet)) := by
  have hc : ∑ p ∈ Ps, #((pairs (br h)).filter (fun e => p ∈ inner (route h pv e))) =
      ∑ e ∈ pairs (br h), #(Ps.filter (fun p => p ∈ inner (route h pv e))) := by
    simp only [card_filter]; exact sum_comm
  rw [hc, card_eq_sum_ones, sum_filter]
  refine sum_le_sum fun e he => ?_
  split_ifs with hE
  · have : Ps.filter (fun p => p ∈ inner (route h pv e)) = ∅ :=
      filter_eq_empty_iff.mpr fun x _ => inner_trivial h pv hP he hE
    rw [this, card_empty]
  · refine card_le_one.mpr fun p1 hp1 p2 hp2 => ?_
    obtain ⟨hJ1, e1⟩ := inner_P h pv hP he (hPs (mem_filter.mp hp1).1) (mem_filter.mp hp1).2
    obtain ⟨hJ2, e2⟩ := inner_P h pv hP he (hPs (mem_filter.mp hp2).1) (mem_filter.mp hp2).2
    rw [e1, e2]

end

end AlbertsonComb
