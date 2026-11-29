/-
# Near range III: entrance maps, the auxiliary multigraph `J`, Shannon colouring, the pool

(Sadhu, proof of Lemma 4.3, after Fox–Pach–Suk, SoCG 2025, §2.)
-/
import AlbertsonComb.Routing2

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace AlbertsonComb

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : ℕ}

section
variable (h : IsCritical G r)

/-- The private entrance map of a branch vertex. -/
def F (u : V) : V → V :=
  if hu : u ∈ br h then (exists_inj _ _ (card_A_le_N h hu)).choose else id

lemma F_mem {u a : V} (hu : u ∈ br h) (ha : a ∈ A h u) : F h u a ∈ N h u := by
  unfold F; rw [dif_pos hu]; exact (exists_inj _ _ (card_A_le_N h hu)).choose_spec.1 a ha

lemma F_inj {u : V} (hu : u ∈ br h) : Set.InjOn (F h u) (A h u) := by
  unfold F; rw [dif_pos hu]; exact (exists_inj _ _ (card_A_le_N h hu)).choose_spec.2

lemma F_props {u a : V} (hu : u ∈ br h) (ha : a ∈ A h u) :
    F h u a ∉ br h ∧ cmp G (F h u a) = cmp G u ∧ G.Adj u (F h u a) := by
  have hm := F_mem h hu ha
  simp only [N, mem_filter, mem_sdiff] at hm
  obtain ⟨⟨hp, hU⟩, hadj⟩ := hm
  have hc : cmp G (F h u a) = cmp G u := mem_partF.mp hp
  refine ⟨fun hb => hU ?_, hc, hadj⟩
  rw [mem_br, hc] at hb; exact hb

/-- Missing branch pairs. -/
def Mset : Finset (Sym2 V) := ((br h).sym2).filter (fun e => ¬ e.IsDiag ∧ e ∉ G.edgeSet)

lemma mem_Mset_mk {u v : V} :
    s(u, v) ∈ Mset h ↔ u ∈ br h ∧ v ∈ br h ∧ u ≠ v ∧ ¬ G.Adj u v := by
  simp [Mset, and_assoc]

lemma A_of_M {u v : V} (hM : s(u, v) ∈ Mset h) : v ∈ A h u := by
  obtain ⟨hu, hv, hne, hn⟩ := (mem_Mset_mk h).mp hM
  have hc := cmp_eq_of_not_adj hne hn
  simp only [A, mem_filter]
  refine ⟨?_, Ne.symm hne, hn⟩
  rw [mem_br] at hv; rwa [hc]

lemma card_pass_le (x : V) :
    #((Mset h).filter (fun e => ∃ a b, e = s(a, b) ∧ F h a b = x)) ≤ kf G (cmp G x) := by
  let o : Sym2 V → V := fun e =>
    if he : ∃ a b, e = s(a, b) ∧ F h a b = x then he.choose else x
  have ho : ∀ e ∈ (Mset h).filter (fun e => ∃ a b, e = s(a, b) ∧ F h a b = x),
      ∃ b, e = s(o e, b) ∧ F h (o e) b = x ∧ o e ∈ br h ∧ b ∈ A h (o e) := by
    intro e he
    obtain ⟨heM, hex⟩ := mem_filter.mp he
    obtain ⟨b, hab, hF⟩ := hex.choose_spec
    have hoe : o e = hex.choose := dif_pos hex
    rw [hoe]
    refine ⟨b, hab, hF, ((mem_Mset_mk h).mp (hab ▸ heM)).1, A_of_M h (hab ▸ heM)⟩
  rw [← card_Ub h]
  refine card_le_card_of_injOn o (fun e he => ?_) (fun e1 he1 e2 he2 heq => ?_)
  · obtain ⟨b, -, hF, hob, hbA⟩ := ho e he
    have := (F_props h hob hbA).2.1
    rw [hF] at this
    rw [this]; exact mem_coe.mpr ((mem_br h).mp hob)
  · obtain ⟨b1, h1, hF1, hob1, hbA1⟩ := ho e1 he1
    obtain ⟨b2, h2, hF2, -, hbA2⟩ := ho e2 he2
    rw [heq] at h1 hF1 hbA1
    have := F_inj h (heq ▸ hob1) hbA1 hbA2 (hF1.trans hF2.symm)
    rw [this] at h1; exact h1.trans h2.symm

/-- Endpoints of the auxiliary edge of a missing pair. -/
def endsJ : Sym2 V → Sym2 V := Sym2.lift ⟨fun u v => s(F h u v, F h v u), fun _ _ => Sym2.eq_swap⟩

lemma endsJ_mk (u v : V) : endsJ h s(u, v) = s(F h u v, F h v u) := rfl

/-- Edges of the auxiliary multigraph `J`. -/
def JE := {e : Sym2 V // e ∈ Mset h ∧ ¬ (endsJ h e).IsDiag}

instance : Fintype (JE h) := Subtype.fintype _

/-- `q = max k_i`. -/
def qmax : ℕ := univ.sup (kf G)

lemma degJ_le (x : V) :
    #(univ.filter (fun e : JE h => x ∈ endsJ h e.1)) ≤ qmax (G := G) := by
  calc #(univ.filter (fun e : JE h => x ∈ endsJ h e.1))
      = #((univ.filter (fun e : JE h => x ∈ endsJ h e.1)).map (Function.Embedding.subtype _)) :=
        (card_map _).symm
    _ ≤ #((Mset h).filter (fun e => ∃ a b, e = s(a, b) ∧ F h a b = x)) := by
        refine card_le_card fun e he => ?_
        obtain ⟨e', he', rfl⟩ := mem_map.mp he
        replace he' : x ∈ endsJ h e'.1 := (mem_filter.mp he').2
        refine mem_filter.mpr ⟨e'.2.1, ?_⟩
        obtain ⟨a, b, hab⟩ := Shannon.exists_mk e'.1
        rw [hab, endsJ_mk, Sym2.mem_iff] at he'
        rcases he' with hx | hx
        · exact ⟨a, b, hab, hx.symm⟩
        · exact ⟨b, a, hab.trans Sym2.eq_swap, hx.symm⟩
    _ ≤ kf G (cmp G x) := card_pass_le h x
    _ ≤ qmax (G := G) := le_sup (mem_univ _)

lemma shannon_J : ∃ col : JE h → Fin (3 * qmax (G := G) / 2),
    Shannon.PropOn (fun e : JE h => endsJ h e.1) univ col :=
  Shannon.shannon (fun e => e.2.2) (fun v => by convert degJ_le h v)

/-- The Shannon colouring of `J`. -/
def col : JE h → Fin (3 * qmax (G := G) / 2) := (shannon_J h).choose

lemma col_prop : Shannon.PropOn (fun e : JE h => endsJ h e.1) univ (col h) :=
  (shannon_J h).choose_spec

/-! ## The pool inequality -/

/-- Vertices of singleton factors. -/
def Sg : Finset V := univ.filter (fun v => #(partF G (cmp G v)) = 1)

lemma Sg_sub : Sg (G := G) ⊆ br h := fun v hv => mem_br_of_single h (mem_filter.mp hv).2

lemma singleton_eq {v w : V} (hv : #(partF G (cmp G v)) = 1) (hw : cmp G w = cmp G v) :
    w = v := by
  obtain ⟨z, hz⟩ := card_eq_one.mp hv
  have h1 : v ∈ partF G (cmp G v) := mem_partF.mpr rfl
  have h2 : w ∈ partF G (cmp G v) := mem_partF.mpr hw
  rw [hz, mem_singleton] at h1 h2; rw [h1, h2]

include h in
lemma ns_facts {i : Gᶜ.ConnectedComponent} (hi : #(partF G i) ≠ 1) :
    3 ≤ kf G i ∧ kf G i ≤ cs G i + 1 ∧ 2 * kf G i ≤ 3 * cs G i := by
  obtain ⟨hk1, hg, h3⟩ := factor_facts h i
  have hpos : 0 < #(partF G i) := by
    induction i using SimpleGraph.ConnectedComponent.ind with
    | h _v => exact card_pos.mpr ⟨_v, mem_partF.mpr rfl⟩
  have := h3 (by omega)
  unfold cs; omega

include h in
lemma pool (hc : 1 ≤ Fintype.card V - r) :
    3 * qmax (G := G) / 2 + (r - (Fintype.card V - r + 1) - 3 * (Fintype.card V - r + 1) / 2) ≤
      #(Sg (G := G)) ∨ r < (Fintype.card V - r + 1) + 3 * (Fintype.card V - r + 1) / 2 := by
  set c := Fintype.card V - r with hcdef
  rcases lt_or_ge r ((c + 1) + 3 * (c + 1) / 2) with hlt | hge
  · exact Or.inr hlt
  left
  let ns := univ.filter (fun i : Gᶜ.ConnectedComponent => #(partF G i) ≠ 1)
  -- `#Sg = r - K`
  have hSg : #(Sg (G := G)) + ∑ i ∈ ns, kf G i = r := by
    have h1 := card_filter_add_card_filter_not (s := br h) (fun v => #(partF G (cmp G v)) = 1)
    have h2 : (br h).filter (fun v => #(partF G (cmp G v)) = 1) = Sg (G := G) := by
      ext v; simp only [mem_filter, Sg, mem_univ, true_and]
      exact ⟨fun hv => hv.2, fun hv => ⟨mem_br_of_single h hv, hv⟩⟩
    have h3 : #((br h).filter (fun v => ¬ #(partF G (cmp G v)) = 1)) = ∑ i ∈ ns, kf G i := by
      rw [card_eq_sum_card_fiberwise (f := cmp G) (t := ns) (fun v hv =>
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩)]
      refine sum_congr rfl fun i hi => ?_
      rw [← card_Ub h i, ← br_fiber h i]
      congr 1; ext v; simp only [mem_filter]
      constructor
      · rintro ⟨⟨hv, -⟩, hc⟩; exact ⟨hv, hc⟩
      · rintro ⟨hv, hc⟩; refine ⟨⟨hv, ?_⟩, hc⟩; rw [hc]; exact (mem_filter.mp hi).2
    rw [h2, h3, card_br] at h1; exact h1
  -- the maximal factor
  obtain ⟨v0⟩ := h.nonempty
  obtain ⟨j, -, hj⟩ := exists_max_image (univ : Finset Gᶜ.ConnectedComponent) (kf G)
    ⟨cmp G v0, mem_univ _⟩
  have hq : qmax (G := G) = kf G j := le_antisymm (Finset.sup_le fun i _ => hj i (mem_univ _))
    (le_sup (mem_univ _))
  -- some factor is non-singleton
  have hsum := sum_cs h
  obtain ⟨i0, hi0⟩ : ∃ i, 1 ≤ cs G i := by
    by_contra hno; push Not at hno
    have : ∑ i, cs G i = 0 := sum_eq_zero fun i _ => by have := hno i; omega
    omega
  have hi0ns : #(partF G i0) ≠ 1 := by
    intro h1; unfold cs at hi0; have := (factor_facts h i0).1; omega
  have hjns : #(partF G j) ≠ 1 := by
    intro h1
    have := (ns_facts h hi0ns).1; have := hj i0 (mem_univ _)
    have := kf_le_part h j; omega
  have hjmem : j ∈ ns := by simp [ns, hjns]
  -- `2K + 3q ≤ 5(c+1)`
  have hK : 2 * ∑ i ∈ ns, kf G i + 3 * kf G j ≤ 5 * (c + 1) := by
    have e1 := add_sum_erase ns (kf G) hjmem
    have e2 := add_sum_erase ns (cs G) hjmem
    have b1 : 2 * ∑ i ∈ ns.erase j, kf G i ≤ 3 * ∑ i ∈ ns.erase j, cs G i := by
      rw [mul_sum, mul_sum]
      exact sum_le_sum fun i hi => (ns_facts h (mem_filter.mp (mem_of_mem_erase hi)).2).2.2
    have b2 := (ns_facts h hjns).2.1
    have b3 : ∑ i ∈ ns, cs G i ≤ ∑ i, cs G i := sum_le_sum_of_subset (subset_univ _)
    omega
  rw [hq]; omega

end

end AlbertsonComb
