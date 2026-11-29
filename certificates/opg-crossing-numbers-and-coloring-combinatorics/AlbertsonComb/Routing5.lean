/-
# Near range V: edge-disjointness and the reserve (Sadhu, Lemma 4.3, last paragraph)
-/
import AlbertsonComb.Routing4

open Finset Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace AlbertsonComb

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : ℕ}

section
variable (h : IsCritical G r) (pv : Fin (3 * qmax (G := G) / 2) → V)

/-- The three classes of route edges: direct, entrance, middle. -/
def EClass (e s : Sym2 V) : Prop :=
  (e ∈ G.edgeSet ∧ s = e) ∨
  (∃ a' b', s(a', b') = e ∧ a' ∈ br h ∧ b' ∈ A h a' ∧ s = s(a', F h a' b')) ∨
  (∃ hJ : e ∈ Mset h ∧ ¬ (endsJ h e).IsDiag, ∃ x ∈ endsJ h e, s = s(x, pv (col h ⟨_, hJ⟩)))

variable (hP : ∀ i, pv i ∈ Sg (G := G)) (hinj : Function.Injective pv)

lemma out_mem {e : Sym2 V} (he : e ∈ pairs (br h)) :
    (Quot.out e).1 ∈ br h ∧ (Quot.out e).2 ∈ br h ∧ (Quot.out e).1 ≠ (Quot.out e).2 := by
  rw [out_eq e] at he; exact mem_pairs_mk.mp he

include hP in
lemma route_class {e : Sym2 V} (he : e ∈ pairs (br h)) {s : Sym2 V}
    (hs : s ∈ ledges (route h pv e)) : EClass h pv e s := by
  obtain ⟨ha, hb, hab⟩ := out_mem h he
  have key : ∀ e' : Sym2 V, s((Quot.out e).1, (Quot.out e).2) = e' → EClass h pv e' s := by
    intro e' he'; subst he'; exact R_edge_class h pv hP ha hb hab hs
  exact key e (out_eq e).symm

lemma mem_br_of_pairs {e : Sym2 V} (he : e ∈ pairs (br h)) {v : V} (hv : v ∈ e) : v ∈ br h :=
  Finset.mem_sym2_iff.mp (mem_filter.mp he).1 v hv

lemma endsJ_notMem {e : Sym2 V} (hM : e ∈ Mset h) {x : V} (hx : x ∈ endsJ h e) : x ∉ br h := by
  obtain ⟨a, b, rfl⟩ := Shannon.exists_mk e
  obtain ⟨ha, hb, -, -⟩ := (mem_Mset_mk h).mp hM
  have hM' : s(b, a) ∈ Mset h := by rw [Sym2.eq_swap]; exact hM
  rw [endsJ_mk, Sym2.mem_iff] at hx
  rcases hx with rfl | rfl
  · exact (F_props h ha (A_of_M h hM)).1
  · exact (F_props h hb (A_of_M h hM')).1

lemma not_Sg_of_A {a b : V} (hb : b ∈ A h a) : a ∉ Sg (G := G) := by
  intro hS
  simp only [A, mem_filter] at hb
  have hc : cmp G b = cmp G a := cmp_of_mem_Ub h hb.1
  exact hb.2.1 (singleton_eq (mem_filter.mp hS).2 hc)

include hP in
lemma class_D_En {e1 s : Sym2 V} (he1 : e1 ∈ pairs (br h)) (hs : s = e1)
    {a' b' : V} (ha' : a' ∈ br h) (hb' : b' ∈ A h a') (hs' : s = s(a', F h a' b')) : False := by
  have : F h a' b' ∈ e1 := by rw [← hs, hs']; exact Sym2.mem_mk_right _ _
  exact (F_props h ha' hb').1 (mem_br_of_pairs h he1 this)

include hP in
lemma class_D_Mi {e1 e2 s : Sym2 V} (he1 : e1 ∈ pairs (br h)) (hs : s = e1)
    (hJ : e2 ∈ Mset h ∧ ¬ (endsJ h e2).IsDiag) {x : V} (hx : x ∈ endsJ h e2)
    (hs' : s = s(x, pv (col h ⟨_, hJ⟩))) : False := by
  have : x ∈ e1 := by rw [← hs, hs']; exact Sym2.mem_mk_left _ _
  exact endsJ_notMem h hJ.1 hx (mem_br_of_pairs h he1 this)

include hP in
lemma class_En_Mi {e2 s : Sym2 V} {a' b' : V} (ha' : a' ∈ br h) (hb' : b' ∈ A h a')
    (hs : s = s(a', F h a' b')) (hJ : e2 ∈ Mset h ∧ ¬ (endsJ h e2).IsDiag) {x : V}
    (hx : x ∈ endsJ h e2) (hs' : s = s(x, pv (col h ⟨_, hJ⟩))) : False := by
  rw [hs] at hs'
  rcases Sym2.eq_iff.mp hs' with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact endsJ_notMem h hJ.1 hx (h1 ▸ ha')
  · exact not_Sg_of_A h hb' (h1 ▸ hP _)

include hP hinj in
lemma classes_eq {e1 e2 s : Sym2 V} (he1 : e1 ∈ pairs (br h)) (he2 : e2 ∈ pairs (br h))
    (c1 : EClass h pv e1 s) (c2 : EClass h pv e2 s) : e1 = e2 := by
  rcases c1 with ⟨-, hs1⟩ | ⟨a1, b1, hab1, ha1, hb1, hs1⟩ | ⟨hJ1, x1, hx1, hs1⟩ <;>
  rcases c2 with ⟨-, hs2⟩ | ⟨a2, b2, hab2, ha2, hb2, hs2⟩ | ⟨hJ2, x2, hx2, hs2⟩
  · exact hs1.symm.trans hs2
  · exact (class_D_En h pv hP he1 hs1 ha2 hb2 hs2).elim
  · exact (class_D_Mi h pv hP he1 hs1 hJ2 hx2 hs2).elim
  · exact (class_D_En h pv hP he2 hs2 ha1 hb1 hs1).elim
  · rw [hs1] at hs2
    rcases Sym2.eq_iff.mp hs2 with ⟨h1, h2⟩ | ⟨h1, -⟩
    · subst h1
      have := F_inj h ha1 hb1 hb2 h2
      rw [← hab1, ← hab2, this]
    · exact ((F_props h ha2 hb2).1 (h1 ▸ ha1)).elim
  · exact (class_En_Mi h pv hP ha1 hb1 hs1 hJ2 hx2 hs2).elim
  · exact (class_D_Mi h pv hP he2 hs2 hJ1 hx1 hs1).elim
  · exact (class_En_Mi h pv hP ha2 hb2 hs2 hJ1 hx1 hs1).elim
  · rw [hs1] at hs2
    rcases Sym2.eq_iff.mp hs2 with ⟨h1, h2⟩ | ⟨h1, -⟩
    · subst h1
      have hc := hinj h2
      by_contra hne
      have hne' : (⟨e1, hJ1⟩ : JE h) ≠ ⟨e2, hJ2⟩ := fun e => hne (congrArg Subtype.val e)
      exact col_prop h ⟨e1, hJ1⟩ (mem_univ _) ⟨e2, hJ2⟩ (mem_univ _) hne' x1 hx1 hx2 hc
    · exact (endsJ_notMem h hJ1.1 hx1 (h1 ▸ Sg_sub h (hP _))).elim

include hP hinj in
/-- **Edge-disjointness of the routes.** -/
theorem route_disjoint {e1 e2 : Sym2 V} (he1 : e1 ∈ pairs (br h)) (he2 : e2 ∈ pairs (br h))
    (hne : e1 ≠ e2) : ∀ s ∈ ledges (route h pv e1), s ∉ ledges (route h pv e2) :=
  fun _ hs1 hs2 => hne (classes_eq h pv hP hinj he1 he2 (route_class h pv hP he1 hs1)
    (route_class h pv hP he2 hs2))

include hP in
/-- **The reserve is unused**: no route edge joins `W` to a reserved singleton outside the pool. -/
theorem route_reserve {Bs : Finset V} (hB : Bs ⊆ Sg (G := G)) (hPB : ∀ i, pv i ∉ Bs)
    {e : Sym2 V} (he : e ∈ pairs (br h)) {w z : V} (hw : w ∉ br h) (hz : z ∈ Bs) :
    s(w, z) ∉ ledges (route h pv e) := by
  intro hs
  rcases route_class h pv hP he hs with ⟨-, hs1⟩ | ⟨a', b', -, ha', hb', hs1⟩ | ⟨hJ, x, hx, hs1⟩
  · exact hw (mem_br_of_pairs h he (hs1 ▸ Sym2.mem_mk_left _ _))
  · rcases Sym2.eq_iff.mp hs1 with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact hw (h1 ▸ ha')
    · exact not_Sg_of_A h hb' (h2 ▸ hB hz)
  · rcases Sym2.eq_iff.mp hs1 with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact hPB _ (h2 ▸ hz)
    · exact endsJ_notMem h hJ.1 hx (h2 ▸ Sg_sub h (hB hz))

end

end AlbertsonComb
