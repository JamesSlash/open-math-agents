/-
# Assembly, part 3: the parity data is bounded by the crossings
-/
import AlbertsonK.KAsm2

open Set Filter Topology Schoenflies OMA.S_opg_crossing_numbers_and_coloring Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace AlbertsonK

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [Fintype H.edgeSet]
  {D : OrdinaryPolygonalDrawing H} {B : Finset V}

/-- A sum of 0/1 values bounded through an injection into `C`. -/
lemma sum_le_inj {ι β : Type*} [DecidableEq ι] (I : Finset ι) (C : Finset β) (F : ι → ℕ)
    (hF : ∀ x ∈ I, F x ≤ 1) (p : ι → β) (hp : ∀ x ∈ I, F x = 1 → p x ∈ C)
    (hinj : ∀ x ∈ I, ∀ y ∈ I, F x = 1 → F y = 1 → p x = p y → x = y) :
    ∑ x ∈ I, F x ≤ C.card := by
  calc ∑ x ∈ I, F x ≤ ∑ x ∈ I, (if F x = 1 then 1 else 0) := by
        refine sum_le_sum fun x hx => ?_
        have := hF x hx; split_ifs with h <;> omega
    _ = (I.filter fun x => F x = 1).card := by rw [sum_boole]; simp
    _ ≤ C.card := by
        refine card_le_card_of_injOn p (fun x hx => ?_) (fun x hx y hy h => ?_)
        · rw [mem_coe, mem_filter] at hx; exact hp x hx.1 hx.2
        · rw [mem_coe, mem_filter] at hx hy; exact hinj x hx.1 y hy.1 hx.2 hy.2 h

lemma swap2 {α : Type*} [Fintype α] [DecidableEq α] (F : α → α → ℕ) :
    ∑ v, ∑ u ∈ univ.erase v, F u v = ∑ v, ∑ u ∈ univ.erase v, F v u := by
  have h : ∀ G : α → α → ℕ, ∑ v, ∑ u ∈ univ.erase v, G u v =
      ∑ v, ∑ u, if u = v then 0 else G u v := by
    intro G; refine sum_congr rfl fun v _ => ?_
    rw [← filter_ne', sum_filter]; refine sum_congr rfl fun u _ => ?_
    split_ifs <;> first | rfl | (exfalso; tauto)
  rw [h, h, sum_comm]; refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; subst_vars; tauto)

lemma bij_inj : ∀ q < 10, ∀ q' < 10, bi q % 5 = bi q' % 5 → bj q % 5 = bj q' % 5 → q = q' := by
  decide
lemma bij_cross : ∀ q < 10, ∀ q' < 10, bi q' % 5 = bj q % 5 → bj q' % 5 = bi q % 5 → False := by
  decide

/-- Index set `(v, (u, q))`, `u ≠ v`, `q < 10`. -/
def Idx (B : Finset V) : Finset (Σ _ : B, B × ℕ) := univ.sigma fun v => (univ.erase v) ×ˢ range 10

namespace KS

variable (S : KS D B)

/-- Two edges `u (f i)` and `v (f j)` without common end meet only in a crossing. -/
lemma cross_pt {u v : B} {i j : Fin 5} (huv : u ≠ v) (hij : i ≠ j) {z : Plane}
    (h1 : z ∈ (D.edgeArc (S.E u i)).carrier) (h2 : z ∈ (D.edgeArc (S.E v j)).carrier) :
    z ∈ (D.edgeArc (S.E u i)).relativeInterior ∧ z ∈ (D.edgeArc (S.E v j)).relativeInterior := by
  obtain ⟨a1, a2⟩ := S.notin huv hij
  have key : ∀ w : V, z ≠ D.vertexPlacement w ∨ False := by
    intro w; left; rintro rfl
    have m1 := mem_carrier_vertex D h1
    have m2 := mem_carrier_vertex D h2
    rw [S.hE] at m1
    rcases Sym2.mem_iff.1 m1 with rfl | rfl
    · exact a1 m2
    · exact a2 m2
  refine ⟨mem_relint D h1 fun w _ => ?_, mem_relint D h2 fun w _ => ?_⟩ <;>
    exact (key w).resolve_right id

variable (δ : Plane) (hadj : D.adjacentEdgeCrossingCount = 0) (hG : S.Good hadj δ)

def F1 (x : Σ _ : B, B × ℕ) : ℕ := S.Q δ x.2.1 (ix (bi x.2.2)) x.1 (ix (bj x.2.2))

include hG in
lemma exists_pt (x : Σ _ : B, B × ℕ) (hx : x ∈ Idx B) (h1 : S.F1 δ x = 1) :
    ∃ z, z ∈ (D.edgeArc (S.E x.2.1 (ix (bi x.2.2)))).relativeInterior ∧
      z ∈ (D.edgeArc (S.E x.1 (ix (bj x.2.2)))).relativeInterior := by
  obtain ⟨v, u, q⟩ := x
  simp only [Idx, mem_sigma, mem_product, mem_erase, Finset.mem_range] at hx
  obtain ⟨-, ⟨huv, -⟩, hq⟩ := hx
  have hij := ix_ne (bij_ne q hq)
  have hd : ¬ Disjoint (D.edgeArc (S.E u (ix (bi q)))).carrier (D.edgeArc (S.E v (ix (bj q)))).carrier := by
    intro hd
    have := hG.2.2.2.2 u v _ _ hd
    simp only [F1, Q, this] at h1
    exact absurd h1 (by norm_num)
  obtain ⟨z, hz1, hz2⟩ := Set.not_disjoint_iff.1 hd
  exact ⟨z, S.cross_pt huv hij hz1 hz2⟩

open Classical in
include hG in
theorem N_le : ∑ x ∈ Idx B, S.F1 δ x ≤ D.crossingSet.card := by
  refine sum_le_inj _ _ _ (fun x _ => Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num)))
    (fun x => if h : x ∈ Idx B ∧ S.F1 δ x = 1 then Classical.choose (S.exists_pt δ hadj hG x h.1 h.2)
      else 0) (fun x hx h1 => ?_) (fun x hx y hy h1 h2 hxy => ?_)
  · rw [dif_pos ⟨hx, h1⟩]
    obtain ⟨p1, p2⟩ := Classical.choose_spec (S.exists_pt δ hadj hG x hx h1)
    obtain ⟨v, u, q⟩ := x
    simp only [Idx, mem_sigma, mem_product, mem_erase, Finset.mem_range] at hx
    refine (D.crossingSet_spec _).2 ⟨_, _, fun e => hx.2.1.1 (S.E_inj e).1, p1, p2⟩
  · rw [dif_pos ⟨hx, h1⟩, dif_pos ⟨hy, h2⟩] at hxy
    obtain ⟨p1, p2⟩ := Classical.choose_spec (S.exists_pt δ hadj hG x hx h1)
    obtain ⟨p3, p4⟩ := Classical.choose_spec (S.exists_pt δ hadj hG y hy h2)
    rw [← hxy] at p3 p4
    obtain ⟨v, u, q⟩ := x
    obtain ⟨v', u', q'⟩ := y
    simp only [Idx, mem_sigma, mem_product, mem_erase, Finset.mem_range] at hx hy p1 p2 p3 p4
    have n12 : S.E u (ix (bi q)) ≠ S.E v (ix (bj q)) := fun e => hx.2.1.1 (S.E_inj e).1
    have n34 : S.E u' (ix (bi q')) ≠ S.E v' (ix (bj q')) := fun e => hy.2.1.1 (S.E_inj e).1
    have c3 : S.E u' (ix (bi q')) = S.E u (ix (bi q)) ∨ S.E u' (ix (bi q')) = S.E v (ix (bj q)) := by
      by_contra hc; push_neg at hc
      exact D.no_three_edge_interiors_meet n12 hc.1.symm hc.2.symm p1 p2 p3
    have c4 : S.E v' (ix (bj q')) = S.E u (ix (bi q)) ∨ S.E v' (ix (bj q')) = S.E v (ix (bj q)) := by
      by_contra hc; push_neg at hc
      exact D.no_three_edge_interiors_meet n12 hc.1.symm hc.2.symm p1 p2 p4
    rcases c3 with c3 | c3 <;> rcases c4 with c4 | c4
    · exact absurd (c3.trans c4.symm) n34
    · obtain ⟨rfl, e1⟩ := S.E_inj c3
      obtain ⟨rfl, e2⟩ := S.E_inj c4
      obtain rfl := bij_inj q' hy.2.2 q hx.2.2 (congrArg Fin.val e1) (congrArg Fin.val e2)
      rfl
    · obtain ⟨-, e1⟩ := S.E_inj c3
      obtain ⟨-, e2⟩ := S.E_inj c4
      exact (bij_cross q hx.2.2 q' hy.2.2 (congrArg Fin.val e1) (congrArg Fin.val e2)).elim
    · exact absurd (c3.trans c4.symm) n34

end KS

end AlbertsonK

#print axioms AlbertsonK.KS.N_le
