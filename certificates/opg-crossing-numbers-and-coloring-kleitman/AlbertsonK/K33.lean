/-
# Kleitman II: triangle-free planar edge bound, `cr(K_{3,3}) ≥ 1`

`face_deg_four` adapts the vendored `FaceDegreeLowerBound` (Tablet; Pegden's crossing-consequences
development): in a triangle-free plane graph the successor permutation on darts has no 3-cycles, so
every face has degree ≥ 4.  With `SumFaceDegrees` and `ConnectedEulerFormula` this gives
`m ≤ 2n − 4`, hence no plane drawing of `K_{3,3}`.
-/
import Albertson.Sampling
import Tablet.ConnectedPlanarEdgeBound
import Tablet.InducedSubdrawingBridge

open Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace AlbertsonK

/-- No triangles. -/
def TriFree {V : Type*} (G : SimpleGraph V) : Prop := ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a → False

lemma face_deg_four {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableRel G.Adj] (D : OrdinaryPolygonalDrawing G)
    (hD : D.crossingSet.card = 0) (A : PlaneFaceData G D) (htf : TriFree G) :
    G.Connected → 3 ≤ Fintype.card V → 0 < G.edgeFinset.card →
      ∀ F : A.Face, 4 ≤ A.faceDegree F := by
  classical
  intro hconn hn hedge F
  rcases EveryFaceIncidentDart G D hD A hconn hn hedge F with ⟨d0, hd0F⟩
  have hsuccFace := (DartSuccessorPreservesFace G D hD A).1
  have no_fixed : ∀ d : G.Dart, A.successor d ≠ d := by
    intro d hfix
    have htail : d.toProd.1 = d.toProd.2 := by
      simpa [hfix] using A.successor_tail d
    exact d.fst_ne_snd htail
  have no_two_cycle : ∀ d : G.Dart, A.successor (A.successor d) ≠ d := by
    intro d hcycle
    let d' : G.Dart := A.successor d
    have htail1 : d'.toProd.1 = d.toProd.2 := by
      simpa [d'] using A.successor_tail d
    have htail2 : d'.toProd.2 = d.toProd.1 := by
      have h := A.successor_tail d'
      simpa [d', hcycle] using h.symm
    have hsucc_symm : A.successor d = d.symm := by
      apply SimpleGraph.Dart.ext
      ext <;> simp [d', htail1, htail2, SimpleGraph.Dart.symm]
    have hsucc_symm' : A.successor d.symm = d := by
      simpa [hsucc_symm] using hcycle
    let incomingAtHead : {e : G.Dart // e.toProd.1 = d.toProd.2} :=
      ⟨d.symm, by simp [SimpleGraph.Dart.symm]⟩
    have hcw_head : A.clockwiseNext d.toProd.2 incomingAtHead = incomingAtHead := by
      apply Subtype.ext
      have h := A.successor_eq_clockwiseNext d
      change (A.clockwiseNext d.toProd.2 incomingAtHead).1 = d.symm
      simpa [incomingAtHead, hsucc_symm] using h.symm
    have hunique_head :
        ∀ e : {e : G.Dart // e.toProd.1 = d.toProd.2}, e = incomingAtHead :=
      (A.clockwiseNext_eq_self_iff_isolated d.toProd.2 incomingAtHead).mp hcw_head
    let incomingAtTail : {e : G.Dart // e.toProd.1 = d.toProd.1} :=
      ⟨d, rfl⟩
    have hcw_tail : A.clockwiseNext d.toProd.1 incomingAtTail = incomingAtTail := by
      apply Subtype.ext
      have h := A.successor_eq_clockwiseNext d.symm
      have hval :
          (A.clockwiseNext d.symm.toProd.2
            ⟨d.symm.symm, by simp [SimpleGraph.Dart.symm]⟩).1 = d :=
        h.symm.trans hsucc_symm'
      change (A.clockwiseNext d.toProd.1 incomingAtTail).1 = d
      exact hval
    have hunique_tail :
        ∀ e : {e : G.Dart // e.toProd.1 = d.toProd.1}, e = incomingAtTail :=
      (A.clockwiseNext_eq_self_iff_isolated d.toProd.1 incomingAtTail).mp hcw_tail
    have neigh_tail :
        ∀ {w : V}, G.Adj d.toProd.1 w → w = d.toProd.2 := by
      intro w hadj
      let e : {e : G.Dart // e.toProd.1 = d.toProd.1} :=
        ⟨⟨(d.toProd.1, w), hadj⟩, rfl⟩
      have heq := hunique_tail e
      have hprod : e.1.toProd = incomingAtTail.1.toProd :=
        congrArg SimpleGraph.Dart.toProd (congrArg Subtype.val heq)
      simpa [e, incomingAtTail] using congrArg Prod.snd hprod
    have neigh_head :
        ∀ {w : V}, G.Adj d.toProd.2 w → w = d.toProd.1 := by
      intro w hadj
      let e : {e : G.Dart // e.toProd.1 = d.toProd.2} :=
        ⟨⟨(d.toProd.2, w), hadj⟩, rfl⟩
      have heq := hunique_head e
      have hprod : e.1.toProd = incomingAtHead.1.toProd :=
        congrArg SimpleGraph.Dart.toProd (congrArg Subtype.val heq)
      simpa [e, incomingAtHead, SimpleGraph.Dart.symm] using congrArg Prod.snd hprod
    have walk_stays :
        ∀ {a b : V}, (a = d.toProd.1 ∨ a = d.toProd.2) →
          G.Walk a b → b = d.toProd.1 ∨ b = d.toProd.2 := by
      intro a b ha p
      induction p with
      | nil =>
          exact ha
      | @cons a c b hadj q ih =>
          have hc : c = d.toProd.1 ∨ c = d.toProd.2 := by
            cases ha with
            | inl ha_tail =>
                right
                exact neigh_tail (ha_tail ▸ hadj)
            | inr ha_head =>
                left
                exact neigh_head (ha_head ▸ hadj)
          exact ih hc
    have all_vertices :
        ∀ w : V, w = d.toProd.1 ∨ w = d.toProd.2 := by
      intro w
      exact (hconn d.toProd.1 w).elim fun p => walk_stays (Or.inl rfl) p
    have hcard_le_two : Fintype.card V ≤ 2 := by
      have hsubset :
          (Finset.univ : Finset V) ⊆ ({d.toProd.1, d.toProd.2} : Finset V) := by
        intro w _hw
        simpa using all_vertices w
      calc
        Fintype.card V = (Finset.univ : Finset V).card := by simp
        _ ≤ ({d.toProd.1, d.toProd.2} : Finset V).card := Finset.card_le_card hsubset
        _ ≤ 2 := Finset.card_le_two
    omega
  have no_three : ∀ d : G.Dart, A.successor (A.successor (A.successor d)) ≠ d := by
    intro d h3
    have t1 := A.successor_tail d
    have t2 := A.successor_tail (A.successor d)
    have t3 := A.successor_tail (A.successor (A.successor d))
    rw [h3] at t3
    have a1 := d.adj
    have a2 := (A.successor d).adj
    have a3 := (A.successor (A.successor d)).adj
    rw [t1] at a2
    rw [t2, ← t3] at a3
    exact htf _ _ _ a1 a2 a3
  have key : ∀ (d : G.Dart) (k : ℕ), 1 ≤ k → k ≤ 3 → (A.successor ^ k) d ≠ d := by
    intro d k h1 h3
    interval_cases k
    · simpa using no_fixed d
    · simpa [pow_succ, Equiv.Perm.mul_apply] using no_two_cycle d
    · simpa [pow_succ, Equiv.Perm.mul_apply] using no_three d
  have hface : ∀ k : ℕ, A.leftFace ((A.successor ^ k) d0) = F := by
    intro k; induction k with
    | zero => simpa using hd0F
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]; rw [hsuccFace]; exact ih
  let f : Fin 4 → {d : G.Dart // A.leftFace d = F} := fun i => ⟨(A.successor ^ i.1) d0, hface i.1⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have e : (A.successor ^ i.1) d0 = (A.successor ^ j.1) d0 := congrArg Subtype.val hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hl | hl
    · refine key ((A.successor ^ i.1) d0) (j.1 - i.1) (by omega) (by omega) ?_
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hl.le]; exact e.symm
    · refine key ((A.successor ^ j.1) d0) (i.1 - j.1) (by omega) (by omega) ?_
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hl.le]; exact e
  have hcard : 4 ≤ Fintype.card {d : G.Dart // A.leftFace d = F} := by
    simpa using (Fintype.card_le_of_injective f hf_inj)
  simpa [A.faceDegree_eq F] using hcard

/-- **Triangle-free planar edge bound** `m ≤ 2n − 4` (connected, `n ≥ 3`). -/
lemma tf_planar_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (htf : TriFree G) :
    G.Connected → 3 ≤ Fintype.card V →
      (∃ D : OrdinaryPolygonalDrawing G, D.crossingSet.card = 0) →
        G.edgeFinset.card ≤ 2 * Fintype.card V - 4 := by
  classical
  intro hconn hn hdraw
  letI : DecidableRel G.Adj := Classical.decRel _
  rcases hdraw with ⟨D, hD⟩
  rcases (PlaneFaceDataExists.{_, 0} G D hD) with ⟨A⟩
  by_cases hedge_zero : G.edgeFinset.card = 0
  · omega
  have hedge_pos : 0 < G.edgeFinset.card := Nat.pos_of_ne_zero hedge_zero
  letI : Fintype A.Face := A.faceFintype
  have hface_lower : ∀ F : A.Face, 4 ≤ A.faceDegree F :=
    face_deg_four G D hD A htf hconn hn hedge_pos
  have hsum_lower : (∑ _F : A.Face, (4 : ℕ)) ≤ ∑ F : A.Face, A.faceDegree F :=
    Finset.sum_le_sum (fun F _hF => hface_lower F)
  have hface_sum_lower : Fintype.card A.Face * 4 ≤ ∑ F : A.Face, A.faceDegree F := by
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum_lower
  have hsum_degrees : (∑ F : A.Face, A.faceDegree F) = 2 * G.edgeFinset.card :=
    SumFaceDegrees G D hD A
  have hface_bound : Fintype.card A.Face * 4 ≤ 2 * G.edgeFinset.card := by
    simpa [hsum_degrees] using hface_sum_lower
  have hEuler : (Fintype.card V : ℤ) - (G.edgeFinset.card : ℤ) +
      (Fintype.card A.Face : ℤ) = 2 := ConnectedEulerFormula G D hD A hconn
  omega


open Finset OMA.AlbertsonFoundations.Sampling in
/-- **`cr(K_{3,3}) ≥ 1`** (for Pegden's polygonal `CrossingNumber`, `K_{3,3}` as `bip A B` inside `V`). -/
theorem cr_K33 {V : Type*} [Fintype V] (A B : Finset V) (hAB : Disjoint A B)
    (hA : A.card = 3) (hB : B.card = 3) : 1 ≤ CrossingNumber (bip A B) := by
  by_contra hlt
  have h0 : CrossingNumber (bip A B) = 0 := by omega
  obtain ⟨D, hD, -⟩ := NoAdjacentMinimalDrawing (bip A B)
  rw [h0] at hD
  set S : Finset V := A ∪ B with hS
  obtain ⟨DX, -, -, hX, -⟩ := InducedSubdrawingBridge (bip A B) D (S : Set V)
  have hX0 : DX.crossingSet.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨e₁, e₂, hne, -, -, h1, h2⟩ := (hX p).mp hp
    have : p ∈ D.crossingSet := (D.crossingSet_spec p).mpr ⟨e₁, e₂, hne, h1, h2⟩
    rw [Finset.card_eq_zero] at hD
    simp [hD] at this
  have hcardS : Fintype.card (S : Set V) = 6 := by
    rw [← Set.toFinset_card, Finset.toFinset_coe, hS, card_union_of_disjoint hAB, hA, hB]
  obtain ⟨a0, ha0⟩ := card_pos.mp (by omega : 0 < A.card)
  obtain ⟨b0, hb0⟩ := card_pos.mp (by omega : 0 < B.card)
  have hdisj : ∀ x, x ∈ A → x ∈ B → False := fun x h1 h2 => disjoint_left.mp hAB h1 h2
  have htf : TriFree ((bip A B).induce (S : Set V)) := by
    intro a b c h1 h2 h3
    simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, bip_adj] at h1 h2 h3
    rcases h1 with ⟨-, ⟨p1, q1⟩ | ⟨p1, q1⟩⟩ <;> rcases h2 with ⟨-, ⟨p2, q2⟩ | ⟨p2, q2⟩⟩ <;>
      rcases h3 with ⟨-, ⟨p3, q3⟩ | ⟨p3, q3⟩⟩ <;>
      first
      | exact hdisj _ p1 q2 | exact hdisj _ p2 q1 | exact hdisj _ p1 q3 | exact hdisj _ p3 q1
      | exact hdisj _ p2 q3 | exact hdisj _ p3 q2 | exact hdisj _ p1 p2 | exact hdisj _ p2 p1
      | exact hdisj _ q1 q2 | exact hdisj _ q2 q1 | exact hdisj _ p1 p3 | exact hdisj _ p3 p1
      | exact hdisj _ q1 q3 | exact hdisj _ q3 q1 | exact hdisj _ p2 p3 | exact hdisj _ p3 p2
      | exact hdisj _ q2 q3 | exact hdisj _ q3 q2 | exact hdisj _ p1 q1 | exact hdisj _ p2 q2
      | exact hdisj _ p3 q3 | exact hdisj _ q1 p1 | exact hdisj _ q2 p2 | exact hdisj _ q3 p3
  have hadj : ∀ (u v : (S : Set V)), u.1 ∈ A → v.1 ∈ B →
      ((bip A B).induce (S : Set V)).Adj u v := by
    intro u v hu hv
    simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, bip_adj]
    exact ⟨fun e => hdisj _ hu (by rw [e]; exact hv), Or.inl ⟨hu, hv⟩⟩
  have hconn : ((bip A B).induce (S : Set V)).Connected := by
    have hS0 : a0 ∈ (S : Set V) := by simp [hS, ha0]
    have hS1 : b0 ∈ (S : Set V) := by simp [hS, hb0]
    have hr : ∀ v : (S : Set V), ((bip A B).induce (S : Set V)).Reachable ⟨a0, hS0⟩ v := by
      intro v
      have hv := v.2
      simp only [hS, coe_union, Set.mem_union, mem_coe] at hv
      rcases hv with hv | hv
      · exact (hadj ⟨a0, hS0⟩ ⟨b0, hS1⟩ ha0 hb0).reachable.trans
          (hadj v ⟨b0, hS1⟩ hv hb0).symm.reachable
      · exact (hadj ⟨a0, hS0⟩ v ha0 hv).reachable
    haveI : Nonempty (S : Set V) := ⟨⟨a0, hS0⟩⟩
    exact SimpleGraph.Connected.mk fun u v => (hr u).symm.trans (hr v)
  have hbound := tf_planar_bound _ htf hconn (by rw [hcardS]; omega) ⟨DX, hX0⟩
  rw [hcardS, card_induce_edges] at hbound
  have h9 : 9 ≤ ((bip A B).edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card := by
    have hinj : Set.InjOn (fun x : V × V => s(x.1, x.2)) (A ×ˢ B : Finset (V × V)) := by
      intro x hx y hy hxy
      simp only [coe_product, Set.mem_prod, mem_coe] at hx hy
      rcases Sym2.eq_iff.mp hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exact (hdisj _ hx.1 (h1 ▸ hy.2)).elim
    refine le_trans (le_of_eq ?_) (card_le_card_of_injOn (s := A ×ˢ B) (fun x : V × V => s(x.1, x.2)) (fun x hx => by
      simp only [coe_product, Set.mem_prod, mem_coe, mem_product] at hx ⊢
      rw [mem_filter, SimpleGraph.mem_edgeFinset, mem_bip_edgeSet]
      refine ⟨⟨fun e => hdisj _ hx.1 (e ▸ hx.2), Or.inl hx⟩, fun v hv => ?_⟩
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact mem_union_left _ hx.1
      · exact mem_union_right _ hx.2) hinj)
    rw [card_product, hA, hB]
  omega

end AlbertsonK

#print axioms AlbertsonK.tf_planar_bound
#print axioms AlbertsonK.cr_K33
