import Tablet.ConnectedEulerFormula
import Tablet.PlaneFaceDataExists
import Tablet.DartSuccessorPreservesFace
import Tablet.EveryFaceIncidentDart

/-!
# Face charging on successor orbits (blocker 3, part 1)

For a connected plane graph with Pegden's `PlaneFaceData` `A`, every face contains a dart and
the face successor preserves faces. So `#faces ≤ #orbits of A.successor`, and Euler gives
`#orbits ≥ E − V + 2`. With vertices marked real/dummy, where every dummy has degree 4, the
standard charge `ch(O) = |O| + v(O) − 4` (with `v(O)` the number of darts of `O` with real
tail) then satisfies

  `Σ_O ch(O) ≤ 4·n_real − 8`   (`orbit_charge`).

Discharging can then be done orbit by orbit, so no face/orbit identification is needed.
-/

set_option linter.unusedSectionVars false

open Finset Classical
noncomputable section

namespace OMA.AlbertsonFoundations.OrbitCharge

variable {W : Type*} [Fintype W] (P : SimpleGraph W) [Fintype P.edgeSet]
  (D : OrdinaryPolygonalDrawing P) (hD : D.crossingSet.card = 0) (A : PlaneFaceData P D)

/-- The orbits of the face successor. -/
abbrev Orbit := Quotient (Equiv.Perm.SameCycle.setoid A.successor)

include hD in
lemma leftFace_zpow (d : P.Dart) (i : ℤ) : A.leftFace ((A.successor ^ i) d) = A.leftFace d := by
  have h1 := (DartSuccessorPreservesFace P D hD A).1
  have h2 : ∀ d, A.leftFace (A.successor⁻¹ d) = A.leftFace d := by
    intro d
    have := h1 (A.successor⁻¹ d)
    rw [show A.successor (A.successor⁻¹ d) = d from A.successor.apply_symm_apply d] at this
    exact this.symm
  induction i using Int.induction_on generalizing d with
  | zero => simp
  | succ i ih => rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, h1, ih]
  | pred i ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg, zpow_one, Equiv.Perm.mul_apply, h2, ih]

include hD in
/-- Faces are at most orbits. -/
lemma faces_le_orbits (hconn : P.Connected) (hn : 3 ≤ Fintype.card W)
    (hm : 0 < P.edgeFinset.card) :
    @Fintype.card A.Face A.faceFintype ≤ Fintype.card (Orbit P D A) := by
  letI : Fintype A.Face := A.faceFintype
  let f : Orbit P D A → A.Face := Quotient.lift A.leftFace (by
    rintro a b ⟨i, rfl⟩
    exact (leftFace_zpow P D hD A a i).symm)
  apply Fintype.card_le_of_surjective f
  intro F
  obtain ⟨d, hd⟩ := EveryFaceIncidentDart P D hD A hconn hn hm F
  exact ⟨Quotient.mk _ d, hd⟩

/-- Darts with real tail: `Σ_{v real} deg v`. -/
lemma card_real_darts (R : W → Prop) :
    (univ.filter fun d : P.Dart => R d.fst).card = ∑ v ∈ univ.filter R, P.degree v := by
  rw [card_eq_sum_card_fiberwise (f := fun d : P.Dart => d.fst) (t := univ.filter R)
    (fun d hd => by simpa using hd)]
  refine sum_congr rfl fun v hv => ?_
  rw [← P.dart_fst_fiber_card_eq_degree v]
  congr 1; ext d; simp only [mem_filter, mem_univ, true_and] at hv ⊢
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨h ▸ hv, h⟩

include hD in
/-- **Orbit charge.** `Σ_O (|O| + v(O) − 4) ≤ 4·n_R − 8`, stated as
`#darts + #real-tail darts − 4·#orbits ≤ 4·n_R − 8`. -/
theorem orbit_charge (hconn : P.Connected) (hn : 3 ≤ Fintype.card W)
    (hm : 0 < P.edgeFinset.card) (R : W → Prop) (h4 : ∀ w, ¬ R w → P.degree w = 4) :
    (Fintype.card P.Dart : ℤ) + (univ.filter fun d : P.Dart => R d.fst).card -
      4 * Fintype.card (Orbit P D A) ≤ 4 * (univ.filter R).card - 8 := by
  have hF := faces_le_orbits P D hD A hconn hn hm
  have hE := ConnectedEulerFormula P D hD A hconn
  have h2E := P.dart_card_eq_twice_card_edges
  have hsum := P.dart_card_eq_sum_degrees
  rw [← sum_filter_add_sum_filter_not univ R] at hsum
  have h4' : ∑ v ∈ univ.filter (fun v => ¬ R v), P.degree v =
      4 * (univ.filter fun v => ¬ R v).card := by
    rw [sum_congr rfl (fun v hv => h4 v (mem_filter.mp hv).2), sum_const, smul_eq_mul, mul_comm]
  have hc : (univ.filter R).card + (univ.filter fun v => ¬ R v).card = Fintype.card W := by
    rw [← card_univ]; convert card_filter_add_card_filter_not (s := (univ : Finset W)) R
  rw [card_real_darts]
  rw [show ∀ inst, @SimpleGraph.edgeFinset W P inst = P.edgeFinset from
    fun _ => by congr; exact Subsingleton.elim _ _] at h2E
  letI : Fintype A.Face := A.faceFintype
  have hF' : (Fintype.card A.Face : ℤ) ≤ Fintype.card (Orbit P D A) := by exact_mod_cast hF
  have h2E' : (Fintype.card P.Dart : ℤ) = 2 * P.edgeFinset.card := by exact_mod_cast h2E
  have hsum' : (Fintype.card P.Dart : ℤ) = (∑ v ∈ univ.filter R, P.degree v : ℕ) +
      4 * ((univ.filter fun v => ¬ R v).card : ℤ) := by
    rw [h4'] at hsum; exact_mod_cast hsum
  have hc' : ((univ.filter R).card : ℤ) + (univ.filter fun v => ¬ R v).card = Fintype.card W := by
    exact_mod_cast hc
  linarith

end OMA.AlbertsonFoundations.OrbitCharge

#print axioms OMA.AlbertsonFoundations.OrbitCharge.orbit_charge
