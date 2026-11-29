import Albertson.Trails
import Albertson.PMapOf

/-!
# No crossed parallel edges

`NoParX` holds for the map of a planarization of a simple graph and is preserved by inserting
uncrossed chords, hence by filling.
-/

set_option linter.unusedSectionVars false

open Finset Classical Equiv

universe u

namespace OMA.AlbertsonFoundations.Maps

namespace PMap

variable (M : PMap.{u}) {a b : M.D} (hab : a ≠ b)

lemma ins_noParX (ra : M.real (M.tail a)) (rb : M.real (M.tail b)) (hp : M.NoParX) :
    (M.ins hab).NoParX := by
  intro x y x' y' rx ry hxy hx' hy' hoy hoy' hne cx cx'
  have key : ∀ z : Option (Option M.D), ((M.ins hab).dumOf ((M.ins hab).own z)).Nonempty →
      ∃ d, z = some (some d) := by
    intro z hz
    rcases z with _ | _ | d
    · exfalso
      have : (M.ins hab).own none = none := rfl
      rw [this, ins_dumOf_none M hab ra rb] at hz; exact not_nonempty_empty hz
    · exfalso
      have : (M.ins hab).own (some none) = none := rfl
      rw [this, ins_dumOf_none M hab ra rb] at hz; exact not_nonempty_empty hz
    · exact ⟨d, rfl⟩
  obtain ⟨x0, rfl⟩ := key x cx
  obtain ⟨x0', rfl⟩ := key x' cx'
  obtain ⟨y0, rfl⟩ := key y (by rw [hoy]; exact cx)
  obtain ⟨y0', rfl⟩ := key y' (by rw [hoy']; exact cx')
  have e1 : (M.ins hab).own (some (some x0)) = some (M.own x0) := rfl
  have e2 : (M.ins hab).own (some (some x0')) = some (M.own x0') := rfl
  refine hp x0 y0 x0' y0' rx ry hxy hx' hy' (Option.some.inj hoy) (Option.some.inj hoy')
    (fun h => hne (by rw [e1, e2, h])) ?_ ?_
  · rw [e1, ins_dumOf M hab ra rb] at cx; exact cx
  · rw [e2, ins_dumOf M hab ra rb] at cx'; exact cx'

lemma exists_filled'_aux {k : ℕ} : ∀ (N : ℕ) (M : PMap.{u}),
    (6 * (Fintype.card M.W : ℤ) - Fintype.card M.D) ≤ N → M.Euler → M.Faces3 → M.Local k →
    M.NoParX →
    ∃ M' : PMap.{u}, M'.Euler ∧ M'.Faces3 ∧ M'.Local k ∧ M'.NoParX ∧ M'.Filled ∧
      (univ.filter M'.real).card = (univ.filter M.real).card ∧
      Fintype.card M.E ≤ Fintype.card M'.E := by
  intro N
  induction N with
  | zero =>
    intro M hN he h3 _ _
    have := card_D_le M he h3
    push_cast at hN; omega
  | succ N ih =>
    intro M hN he h3 hl hp
    by_cases hF : M.Filled
    · exact ⟨M, he, h3, hl, hp, hF, rfl, le_rfl⟩
    simp only [Filled, not_forall, not_or] at hF
    obtain ⟨a, b, hsc, ra, rb, hu, h1, h2⟩ := hF
    have hab : a ≠ b := fun h => hu (by rw [h])
    obtain ⟨M', he', h3', hl', hp', hF', hr', hE'⟩ := ih (M.ins hab)
      (by
        have : Fintype.card (M.ins hab).D = Fintype.card M.D + 2 := by
          show Fintype.card (Option (Option M.D)) = _; simp
        have hW : Fintype.card (M.ins hab).W = Fintype.card M.W := rfl
        rw [this, hW]; push_cast at hN ⊢; linarith)
      (ins_euler M hab hsc he) (ins_faces3 M hab hsc h3 h1 h2) (ins_local M hab ra rb hu hl)
      (ins_noParX M hab ra rb hp)
    refine ⟨M', he', h3', hl', hp', hF', hr', le_trans ?_ hE'⟩
    show Fintype.card M.E ≤ Fintype.card (Option M.E); simp

/-- Filling preserving `NoParX`. -/
theorem exists_filled' {k : ℕ} (M : PMap.{u}) (he : M.Euler) (h3 : M.Faces3) (hl : M.Local k)
    (hp : M.NoParX) :
    ∃ M' : PMap.{u}, M'.Euler ∧ M'.Faces3 ∧ M'.Local k ∧ M'.NoParX ∧ M'.Filled ∧
      (univ.filter M'.real).card = (univ.filter M.real).card ∧
      Fintype.card M.E ≤ Fintype.card M'.E :=
  exists_filled'_aux (6 * (Fintype.card M.W : ℤ) - Fintype.card M.D).toNat M
    (Int.self_le_toNat _) he h3 hl hp

end PMap

open Discharge2 PieceTrack KPlanar

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
  {D : OrdinaryPolygonalDrawing G} (S : PState G D) (P : PlaneFaceData S.H S.DH)

/-- Owners of the planarization map are simple-graph edges: no parallel edges at all. -/
lemma toPMap_noParX : (toPMap S P).NoParX := by
  intro (x : S.H.Dart) (y : S.H.Dart) (x' : S.H.Dart) (y' : S.H.Dart)
    (rx : x.toProd.1 ∈ Set.range S.ι) (ry : y.toProd.1 ∈ Set.range S.ι)
    (hxy : x.toProd.1 ≠ y.toProd.1) (hx' : x'.toProd.1 = x.toProd.1)
    (hy' : y'.toProd.1 = y.toProd.1) (hoy : own' S P y = own' S P x)
    (hoy' : own' S P y' = own' S P x') (hne : own' S P x ≠ own' S P x') _ _
  obtain ⟨v, hv⟩ := rx
  obtain ⟨v', hv'⟩ := ry
  have hvv : v ≠ v' := fun h => hxy (by rw [← hv, ← hv', h])
  have m : ∀ (z : S.H.Dart) (u : V), z.toProd.1 = S.ι u → u ∈ (own' S P z).1 :=
    fun z u hz => S.real_mem u _ (by rw [← hz]; exact fst_mem S P z)
  have a1 : (own' S P x).1 = s(v, v') :=
    (Sym2.mem_and_mem_iff hvv).mp ⟨m x v hv.symm, by rw [← hoy]; exact m y v' hv'.symm⟩
  have a2 : (own' S P x').1 = s(v, v') :=
    (Sym2.mem_and_mem_iff hvv).mp ⟨m x' v (by rw [hx', hv]),
      by rw [← hoy']; exact m y' v' (by rw [hy', hv'])⟩
  exact hne (Subtype.ext (a1.trans a2.symm))

end OMA.AlbertsonFoundations.Maps
