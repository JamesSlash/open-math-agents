import Albertson.Ack4Wrap
import Albertson.FaceGraph
import Albertson.AckStep6

/-!
# Ackerman's discharging core from the `0`-pentagon lemmas

`AckCore` (the discharging case of Ackerman's Theorem 4: clean, good, `4`-plane, `2`-connected
planarization) follows from `AckPent6Hyp`: build the plane map of the planarization
(`toPMap`), check its axioms (Euler, faces of length `≥ 3`, local `4`-plane, no parallel
edges, simple faces — Obs. 2.2), and run Steps 1–6 (`dens6_of_pent6`).  Hence the `4`-planar
density bound `|E| ≤ 6(n − 2)` (`KPlanarDensity V 4 6`) holds as soon as Ackerman's `0`-pentagon
lemmas do.
Credit: Ackerman, Comput. Geom. 85 (2019), arXiv:1509.01932, Theorem 4.
-/

set_option linter.unusedSectionVars false

open Finset Classical
noncomputable section

universe u

namespace OMA.AlbertsonFoundations.Maps

open Discharge2 PieceTrack KPlanar

/-- The planarization map of a simple graph has no parallel edges at all (the proof of
`toPMap_noParX` never uses that the edges are crossed). -/
lemma toPMap_noPar {V : Type u} [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {D : OrdinaryPolygonalDrawing G} (S : PState G D) (P : PlaneFaceData S.H S.DH) :
    (toPMap S P).NoPar := by
  intro (x : S.H.Dart) (y : S.H.Dart) (x' : S.H.Dart) (y' : S.H.Dart)
    (rx : x.toProd.1 ∈ Set.range S.ι) (ry : y.toProd.1 ∈ Set.range S.ι)
    (hxy : x.toProd.1 ≠ y.toProd.1) (hx' : x'.toProd.1 = x.toProd.1)
    (hy' : y'.toProd.1 = y.toProd.1) (hoy : own' S P y = own' S P x)
    (hoy' : own' S P y' = own' S P x') (hne : own' S P x ≠ own' S P x')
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

namespace OMA.AlbertsonFoundations.Maps.Ack4

open KPlanar PlanarizeGood PieceTrack Discharge2

theorem ackCore_of_pent6 (h6 : AckPent6Hyp.{u}) : AckCore.{u} := by
  intro W _ H _ D hcl hg hk hc hn hdeg hvc hxc
  obtain ⟨S, hS, hW, -⟩ := planarize_track hg
  have hD0 : S.DH.crossingSet.card = 0 := by rw [hS]; rfl
  obtain ⟨P⟩ : Nonempty (PlaneFaceData.{u, u} S.H S.DH) := PlaneFaceDataExists S.H S.DH hD0
  have hconn := S.conn hc
  have hW3 : 3 ≤ Fintype.card S.W := by rw [hW]; omega
  have hm : 0 < S.H.edgeFinset.card := by
    obtain ⟨a, b, hab⟩ : ∃ a b : S.W, a ≠ b := by
      by_contra h; push_neg at h
      have : Fintype.card S.W ≤ 1 := Fintype.card_le_one_iff.mpr h
      omega
    obtain ⟨p⟩ := hconn.preconnected a b
    cases p with
    | nil => exact absurd rfl hab
    | cons h _ => exact card_pos.mpr ⟨s(a, _), by simpa using h⟩
  have he := toPMap_euler S P hD0 hconn hW3 hm
  have h3 := toPMap_faces3 S P hconn hW3
  have hl := toPMap_local S P hcl hg hk
  have hp := toPMap_noParX S P
  have hfs : (toPMap S P).FaceSimple := fun x y hxy ht =>
    toPMap_face_simple S P hcl hg hk he (fun v => by have := hdeg v; omega) hvc hxc hxy ht
  have hb := PMap.dens6_of_pent6 he hl hp h3 (h6 _ hl hp (toPMap_noPar S P) h3 he hfs)
  have hR : (univ.filter (toPMap S P).real).card = Fintype.card W := by
    have hmap : (univ.filter fun w : S.W => w ∈ Set.range S.ι) = univ.map S.ι := by
      ext w; simp
    convert (show (univ.filter fun w : S.W => w ∈ Set.range S.ι).card = Fintype.card W by
      rw [hmap, card_map, card_univ]) using 2
  have hEc : Fintype.card (toPMap S P).E = H.edgeFinset.card := by
    show Fintype.card H.edgeFinset = _
    convert Fintype.card_coe H.edgeFinset
  unfold PMap.nE PMap.nR at hb
  have hb' : (H.edgeFinset.card : ℚ) ≤ 6 * ((Fintype.card W : ℚ) - 2) := by
    have h1 : (H.edgeFinset.card : ℚ) = (Fintype.card (toPMap S P).E : ℚ) := by
      exact_mod_cast hEc.symm
    have h2 : ((univ.filter (toPMap S P).real).card : ℚ) = Fintype.card W := by
      exact_mod_cast hR
    rw [h1, ← h2]
    convert hb
  have h' : ((H.edgeFinset.card : ℚ) : ℝ) ≤ ((6 * ((Fintype.card W : ℚ) - 2) : ℚ) : ℝ) :=
    Rat.cast_le.mpr hb'
  push_cast at h'
  exact h'

/-- **Ackerman's Theorem 4 from the `0`-pentagon lemmas**: `4`-planar graphs have at most
`6(n − 2)` edges. -/
theorem density4_of_pent6 (h6 : AckPent6Hyp.{u}) (V : Type u) [Fintype V] :
    KPlanarDensity V 4 6 :=
  density4_of_core (ackCore_of_pent6 h6) V

end OMA.AlbertsonFoundations.Maps.Ack4

#print axioms OMA.AlbertsonFoundations.Maps.Ack4.ackCore_of_pent6
#print axioms OMA.AlbertsonFoundations.Maps.Ack4.density4_of_pent6
