/-
# The K_{2,3} identity in generic-translation form
-/
import AlbertsonK.KInv

open Set Filter Topology Schoenflies

noncomputable section

namespace AlbertsonK

lemma arc_nd : ∀ {l : List Plane}, IsArcList l → ∀ s ∈ sl l, s.1 ≠ s.2
  | [], _, s, h => by simp at h
  | [_], _, s, h => by simp at h
  | u :: v :: r, h, s, hs => by
    rw [sl_cons_cons, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact h.1
    · exact arc_nd h.2.2 s hs

lemma R_nd {S : List (Plane × Plane)} (h : ∀ s ∈ S, s.1 ≠ s.2) : ∀ s ∈ R S, s.1 ≠ s.2 :=
  fun s hs e => h _ (mem_R.1 hs) e.symm

theorem k23G {p q y x1 y1 z1 x2 y2 z2 u1 u2 x z : Plane} {rx ry rz sx sy sz ty1 ty2 : List Plane}
    (apx : IsArcList (p :: x1 :: rx)) (apy : IsArcList (p :: y1 :: ry))
    (apz : IsArcList (p :: z1 :: rz)) (aqx : IsArcList (q :: x2 :: sx))
    (aqy : IsArcList (q :: y2 :: sy)) (aqz : IsArcList (q :: z2 :: sz))
    (ey1 : (p :: y1 :: ry).reverse = y :: u1 :: ty1) (ey2 : (q :: y2 :: sy).reverse = y :: u2 :: ty2)
    (ay1 : IsArcList (y :: u1 :: ty1)) (ay2 : IsArcList (y :: u2 :: ty2))
    (lpx : (p :: x1 :: rx).getLast? = some x) (lpz : (p :: z1 :: rz).getLast? = some z)
    (lqx : (q :: x2 :: sx).getLast? = some x) (lqz : (q :: z2 :: sz).getLast? = some z)
    (mpxy : poly (p :: x1 :: rx) ∩ poly (p :: y1 :: ry) = {p})
    (mpxz : poly (p :: x1 :: rx) ∩ poly (p :: z1 :: rz) = {p})
    (mpyz : poly (p :: y1 :: ry) ∩ poly (p :: z1 :: rz) = {p})
    (mqxy : poly (q :: x2 :: sx) ∩ poly (q :: y2 :: sy) = {q})
    (mqxz : poly (q :: x2 :: sx) ∩ poly (q :: z2 :: sz) = {q})
    (mqyz : poly (q :: y2 :: sy) ∩ poly (q :: z2 :: sz) = {q})
    (my : poly (y :: u1 :: ty1) ∩ poly (y :: u2 :: ty2) = {y}) :
    Gev fun δ =>
      ((PX δ (p :: y1 :: ry) (q :: z2 :: sz) + PX δ (q :: y2 :: sy) (p :: z1 :: rz) +
        PX δ (q :: x2 :: sx) (p :: y1 :: ry) + PX δ (q :: x2 :: sx) (p :: z1 :: rz) +
        PX δ (p :: x1 :: rx) (q :: y2 :: sy) + PX δ (p :: x1 :: rx) (q :: z2 :: sz) : ℕ) : ZMod 2) =
        1 + bit (cyc3 p x1 y1 z1) + bit (cyc3 q x2 y2 z2) := by
  have K := k23 apx apy apz aqx aqy aqz ey1 ey2 ay1 ay2 lpx lpz lqx lqz mpxy mpxz mpyz mqxy mqxz mqyz my
  set A := sl (p :: y1 :: ry) ++ R (sl (q :: y2 :: sy)) ++ sl (q :: x2 :: sx) ++ R (sl (p :: x1 :: rx))
  set B := sl (p :: y1 :: ry) ++ R (sl (q :: y2 :: sy)) ++ sl (q :: z2 :: sz) ++ R (sl (p :: z1 :: rz))
  set Dl := sl (p :: x1 :: rx) ++ sl (p :: y1 :: ry) ++ sl (p :: z1 :: rz) ++ sl (q :: x2 :: sx) ++
    sl (q :: y2 :: sy) ++ sl (q :: z2 :: sz)
  have nd : ∀ {S T : List (Plane × Plane)}, (∀ s ∈ S, s.1 ≠ s.2) → (∀ s ∈ T, s.1 ≠ s.2) →
      ∀ s ∈ S ++ T, s.1 ≠ s.2 := fun h1 h2 s hs => by
    rcases List.mem_append.1 hs with h | h
    · exact h1 s h
    · exact h2 s h
  have nA : ∀ s ∈ A, s.1 ≠ s.2 :=
    nd (nd (nd (arc_nd apy) (R_nd (arc_nd aqy))) (arc_nd aqx)) (R_nd (arc_nd apx))
  have nB : ∀ s ∈ B, s.1 ≠ s.2 :=
    nd (nd (nd (arc_nd apy) (R_nd (arc_nd aqy))) (arc_nd aqz)) (R_nd (arc_nd apz))
  have nD : ∀ s ∈ Dl, s.1 ≠ s.2 :=
    nd (nd (nd (nd (nd (arc_nd apx) (arc_nd apy)) (arc_nd apz)) (arc_nd aqx)) (arc_nd aqy)) (arc_nd aqz)
  refine (((Gev.genL (ndL_nd nA nB)).and (Gev.genL (dirL_nd nD))).and (Gev.of_ev K)).mono ?_
  rintro δ ⟨⟨g1, g2⟩, k⟩
  have hB : B.map (sh δ) = (sl (p :: y1 :: ry)).map (sh δ) ++ R ((sl (q :: y2 :: sy)).map (sh δ)) ++
      (sl (q :: z2 :: sz)).map (sh δ) ++ R ((sl (p :: z1 :: rz)).map (sh δ)) := by
    simp only [B, List.map_append, R_map_sh]
  have := ND_of_GenL g1
  rw [hB] at this
  exact k this (cr2_of_GenL g2)

end AlbertsonK

#print axioms AlbertsonK.k23G
