/-
Generic consequences of a fully checked certificate.
-/
import AlbertsonCert.NoKS

namespace AlbertsonCert

/-- What a checked certificate gives at a point: the point lies in a leaf box whose guards hold
and whose test polynomial(s) are positive there; for clique leaves, the test selected by the
paper's index rule is among them. -/
def PointCert (kn kd : ℕ) (L : Box × Witness) (ρ β x : ℝ) : Prop :=
  L.1.Mem ρ β x ∧ primAvail L.1 L.2.tag ∧ legal L.1 L.2 ∧
  (L.2.kind = .F → 0 < ordinaryPoly L.2.p (bkFloor kn kd L.2.p) (mu L.2.tag ρ β x) ρ x) ∧
  (L.2.kind = .C → ∃ j, IndexRule L.2.p L.2.q j ρ β x ∧
    0 < cliquePoly j L.2.p L.2.q (bkFloor kn kd (L.2.p + L.2.q)) (mu L.2.tag ρ β x) ρ β x)

theorem pointCert_of_check (kn kd : ℕ) (L : Box × Witness) (h : leafCheck kn kd L = true)
    (ρ β x : ℝ) (hm : L.1.Mem ρ β x) : PointCert kn kd L ρ β x := by
  obtain ⟨hp, hl, hpos⟩ := leafCheck_sound kn kd L h
  refine ⟨hm, hp, hl, fun hk => ?_, fun hk => ?_⟩
  · have := hpos ρ β x hm
    unfold leafPos at this
    rw [hk] at this
    exact this
  · have := hpos ρ β x hm
    unfold leafPos at this
    rw [hk] at this
    have hl' := hl
    unfold legal at hl'
    rw [hk] at hl'
    obtain ⟨j, hj, hr⟩ := exists_mode L.1 L.2.p L.2.q hl'.1 hl'.2.1 ρ β x hm
    exact ⟨j, hr, this j hj⟩

/-- A checked certificate covers the root box. -/
theorem cert_cover (kn kd : ℕ) (t : CTree)
    (h : (leavesOf rootBox t).all (leafCheck kn kd) = true) (ρ β x : ℝ)
    (hr : rootBox.Mem ρ β x) : ∃ L ∈ leavesOf rootBox t, PointCert kn kd L ρ β x := by
  obtain ⟨L, hL, hm⟩ := leavesOf_cover t rootBox ρ β x hr
  exact ⟨L, hL, pointCert_of_check kn kd L (List.all_eq_true.mp h L hL) ρ β x hm⟩

/-- Same, for certificates checked with the Kostochka–Stiebitz-free guard. -/
theorem cert_cover_NK (kn kd : ℕ) (t : CTree)
    (h : (leavesOf rootBox t).all (leafCheckNK kn kd) = true) (ρ β x : ℝ)
    (hr : rootBox.Mem ρ β x) :
    ∃ L ∈ leavesOf rootBox t, GallaiOK L.1 L.2.tag ∧ PointCert kn kd L ρ β x := by
  obtain ⟨L, hL, hm⟩ := leavesOf_cover t rootBox ρ β x hr
  have hc := List.all_eq_true.mp h L hL
  simp only [leafCheckNK, Bool.and_eq_true] at hc
  exact ⟨L, hL, gallaiCheck_sound _ _ hc.1, pointCert_of_check kn kd L hc.2 ρ β x hm⟩

end AlbertsonCert
