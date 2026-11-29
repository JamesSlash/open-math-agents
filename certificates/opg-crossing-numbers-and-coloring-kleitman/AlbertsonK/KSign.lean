/-
# Sign identities for the local terms of the K_{2,3} parity law

Real-variable identities (signs of cross products of directions at a vertex and of the
translation `δ`), proved by sign case analysis using the Grassmann–Plücker relation.
-/
import AlbertsonK.KPert

noncomputable section

namespace AlbertsonK

/-- Sign as a Boolean. -/
def sg (x : ℝ) : Bool := decide (0 < x)

/-- Local crossing value at a common vertex (directions `a`, `b`; `ab = a × b`,
`ad = a × δ`, `bd = b × δ`). -/
def locB (ab ad bd : ℝ) : Bool := if ab = 0 then false else ((sg ad != sg ab) && (sg (-bd) != sg (-ab)))

/-- Counterclockwise cyclic order from pairwise cross products. -/
def cycB (ab bc ca : ℝ) : Bool := (sg ab && sg bc) || (sg bc && sg ca) || (sg ca && sg ab)

set_option maxHeartbeats 4000000 in
/-- **Local identity at a vertex of the 3-side** (directions `a, b, c` to the three
vertices; `b` the shared edge). -/
theorem locU (ab ac bc ad bd cd : ℝ) (hGP : ab * cd - ac * bd + ad * bc = 0)
    (had : ad ≠ 0) (hbd : bd ≠ 0) (hcd : cd ≠ 0)
    (z1 : ab = 0 → ac * bc < 0 ∧ ad * bd < 0) (z2 : ac = 0 → 0 < ab * bc ∧ ad * cd < 0)
    (z3 : bc = 0 → ab * ac < 0 ∧ bd * cd < 0) :
    (locB ab ad bd ^^ locB ac ad cd ^^ locB bc bd cd ^^ sg bd) = cycB ab bc (-ac) := by
  by_cases h1 : ab = 0
  · obtain ⟨p1, p2⟩ := z1 h1
    have hac : ac ≠ 0 := fun h => by rw [h] at p1; simp at p1
    have hbc : bc ≠ 0 := fun h => by rw [h] at p1; simp at p1
    subst h1
    rcases lt_or_gt_of_ne hac with x2 | x2 <;> rcases lt_or_gt_of_ne hbc with x3 | x3 <;>
    rcases lt_or_gt_of_ne had with y1 | y1 <;> rcases lt_or_gt_of_ne hbd with y2 | y2 <;>
    rcases lt_or_gt_of_ne hcd with y3 | y3 <;>
    first
    | (exfalso; nlinarith)
    | simp [locB, cycB, sg, x2, x3, y1, y2, y3, lt_asymm x2, lt_asymm x3, lt_asymm y1, lt_asymm y2,
        lt_asymm y3, hac, hbc, neg_pos]
  by_cases h2 : ac = 0
  · obtain ⟨p1, p2⟩ := z2 h2
    have hbc : bc ≠ 0 := fun h => by rw [h] at p1; simp at p1
    subst h2
    rcases lt_or_gt_of_ne h1 with x1 | x1 <;> rcases lt_or_gt_of_ne hbc with x3 | x3 <;>
    rcases lt_or_gt_of_ne had with y1 | y1 <;> rcases lt_or_gt_of_ne hbd with y2 | y2 <;>
    rcases lt_or_gt_of_ne hcd with y3 | y3 <;>
    first
    | (exfalso; nlinarith)
    | simp [locB, cycB, sg, x1, x3, y1, y2, y3, lt_asymm x1, lt_asymm x3, lt_asymm y1, lt_asymm y2,
        lt_asymm y3, h1, hbc, neg_pos]
  by_cases h3 : bc = 0
  · obtain ⟨p1, p2⟩ := z3 h3
    subst h3
    rcases lt_or_gt_of_ne h1 with x1 | x1 <;> rcases lt_or_gt_of_ne h2 with x2 | x2 <;>
    rcases lt_or_gt_of_ne had with y1 | y1 <;> rcases lt_or_gt_of_ne hbd with y2 | y2 <;>
    rcases lt_or_gt_of_ne hcd with y3 | y3 <;>
    first
    | (exfalso; nlinarith)
    | simp [locB, cycB, sg, x1, x2, y1, y2, y3, lt_asymm x1, lt_asymm x2, lt_asymm y1, lt_asymm y2,
        lt_asymm y3, h1, h2, neg_pos]
  have c := no3 (x1 := ab) (y1 := cd) (x2 := -ac) (y2 := bd) (x3 := ad) (y3 := bc)
    (by linarith) h1 (neg_ne_zero.2 h2) had hcd hbd h3
  rcases lt_or_gt_of_ne h1 with x1 | x1 <;> rcases lt_or_gt_of_ne h2 with x2 | x2 <;>
  rcases lt_or_gt_of_ne h3 with x3 | x3 <;>
  rcases lt_or_gt_of_ne had with y1 | y1 <;> rcases lt_or_gt_of_ne hbd with y2 | y2 <;>
  rcases lt_or_gt_of_ne hcd with y3 | y3 <;>
  simp [locB, cycB, sg, x1, x2, x3, y1, y2, y3, lt_asymm x1, lt_asymm x2, lt_asymm x3, lt_asymm y1,
    lt_asymm y2, lt_asymm y3, h1, h2, h3, neg_pos] at c ⊢

/-- **Local identity at a vertex of the 2-side** (both edges shared). -/
theorem locY (ab ad bd : ℝ) (had : ad ≠ 0) (hbd : bd ≠ 0) (z : ab = 0 → ad * bd < 0) :
    (locB ab ad bd ^^ locB (-ab) bd ad ^^ sg ad ^^ sg bd) = true := by
  by_cases h : ab = 0
  · have p := z h
    subst h
    rcases lt_or_gt_of_ne had with y1 | y1 <;> rcases lt_or_gt_of_ne hbd with y2 | y2 <;>
    first
    | (exfalso; nlinarith)
    | simp [locB, sg, y1, y2, lt_asymm y1, lt_asymm y2]
  rcases lt_or_gt_of_ne h with x | x <;> rcases lt_or_gt_of_ne had with y1 | y1 <;>
  rcases lt_or_gt_of_ne hbd with y2 | y2 <;>
  simp [locB, sg, x, y1, y2, lt_asymm x, lt_asymm y1, lt_asymm y2, h, neg_pos]

/-- **Bend identity**: the two cross terms at a bend of a translated arc. -/
theorem bendB (k A B : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) (hk : k = 0 → 0 < A * B) :
    ((if k = 0 then false else ((sg A != sg k) && (sg k != sg (-B)))) ^^
      (if k = 0 then false else ((sg k != sg B) && (sg (-A) != sg k)))) = (sg A != sg B) := by
  by_cases h : k = 0
  · have p := hk h
    rcases lt_or_gt_of_ne hA with y1 | y1 <;> rcases lt_or_gt_of_ne hB with y2 | y2 <;>
    first
    | (exfalso; nlinarith)
    | simp [sg, h, y1, y2, lt_asymm y1, lt_asymm y2]
  rcases lt_or_gt_of_ne h with x | x <;> rcases lt_or_gt_of_ne hA with y1 | y1 <;>
  rcases lt_or_gt_of_ne hB with y2 | y2 <;>
  simp [sg, x, y1, y2, lt_asymm x, lt_asymm y1, lt_asymm y2, h, neg_pos]

end AlbertsonK

#print axioms AlbertsonK.locU
#print axioms AlbertsonK.locY
#print axioms AlbertsonK.bendB
