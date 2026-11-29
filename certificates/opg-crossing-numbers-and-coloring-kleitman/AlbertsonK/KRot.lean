/-
# Rotation index: every cyclic order of five directions is one of the 24 tabulated rotations
-/
import AlbertsonK.KCore

namespace AlbertsonK

open KTab

/-- Black triples, in the order of `tpairs`. -/
def trip : List (ℕ × ℕ × ℕ) :=
  [(0,1,2),(0,1,3),(0,1,4),(0,2,3),(0,2,4),(0,3,4),(1,2,3),(1,2,4),(1,3,4),(2,3,4)]

def trp (t : ℕ) : ℕ × ℕ × ℕ := trip.getD t (0, 0, 0)

/-- Bits of the cyclic orders of a rank vector. -/
def rotOK (s : List ℕ) (r : ℕ) : Bool :=
  (List.range 10).all fun t =>
    bit (ovs.getD r 0) t == cycN (s.getD (trp t).1 0) (s.getD (trp t).2.1 0) (s.getD (trp t).2.2 0)

theorem rot_table : ∀ s ∈ List.permutations' [0, 1, 2, 3, 4], ∃ r < 24, rotOK s r = true := by
  decide +kernel

end AlbertsonK
#print axioms AlbertsonK.rot_table
