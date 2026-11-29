# Albertson's conjecture: Kleitman's theorem and the smoothing interface

Lean 4 / Mathlib (v4.33.1). Builds against the Albertson foundations tree (`Albertson.*`, `Tablet.*`,
`Schoenflies.*`) and `AlbertsonComb`. Rules: no sorry/admit/native_decide/ofReduceBool/custom axioms;
`#print axioms` = propext, Classical.choice, Quot.sound.

Target: discharge `KleitmanHyp` (Sampling.lean): `cr(K_{5,t}) ≥ Z5(t) = 4⌊t/2⌋⌊(t-1)/2⌋`
(D. J. Kleitman, J. Combin. Theory 9 (1970); conjecture of Zarankiewicz).

## Proved
* `KEven.lean`: `kleitman_of_odd`: the odd case implies `KleitmanHyp` (vertex-deletion averaging).
* `K33.lean`: `face_deg_four` (triangle-free plane graphs have faces of degree ≥ 4; adapted from the
  vendored `FaceDegreeLowerBound`), `tf_planar_bound` (`m ≤ 2n − 4`), `cr_K33` (`1 ≤ CrossingNumber (bip A B)`
  for `|A| = |B| = 3`).

## Credits
Planar face machinery, Euler formula, polygonal drawings and `CrossingNumber`: Pegden's crossing-consequences
development (vendored Tablet); polygonal Jordan/Schoenflies: Begué's schoenflies-lean.

## Build
`./mk.sh KEven K33` (LEAN_PATH in `.leanpath`).
