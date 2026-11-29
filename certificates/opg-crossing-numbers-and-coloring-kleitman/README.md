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

* `Smooth.lean`: Sadhu Lemma 4.4 wired to Pegden's `CrossingNumber`. `cost_le` (the counting half:
  `4·cost ≤ (2r+5c−4)⌊c(c+1)/4⌋` from the `ReservedImmersion` passage bounds) and
  `smoothingHyp_of_local : LocalSmoothing G r → 3 ≤ r → SmoothingHyp G r c b CrossingNumber (CrossingNumber K_r)`.
  **Remaining geometric hypothesis** `LocalSmoothing`: for any weak immersion of `K_r` (edge-disjoint
  routes) and any ordinary polygonal drawing of the path union, some drawing of `K_r` has at most
  `crossings + Σ_{x∉br} C(f x,2) + Σ_{p∈br} (⌊(r−3)/2⌋ f p + f p(f p+1)/2)` crossings (Fox–Pach–Suk,
  SoCG 2025, proof of Lemma 8; Sadhu, proof of Lemma 4.4).

* `Super.lean`: `cr_superadd`: `cr(G') + cr(R) ≤ cr(G)` for edge-disjoint `G', R ≤ G`.
* `PolyDraw.lean`: **bridge** `crossingNumber_eq : crossingNumber G = CrossingNumber G` (general
  continuous drawings of Statement.lean vs Pegden's polygonal drawings); `polyArc_isArc`, `toDrawing`
  (polygonal drawing → `Drawing` with the same crossing count).

## Remaining for Kleitman (odd case)
Polygonal Jordan separation and even intersection of closed paths are already vendored
(`PolygonalJordanSeparation`, `ClosedPolygonalPathEvenIntersections`). Next: rotation systems of good
drawings, the K_{3,2}/K_{m,2} rotation-parity lemma, then Woodall's cyclic-order-graph count for m = 5.

## Credits
Planar face machinery, Euler formula, polygonal drawings and `CrossingNumber`: Pegden's crossing-consequences
development (vendored Tablet); polygonal Jordan/Schoenflies: Begué's schoenflies-lean.

## Build
`./mk.sh KEven K33 Smooth Super PolyDraw` (LEAN_PATH in `.leanpath`).

## Module 6 (closed)
- `AlbertsonK.localSmoothing : LocalSmoothing G r`: Fox–Pach–Suk Lemma 8 surgery, proved (files Chain, Geo, Trunc, Local, Bypass, Route, AsmA–AsmE).
- `AlbertsonK.smoothing`: Sadhu's Lemma 4.4 as `SmoothingHyp G r c b CrossingNumber (CrossingNumber K_r)` for r ≥ 3, no hypothesis.
- `AlbertsonK.cr_superadd`: cr(G′) + cr(R) ≤ cr(G) for edge-disjoint subgraphs.
- Bridge for final assembly: `AlbertsonK.crossingNumber_eq : crossingNumber G = CrossingNumber G` (general continuous vs Pegden polygonal).
