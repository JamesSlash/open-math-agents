# Plan: Kleitman's theorem for `KleitmanHyp` (found/Albertson/Sampling.lean)

Target (verbatim): `∀ A B : Finset V, Disjoint A B → A.card = 5 → (Z5 B.card : ℝ) ≤ CrossingNumber (bip A B)`,
`Z5 t = 4⌊t/2⌋⌊(t-1)/2⌋`, `CrossingNumber` = Tablet's polygonal crossing number.

Route (Kleitman 1970; Woodall's exposition):
1. Even from odd (cheap, ~300 lines): deleting one vertex of B and averaging (the found tree's induced-subdrawing
   bridge) gives cr(K_{5,2k+2}) ≥ (2k+2)·Z5(2k+1)/(2k) = 4k(k+1) = Z5(2k+2).
2. Odd case cr(K_{5,2k+1}) ≥ 4k² by induction, via:
   a. cr(K_{3,3}) ≥ 1 and cr(K_{5,3}) ≥ 4 (needs nonplanarity of K_{3,3} for polygonal drawings: Jordan curve theorem
      for polygons + Euler/face-counting, or a parity argument);
   b. Kleitman's parity theorem: for K_{m,n} with m, n odd, the parity of the number of crossings is the same for all
      good drawings (needs crossing-parity invariance under edge moves: the core topology);
   c. the counting step from the antipodal/rotation-system argument.
3. Prerequisites missing from Mathlib/Tablet: polygonal Jordan curve theorem with an interior/exterior parity, an
   edge-move/homotopy invariance of the crossing count mod 2, and a reduction to good drawings (Tablet's
   NoAdjacentMinimalDrawing helps here).

Size estimate: 15–30k lines (months), dominated by 2a–2b. Recommendation: keep `KleitmanHyp` as an explicit hypothesis,
or narrow it to the odd case plus step 1. Not started.
