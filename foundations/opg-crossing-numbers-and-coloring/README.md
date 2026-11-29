# Albertson's conjecture: crossing-number foundations (work in progress)

Foundations for a full Lean proof of Albertson's conjecture against the corrected statement
of PR lefttosolve2/open-math-agents#58236 (Lean / Mathlib `v4.33.1`, the repository pin).
Not a submission: the upstream repository only accepts single Mathlib-only proof files, so this
multi-module development will be inlined into the final proof file once complete.

## What is kernel-checked here

`Albertson/PlanarBridge.lean`, with `#print axioms` = `[propext, Classical.choice, Quot.sound]`:

| Theorem | Statement |
|---|---|
| `isDrawing_of_crossings_eq_empty` | a crossing-free `Drawing` (continuous injective arcs) is a plane graph in the sense of `schoenflies-lean` |
| `exists_ordinary_of_crossings_eq_empty` | a crossing-free `Drawing` yields a crossing-free polygonal `OrdinaryPolygonalDrawing` (via Begué's polygonal redrawing lemma) |
| `edge_bound_of_crossingCount_eq_zero` | connected, `n ≥ 3`, crossing-free drawing ⇒ `|E| ≤ 3n − 6` |
| `K5_crossingCount_ne_zero` | `K₅` has no crossing-free drawing |
| `crossingNumber_K5` | `crossingNumber (⊤ : SimpleGraph (Fin 5)) = 1` |

`Albertson/EulerBound.lean`, same axioms:

| Theorem | Statement |
|---|---|
| `planar_edge_bound` | `n ≥ 3`, crossing-free drawing ⇒ `|E| ≤ 3n − 6` (no connectivity assumption) |
| `edge_card_le_crossingCount_add` | every drawing: `|E| ≤ crossingCount D + (3n − 6)` |
| `crossingNumber_ge_euler` | `|E| − (3n − 6) ≤ cr(G)` for `n ≥ 3` |

`Tablet/CrossingLemma.lean` (Pegden's theorem, backported), same axioms:

| Theorem | Statement |
|---|---|
| `CrossingLemma` | `e ≥ 4n`, `n ≥ 1` ⇒ `e³/(100 n²) ≤ CrossingNumber G`, where `CrossingNumber` is Pegden's minimum over *ordinary polygonal* drawings (adjacent-edge crossings removed inside Pegden's development) |

`Albertson/Planarize.lean`, same axioms: `isDrawing_planar` (cutting every arc at the vertex and crossing points gives a plane multigraph `planarGraph D` in the sense of `schoenflies-lean`) and `exists_polygonal_planarization` (it has a polygonal plane redrawing, by Begué's lemma).

`Tablet/PolygonalReplacementForGeometricArcs.lean` (Pegden, backported), same axioms: every drawing with straight-segment / circular-arc edges (`GeometricArcDrawing`, touchings and multiple points allowed) has an ordinary polygonal drawing with at most `Σ_p C(k_p, 2)` crossings.

`VENDORED-MODULES-NEEDED.txt` lists the 579 Tablet modules the crossing-lemma chain imports (closure of `CrossingLemma` and `PolygonalReplacementForGeometricArcs`, about 6.1 MB).

Not yet done: the bridge from Pegden's `CrossingNumber` to our `crossingNumber` (polygonal approximation of an arbitrary `Drawing` without increasing the crossing count).

`Albertson/Statement.lean` is the corrected statement (without `main`); `Albertson/Regression.lean`
is the Phase 1 regression file (cr(K₄) = 0, cr(K₅) ≤ 1, finiteness, attainment, monotonicity).

No file in the package (Schoenflies 44 + Tablet 495 + Albertson modules, ~133k lines) contains `sorry`, `admit`,
`native_decide`, `implemented_by`, `extern`, `unsafe` or an `axiom` declaration.

## Third-party code (Apache-2.0, attribution preserved)

* `Schoenflies/` — Álvaro Begué, *schoenflies-lean*,
  https://github.com/alonamaloh/schoenflies-lean @ `05a43d29cde026618777db3d4e4316204ccca237`
  (Lean v4.32.2). The import closure of `Schoenflies.Graph.Redrawing` and
  `Schoenflies.PolyArcRealize` (44 modules). Backport to v4.33.1: one proof line,
  see `BACKPORT-schoenflies.diff`. License: `Schoenflies/LICENSE`.
* `Tablet/` — Wesley Pegden / Trellis, *crossing-consequences*,
  https://github.com/wpegden/crossing-consequences @ `8769d142033fce042f502bf2857afb6b1375b5c3`
  (Lean v4.30.0-rc2). The import closures of `Tablet.CrossingLemma` and `Tablet.PolygonalReplacementForGeometricArcs` (579 modules: Euler's formula,
  `m ≤ 3n − 6`, adjacent-crossing removal, crossing lemma). Backport to v4.33.1: ~90 local proof
  repairs in 57 files for Mathlib renames (`isBridge_iff`, `ReflTransGen.symmetric`, `SortedLT`, `Set`-as-predicate
  `dsimp` behaviour, `PiLp.inner_apply` normal form, `Metric.mem_sphere` simp normal form, `List.getElem_reverse` index casts), no statement changes; see
  `BACKPORT-tablet.diff`. License: `Tablet/LICENSE`.

## Build

```sh
lake exe cache get
lake build Albertson.PlanarBridge Albertson.EulerBound
```

## PolyFamily (step C1)
`Albertson/PolyFamily.lean`: `exists_polyFamily` glues the polygonal pieces of the planarization
(Begué's polygonal redrawing) into one simple polygonal arc per edge, oriented between the
vertex images; two arcs meet only at common vertices, and a common non-vertex point is a
crossing of the original drawing. Axioms: propext, Classical.choice, Quot.sound.

## Corner cutting (step C2, geometry)
`Albertson/CornerCut.lean`, `Albertson/CornerCut2.lean`: segment geometry of a polygonal
family, a radius `ρ` small against all vertex/segment distances (`exists_good`), cut points,
S-pieces and corner chords. `ri_disj`: open pieces meet only as chords of two different arcs
at a common corner; `cr_sub`: distinct closed pieces meet in at most one point (chords via
three distinct concyclic points being affinely independent).
`Albertson/CornerCut3.lean`, `Albertson/CornerCut4.lean`: the subdivided graph `G'`
(cut points as new vertices), its straight-line `GeometricArcDrawing` (`geo`), the
subdivision structure (`subdiv`), and `noSelfCross` (Pegden's strong replacement of `geo`
has no self-crossing subdivided edges).

## Bridge: the crossing lemma for our `crossingNumber` (complete)
`Albertson/Bridge.lean`:
* `PF.localPairCount_le`: local pair count of the straight-line drawing ≤ `crossingCount D`.
* `exists_ordinary_le`: every `Drawing G` yields an `OrdinaryPolygonalDrawing G` with no more crossings.
* `CrossingNumber_le_crossingNumber`: Pegden's `CrossingNumber G ≤ crossingNumber G`.
* `crossingNumber_ge_cubic`: for `n ≥ 1`, `m ≥ 4n`: `crossingNumber G ≠ ⊤` and
  `m³ / (100 n²) ≤ crossingNumber G`.
All depend only on `propext, Classical.choice, Quot.sound` (`#print axioms` in the file).
Crossing lemma and polygonal replacement: Pegden / Trellis crossing-consequences; polygonal
redrawing: Begué's schoenflies-lean. Import closure (VENDORED-MODULES-NEEDED.txt): ~7.4 MB,
over the 4096 KiB single-file cap; pruning/minification not done yet.

## Module 3: sampling and averaging (`Albertson/Sampling.lean`)
These rest on `crossing_profile`, which takes an optimal drawing with no adjacent crossings (Pegden's `NoAdjacentMinimalDrawing`) and assigns each crossing its pair of vertex-disjoint edges. Every subgraph's crossing number is at most the number of crossings whose edge pair it keeps.
- `sampling_lemma` is Sadhu's Lemma 2.3. If every `s`-vertex induced subgraph satisfies `a·m_S − b(s−2) ≤ cr`, then `a·m·(n−2)(n−3)/((s−2)(s−3)) − b·n(n−1)(n−2)(n−3)/(s(s−1)(s−3)) ≤ cr(G)`.
- `cq_bound` is (2.5): `cr(K_q) ≥ q(q−1)(q−2)(q−3)(q−7)/(80(q−6))` for `q ≥ 7`.
- `kct_bound` is Lemma 2.7: `cr(K_{c,t}) ≥ (c(c−1)/5)⌊t/2⌋⌊(t−1)/2⌋` for `c ≥ 5`.

Kleitman's theorem `cr(K_{5,t}) = Z(5,t)` is **not** proved here. It enters `cq_bound` and `kct_bound` only as the explicit hypothesis `KleitmanHyp`, not as an axiom. All three theorems depend only on `[propext, Classical.choice, Quot.sound]`.

## k-planar peeling (`Albertson/KPlanar.lean`)
- `peel`: if `a·m − b(n−2) ≤ cr` holds for all graphs on `V`, `k`-planar graphs satisfy `m ≤ c(n−2)`, and `a ≤ k+1`, then `cr ≥ (k+1)m − ((k+1−a)c+b)(n−2)`.
- `density0` (proved): `m ≤ 3(n−2)` for a crossing-free drawing. It uses Pegden's `ConnectedPlanarEdgeBound` per component.
- `cr_ge_m_sub` (proved): `cr ≥ m − 3(n−2)`.
- `bk4b_of`: Büngener–Kaufmann Thm 4(b), `cr ≥ 5m − (203/9)(n−2)`. It is conditional on BK 4(a) and Ackerman's 4-planar density, which are explicit hypotheses `KPlanarDensity`, not axioms.
- `chain_of'`: the 1- to 4-planar densities (hypotheses) give `cr ≥ 5m − (47/2)(n−2)`.

## Planarization toward k-planar densities (in progress)
- `PlaneCharge.plane_charge`: on a connected plane graph (Pegden's `PlaneFaceData`) with real and dummy vertices and no dummy–dummy edges, `4·e_RR + 6·e_RD + 32 ≤ 16·|V|`. The proof is face discharging plus Euler.
- `CutPiece`: segment and relative-interior facts for Pegden's `PolygonalArcPointCutData`.
- `Resolve.drawing`: resolving one crossing `x` of two vertex-disjoint edges gives an ordinary polygonal drawing on `Option W`. The new vertex is placed at `x`, the two edges are split into four pieces, and the crossing set becomes `crossingSet.erase x`.
- `Density1.density1` (proved): the **1-planar density** `m ≤ 4(n−2)`, for drawings without adjacent crossings. Crossings are resolved one at a time (`Resolve.drawing`); the quantity `4·e_RR + 6·e_RD − 16|V|` is invariant, and `plane_charge` bounds it at the end. `KPlanarDensity` quantifies over **good** drawings: no adjacent crossings (`adjacentEdgeCrossingCount = 0`) and lens-free (`KPlanar.LensFree`). `peel` supplies both from a crossing-minimal drawing (`NoAdjacentMinimalDrawing` and `GoodDrawing.lens_free`).
- `Density1.cr_ge_two_m` (proved): `cr ≥ 2m − 7(n−2)`. `chain_of''` needs only the 2-, 3- and 4-planar densities.

## Good-drawing normalisation (`Albertson/Unresolve.lean`, `Albertson/GoodDrawing.lean`; closes audit gap G1)
- `Unresolve.drawing`: glue the four pieces at the dummy vertex of an adjacent-crossing-free drawing of the resolved graph back into the two original edges. The crossing set becomes `insert (dummy point) crossingSet`.
- `GoodDrawing.minimal_no_adj`: in a crossing-minimal drawing, adjacent edges do not cross (from Pegden's `AdjacentEdgeTailFreeReroute`).
- `GoodDrawing.lens_free` / `KPlanar.lens_free_card`: in a crossing-minimal drawing, two distinct edges cross at most once. Proof: resolve one crossing, so the second becomes an adjacent crossing; reroute it; unresolve. This gives fewer crossings than the minimum.
- `KPlanar.exists_good_minimal`: every graph has a crossing-minimal good drawing.

## Full planarization of good drawings (`Albertson/PlanarizeGood.lean`)
- `good_resolve`: resolving a crossing of a good drawing (no adjacent crossings, pairs cross at most once) gives a good drawing.
- `degree_some` / `degree_none`: after resolution, old vertices keep their degree and the new vertex has degree 4.
- `planarize`: a good drawing with `N` crossings becomes a plane drawing (empty crossing set) of a graph on `|W| + N` vertices. Original vertices keep their degrees and new vertices have degree 4. `planar_edges` gives `|E(P)| = m + 2N`.
- `planarize_minimal`: the same for a crossing-minimal drawing of any graph, with `N = CrossingNumber G`.

## Face charging infrastructure (`Albertson/OrbitCharge.lean`, `Albertson/PieceTrack.lean`)
- `OrbitCharge.orbit_charge`: on a connected plane graph whose dummy vertices have degree 4, `Σ_O (|O| + v(O) − 4) ≤ 4·n_real − 8`. The sum runs over orbits of Pegden's face successor, which is enough for discharging (`faces_le_orbits`).
- `PieceTrack.planarize_track`: planarization of a good drawing that tracks which original edge owns each piece. Each edge `g` splits into exactly `1 + #crossings(g)` pieces. Real vertices see each incident edge once. Every dummy vertex carries two pieces each of two distinct, vertex-disjoint edges. `pieces_le`: a k-planar edge splits into at most `k+1` pieces.

## Rotation systems (backport to Pegden's face data)
`PlaneFaceData` (and the vertex-star and sector data it is built from) now has the field `clockwiseNext_transitive`: the clockwise order of darts at each vertex is a single cycle. This is proved in `Tablet/CyclicAngleSuccessorTransitive.lean` from the angle-based construction and threaded through the existing constructors. The changes are listed in `BACKPORT-tablet.diff`.

## Face chords and edge-maximal drawings (`Albertson/Chord.lean`)
- `chord_arc`: two distinct vertices that are accessible from a face can be joined by a polygonal arc whose relative interior lies inside the face.
- `insertChord`: adds that arc as a new edge `uv` of `G ⊔ edge u v`, leaving the crossing set unchanged. `insert_good` and `insert_kplanar` show the drawing stays good and k-planar.
- `exists_edge_maximal`: every good k-planar drawing extends to an edge-maximal one, meaning no face sees two non-adjacent vertices. The supergraph has the same vertices and the same crossings.
- `density_of_maximal`: an edge-density bound for edge-maximal drawings implies the same bound for all good k-planar drawings.
- `kdensity_of_maximal`: to prove `KPlanarDensity V k c` it suffices to prove the bound for edge-maximal good drawings.

## Segment-to-face lemma (`Albertson/FaceAccess.lean`)
- `access_head` / `access_tail`: in a plane drawing, both the head and the tail of a dart can be reached from the dart's left face by a straight segment. The segment ends at a point of Pegden's clockwise sector, chosen off the lines through the germs; lines have Lebesgue measure zero.
- `PieceTrack.PState` now also records that real vertices keep their positions (`vp_real`) and that the drawn point set is unchanged (`img`, via `image_resolve`). So the faces of the planarization are exactly the faces of the original drawing.
- `face_real_adj`: in an edge-maximal drawing, two real vertices on a common face of the planarization are equal or adjacent.

## Clean drawings and the extremal choice (`Albertson/Clean.lean`)
- `Clean D`: every crossing is a proper X in the open interior of non-parallel segments, so there are no touchings at bends.
- `clean_of`: Pegden's crossing-disk cleanification (`OrdinaryLabeledCrossingDiskCleanification`) keeps a drawing good and k-planar and never adds crossings. Its injective provenance map sends each new crossing to an old crossing of the same two edges.
- `exists_extremal`: from any good k-planar drawing of `G` we get a supergraph `G'` on the same vertices with the most edges among such supergraphs, and a drawing of `G'` that is clean, edge-maximal and crossing-minimal among good k-planar drawings of `G'`.

## Alternation at crossings (`Albertson/Alternation.lean`)
In a plane planarization of a clean drawing, the clockwise rotation at a dummy vertex alternates between the two crossing edges (`alternation`). For this we exposed two more facts from Pegden's angle construction as `PlaneFaceData` fields: germ rays are distinct, and if the next germ is the opposite ray the sector between them is a half-disk (new `Tablet/AntipodalNextHalfPlane.lean`, threaded like `clockwiseNext_transitive`; see BACKPORT-tablet.diff). The 2-planar density uses a local discharging scheme (rules R1–R3 in PLAN.md). It is a simplification in the spirit of Pach–Tóth's and Binucci et al.'s (arXiv 2308.13401, Thm 4) discharging proofs, and credit for the method goes to them.

## 2-planar density (`Albertson/Discharge2.lean`, `Albertson/Density2.lean`), proved
`Density2.density2 : KPlanarDensity V 2 5` holds for every graph with a drawing in which adjacent edges do not cross, two edges cross at most once, and every edge has at most two crossings: `m ≤ 5(n−2)`.

The proof goes in four steps:
1. Cleanify the drawing (Pegden).
2. Planarize it with piece tracking.
3. Discharge on the successor orbits of Pegden's face data with three local rules:
   - 0-real triangles take 1/3 per side;
   - 1-real triangles take 2/5 across their dummy–dummy side;
   - DDD corners take 1/5 from the opposite corner.
4. Close with the Euler orbit charge.

The local discharging is a simplification in the spirit of the discharging proofs of Pach–Tóth and of Binucci, Büngener, Di Battista, Didimo, Dujmović, Hong, Kaufmann, Liotta, Morin and Tappini ("Min-k-planar drawings of graphs", arXiv 2308.13401, Thm 4). Credit for the method goes to them.

`Density2.chain_of'''` is the density chain with the 0-, 1- and 2-planar inputs discharged. #print axioms: propext, Classical.choice, Quot.sound.

Sanity checks (`Albertson/Sanity2.lean`):
- `K3_instance`: a real drawing of `K₃` meets every hypothesis of `KPlanarDensity · 2 ·`, and `density2` applies to it.
- `cr_ge_three_m`: `cr(G) ≥ 3m − 12(n−2)` for every simple graph with `n ≥ 3`, with no hypotheses (`density2` used through `peel`, whose crossing-minimal drawings supply the good-drawing hypotheses). `chain_of'''` passes `density2` to `peel` with the constant 5 unchanged.

Scope: `KPlanarDensity` quantifies over *good* drawings (adjacent edges do not cross, two edges cross at most once). That is all the peel needs, since it only ever applies the density to crossing-minimal drawings. The statement "every graph with *some* 2-planar drawing has `m ≤ 5(n−2)`" would also need a redrawing that removes bad crossings without breaking 2-planarity. That is not formalized and not needed for the chain.

## Saturated drawings (`Albertson/Saturate.lean`), proved
A simple-graph saturation layer for the 3-planar density, the 4-planar density and BK 4(a). `Saturated D` means: any two distinct vertices accessible from a common face are joined by an *uncrossed* edge. This is the simple-graph form of the "maximally dense, crossing-minimal" drawings of Ackerman and Büngener–Kaufmann, and of the "filled" drawings of Goetze–Hoffmann–Rutter–Ueckerdt without parallel edges.

The layer has five parts:
- `delD`: delete edges from a drawing.
- `exists_reroute`: redraw a crossed edge whose ends see a common face as an uncrossed chord, so the drawing has fewer crossings.
- `exists_saturated`: by lexicographic induction (non-edges, then crossings), every good k-planar drawing extends to a saturated good k-planar drawing of a supergraph.
- `kdensity_of_saturated`: the density reduction.
- `face_real_sat`: the planarization-face form of saturation.

It builds on `Albertson/Chord.lean`. #print axioms: propext, Classical.choice, Quot.sound.
