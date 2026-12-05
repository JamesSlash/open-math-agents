# Albertson Phase 1 (statement fix) — state
- Corrected statement: work/opg-crossing-numbers-and-coloring.lean (lint OK, compiles, 1 sorry = main)
- Regression proofs: work/Regression.lean (all kernel-checked; axioms propext/Classical.choice/Quot.sound)
- Build: fc/ = formal-conjectures @9097e2f9 (Lean v4.33.1, Mathlib v4.33.1); statement copied to fc/OMAStatements/S_opg_crossing_numbers_and_coloring.lean
  cd fc && PATH=$HOME/.elan/bin:$PATH lake env lean ../work/Regression.lean
- PR: https://github.com/lefttosolve2/open-math-agents/pull/58236 (branch JamesSlash:statement-fix-opg-crossing-numbers-and-coloring)
- Companion: https://github.com/JamesSlash/open-math-agents/blob/albertson-regression/regression/opg-crossing-numbers-and-coloring/Regression.lean
- Blocked: cr(K5) >= 1 needs topological K5 nonplanarity -> Jordan curve theorem (not in Mathlib v4.33.1; out-of-Mathlib Lean proofs: rkirov/jordan_pick, alok/JordanCurveTheorem on Lean v4.35)
- Related open PR #15854 (@Dugongue) with a similar definition.

# Phase 3 foundations (2026-11-28, executor)
- Project: /workspace/albertson/found (lake project, mathlib = path ../fc/.lake/packages/mathlib, v4.33.1)
  build: cd found && PATH=$HOME/.elan/bin:$PATH lake build Albertson.PlanarBridge Albertson.EulerBound
- Vendored+backported: Schoenflies/ (Begué schoenflies-lean @05a43d29, closure of Graph.Redrawing + PolyArcRealize, 44 mods, 1-line fix)
  Tablet/ (Pegden crossing-consequences @8769d142, closure of ConnectedPlanarEdgeBound, 341 mods, ~30 fixes) — diffs in pkg/.../BACKPORT-*.diff
- Proved (std axioms): Albertson/PlanarBridge.lean: isDrawing_of_crossings_eq_empty, exists_ordinary_of_crossings_eq_empty,
  edge_bound_of_crossingCount_eq_zero, K5_crossingCount_ne_zero, crossingNumber_K5 (= 1).
  Albertson/EulerBound.lean: planar_edge_bound, edge_card_le_crossingCount_add, crossingNumber_ge_euler.
- Pushed: JamesSlash/open-math-agents branch albertson-foundations (commits 51dfe18, e81096a) under foundations/opg-crossing-numbers-and-coloring/
- Next: G2 with crossings (planarize at crossing points -> Begué polygonal_redrawing on multigraph -> local chord surgery to general position)
  -> bridge to Tablet OrdinaryPolygonalDrawing -> Pegden CrossingLemma (closure 495 mods/115k lines, not yet backported).
  Own averaging proof needs good drawings (adjacent crossings survive w.p. p^3) -> only cr >= m^2/(12n) without G1.

## Phase 3b (Nov 29 ~00:30 COT)
- Box was replaced at ~00:14: .lake builds lost; re-ran `lake exe cache get` in fc. Source fixes in found/Tablet survived.
- Logs now in /workspace/albertson/logs (not /tmp). Building Tablet.CrossingLemma -> logs/tablet5.log.
- Fixed so far (Crossinglemma closure): sphere simpa (+dist_eq_norm), union simpa (+Set.union_def, or_assoc), getElem_reverse blocks (rfl-cast h1 + congr 1 + omega), prefixPiece match (try dsimp only), convert..ring -> nlinarith.
- 01:10 COT: Tablet.CrossingLemma builds on v4.33.1; axioms [propext, Classical.choice, Quot.sound]. Pushed 8f68d04 to albertson-foundations (diff: 57 files patched). Next: G2 polygonal approximation with crossings, then bridge to our crossingNumber.
- ~03:00 COT: pushed 358a30c (Albertson/Planarize.lean: isDrawing_planar, exists_polygonal_planarization) and c7c8000 (Pegden PolygonalReplacementForGeometricArcs closure backported, 579 Tablet modules; VENDORED-MODULES-NEEDED.txt).
- Plan for rest of G2/bridge:
  C. From the polygonal planarization build G' = subdivision of G (vertices: V ⊕ bend points), straight segments,
     with each pass of an edge through a crossing point c replaced by a chord of a small circle at c.
     Then GeometricArcDrawing G' with localPairCount ≤ crossingCount D (pairs of chords meet ≤ once).
  D. Pegden ⇒ OrdinaryPolygonalDrawing G' with ≤ that many crossings. Need from Pegden internals
     (OrdinaryDrawingFromAssemblies: crossings lie in local chains of disks at original intersection points)
     that segments of the same G-edge path do not cross.
  E. Concatenate paths ⇒ OrdinaryPolygonalDrawing G, same crossing set. Then CrossingNumber G ≤ crossingNumber G
     and CrossingLemma gives the cubic bound for our crossingNumber.
- Smoothing.lean (step E) kernel-checked: Subdivision.smoothing.
- C1 PolyFamily.lean done 01:52
- C2 geometry CornerCut/CornerCut2 done 02:02
- CornerCut3/4 (geo, subdiv, noSelfCross) done 02:08; next: count + Bridge
- Bridge DONE 02:11: crossingNumber_ge_cubic axioms clean

## BK Theorem 4(b) scope (written 2026-11-29, America/Bogota)
Source: Büngener–Kaufmann, arXiv:2409.01733v2 (JGAA 29(3) 2025). The arXiv version labels it Thm 6/3.9; the JGAA version labels it Thm 4. The proof is in §5.
**Structure of the proof of (b):**
- If m ≤ 6(n−2), use (a).
- Otherwise, take a crossing-minimal drawing and repeatedly delete the edge with the most crossings until 6(n−2) edges remain. Each deleted edge has ≥5 crossings because 4-planar ⇒ m ≤ 6(n−2) (Ackerman).
- So cr ≥ 5(m−6(n−2)) + (a) at 6(n−2) = 5m − 203/9 (n−2).
- **DONE as `KPlanar.bk4b_of`** (generic `peel` lemma, with (a) and Ackerman as explicit hypotheses).

**Dependencies of (a)** (cr ≥ 37/9 m − 155/9 (n−2)):
- D1. PRTT linear bound cr ≥ 7/3 m − 25/3 (n−2) [PRTT06]. It needs densities 0..3: 3, 4, 5, 5.5 (n−2). Ours: `chain_of` gives the peeling version from the densities. PRTT's 7/3 needs their extra refinement.
- D2. BK Thm 1: a 2-planar F5²-free drawing has m ≤ (13/3)(n−2)-type bound (discharging).
- D3. BK Thm 3: a 3-planar F6³-free drawing has m ≤ 5(n−2). Discharging Steps 1–7, Props 12–20, ~10 pp.
- D4. Props 21–23: auxiliary triangulation H with properties (1)–(5); counts c_pent/c_hex; discharging for m4 ≤ m3 + c_hex + 4m0 + 2c△ (App. B).
- D5. Ackerman: 4-planar ⇒ m ≤ 6(n−2) (DCG 2019, ~25 pp discharging).
- D6. Common infrastructure for all of D1–D5:
  - planarization of a k-planar drawing (crossings → degree-4 dummy vertices);
  - faces, face sizes and Euler charge for possibly disconnected or non-2-connected plane graphs;
  - "0-/1-/2-faces", lenses, homotopic parallel edges (the densities are proved for drawings of multigraphs without homotopic edges; our setting only needs simple graphs, but the proofs pass through multigraphs);
  - reduction from arbitrary drawings to drawings where adjacent edges don't cross and pairs cross at most once.

**What Pegden's Tablet already has:**
- Euler formula (`ConnectedEulerFormula`), `FaceDegreeLowerBound`, `ConnectedPlanarEdgeBound` (m ≤ 3n−6, connected), and face/dart machinery (`DrawingFaceComponent`, `DartSuccessorPreservesFace`, `EveryFaceIncidentDart`).
- `LinearCrossingInequality` (m − 3n ≤ cr), edge deletion (`OrdinaryPolygonalDrawingDeleteEdges`), induced subdrawings, `NoAdjacentMinimalDrawing`.
- **Nothing** k-planar for k ≥ 1, no planarization with dummy vertices, no discharging.

**Done now** (Albertson/KPlanar.lean, axioms clean):
- `edgeCrossings`, `IsKPlanar`, `KPlanarDensity` (hypothesis type).
- `delete_heavy`, `peel` (generic peeling), `density0` (proved, non-connected 3(n−2)), `cr_ge_m_sub`.
- `chain_of`/`chain_of'` (densities 1–4 ⇒ cr ≥ 5m − 47/2 (n−2)).
- `bk4b_of`.

**Plan and size estimates (Lean lines):**
1. Planarization: ordinary drawing → plane graph on V ⊕ crossings, with face structure reusing Tablet faces. 4–8k.
2. 1-planar density 4(n−2): charging on planarization, the shortest discharging. 2–4k. This is the next reusable target.
3. 2-planar 5(n−2) and 3-planar 5.5(n−2) [PRTT]. 8–15k each.
4. Ackerman 4-planar 6(n−2). 20–40k.
5. BK Thm 1 and Thm 3, plus Props 21–23. 25–45k.
6. Assembly of (a): 1–2k. (b) is done given (a) and 4.
Total ≈ 70–130k lines, consistent with the audit's "extreme" rating. Recommendation: carry D5 and BK(a) as explicit hypotheses (already in this form in `bk4b_of`) and spend effort on step 1 (planarization) and step 2, which are reusable.
Caveat: `KPlanarDensity` quantifies over all ordinary polygonal drawings. `peel` only applies it to optimal no-adjacent-crossing drawings, so it could be weakened to that class if a source theorem needs it.
- 02:27 pushed 8cdfeb3 (Module 3: Sampling) and 7298074 (KPlanar). Module 6 not started.
- 02:47 1-planar density proved (Density1.lean); pushing.

### Status at the planarization checkpoint (America/Bogota)
- Done and kernel-checked: plane discharging (`PlaneCharge`), arc cutting (`CutPiece`), single-crossing resolution (`Resolve.drawing`), and the **1-planar density** `m ≤ 4(n−2)` (`Density1.density1`). This gives `cr ≥ 2m − 7(n−2)` with no hypotheses.
- Next, for the 2- and 3-planar densities (PRTT):
  1. **Lens removal.** In a crossing-minimal drawing, two edges cross at most once. This is needed so that repeated `Resolve` steps stay inside simple graphs: after a lens is resolved, the two pieces share the new vertex. Pegden's `BigonReroute` covers only adjacent edges; the non-adjacent lens swap is new surgery. Estimate: 3–6k lines.
  2. **General planarization by iterating `Resolve`.** Track real and dummy vertices and the "edge segment" structure (an RR edge with j crossings becomes a path of j+1 pieces). This mostly generalizes `charge_bound`. Estimate: 1–2k.
  3. **Face charging on the planarization.** Use `ch(f) = |f| + v(f) − 4` with `Σ ch = 4n − 8`. The targets are `ch'(f) ≥ (2/c)·v(f)`: 2/5 for 2-planar, 4/11 for 3-planar.
     - PRTT's discharging needs local structure: 0-triangles, and the lens-free and adjacency-free properties.
     - It also needs "maximal density" redrawing arguments, or else a proof that avoids them.
     - Pegden's `PlaneFaceData` gives faces and the successor permutation; the face boundary walks (successor orbits) still need to be connected to real vertices.
     - Estimate: 8–15k lines per density.
  4. **PRTT linear bound** `7/3 m − 25/3 (n−2)`. This is peeling with densities 3, 4, 5, 5.5 plus PRTT's refinement. Estimate: 1–2k after step 3.
- 02:56 **Blocker 1 DONE** (Unresolve.lean, GoodDrawing.lean; axioms clean): `GoodDrawing.minimal_no_adj`, `lens_free` (minimal ⇒ two edges cross ≤ once), `lens_free_card`, `exists_good_minimal` (closes audit G1). No new surgery: resolve x, Pegden's AdjacentEdgeTailFreeReroute at y, NoAdjacentMinimalDrawing, then `Unresolve.drawing` (glue the 4 pieces back at the dummy vertex; cr ≤ cr(D*)+1).
- 03:01 **Blocker 2 DONE** (PlanarizeGood.lean; axioms clean): `Good`, `good_of_minimal`, `good_resolve` (resolution preserves goodness), `degree_some`/`degree_none` (old degrees kept, new vertex degree 4), `planarize` (good drawing with N crossings → plane drawing, |W'| = |W|+N, degrees kept, new vertices degree 4), `planar_edges` (|E(P)| = m + 2N), `planarize_minimal`.
- Blocker 3 remaining needs: (i) charge identity Σ_f(|f|+v(f)−4)=4n−8 from Pegden PlaneFaceData + Euler (connected case; disconnected via components); (ii) per-piece tracking (owner map P-edge → G-edge, k-planar ⇒ ≤k+1 pieces) and face-boundary walks; (iii) PRTT/Pach–Tóth local discharging (0-triangles etc.). (iii) is the bulk (8–15k lines/density).
- 03:13 **Blocker 3 parts 1+2 DONE** (axioms clean). OrbitCharge.lean: `faces_le_orbits`, `orbit_charge` (Σ_O(|O|+v(O)−4) ≤ 4n_R−8 over successor orbits; discharging can be orbit-local). PieceTrack.lean: `PState` invariants, `PState.step`, `planarize_track` (pieces of g = 1+cr(g); real vertices see each incident G-edge once; dummies carry 2+2 pieces of two distinct vertex-disjoint G-edges), `pieces_le` (k-planar ⇒ ≤ k+1 pieces).
- Obstacle for discharging: Pegden's PlaneFaceData exposes clockwiseNext only abstractly (no link to germ angles), so "at a crossing the rotation alternates e,f,e,f" is not derivable from its fields; only via successor_clockwise_sector + local disk geometry. Also Pegden crossings may be touchings at bend points.
- 03:15 2-planar discharging analysis (orbit charge, target ch' ≥ 2/5·v):
  * Only deficient orbits: T0 (3 dummies, −1) and T1 (1 real + 2 dummies, deficit 2/5); L≥4 or (L=3,v≥2) are fine.
  * T0: by 2-planarity the 3 sides lie on 3 distinct edges, each = real–x–y–real. With a SINGLE-CYCLE rotation at each dummy (no alternation needed) the orbit across each side has pattern real→dummy→dummy→real, L≥4, v≥2, so surplus ≥ 6/5. The rule "1/3 per side" works.
  * T1: the orbit across the dummy–dummy side can be a 0-quadrilateral (surplus 0), and chains/wheels of T1s around a real vertex occur. A local rule valid for ALL good drawings (no edge-maximality) is not settled. Published discharging proofs (Ackerman; Bekos–Kaufmann–Raftopoulou) assume crossing-minimal AND edge-maximal drawings. Edge-maximality would need a new geometric construction (inserting an uncrossed chord through a face).
  * Geometric gap: Pegden's PlaneFaceData fields do not imply that clockwiseNext v is a single cycle. Internally it comes from angles (FiniteCyclicAngleSuccessor). Threading "clockwiseNext is transitive" up through FinitePlanarClockwiseSuccessorSectors → PlaneDrawingDartGeometricClockwiseSectors → SectorCompatibility → PlaneFaceData(Exists), DeleteEdgeInheritedFaceData means editing vendored structures and a long rebuild.
- 03:22 **(a) DONE**: rotation-system property added to the vendored Pegden structures. New Tablet/CyclicAngleSuccessorTransitive.lean: the angular clockwise successor on distinct angles is a single cycle. New field `clockwiseNext_transitive : ∀ v d e, ∃ n, (clockwiseNext v ^ n) d = e` in PlaneDrawingDartVertexStarData, PlaneDrawingDartSectorData and PlaneFaceData. It is threaded through FinitePlanarClockwiseSuccessorSectors (new last conjunct), GeometricClockwiseSectors, SectorCompatibility, PlaneFaceDataExists and DeleteEdgeInheritedFaceData. OneEdgeEndpointSectorComplementPackage has a pattern fix. Full rebuild of all Albertson modules and Tablet.CrossingLemma is clean.
- (b) started: Chord.lean `chord_arc` (polygonal arc between two face-accessible vertices with relint inside the face).
- 03:26 **(b) chord insertion DONE** (Chord.lean). `insertChord` builds the drawing of G ⊔ uv from a chord Γ inside a face F, with the same crossingSet. `insert_good` and `insert_kplanar` show it stays good and k-planar. `exists_edge_maximal` gives, by induction on the number of non-edges, an edge-maximal good k-planar drawing of a supergraph with the same crossings. `density_of_maximal` reduces the density bound to edge-maximal drawings. Axioms: propext, choice, Quot.sound.
  - Multi-edges: we stay with simple graphs, so EdgeMaximal only forbids non-adjacent accessible pairs. BKR also add homotopically distinct parallel edges. The discharging has to use the simple-graph version, so check T1 under this weaker maximality.
  - Next: link Access to the face boundary (the tail of a dart in the face's orbit is accessible from leftFace via the sector), then 2-planar discharging.
- 03:34 Good-drawing hypothesis: `KPlanarDensity` now also assumes `LensFree D`, and `peel` supplies it from `lens_free`. `lens_free_card` and `exists_good_minimal` moved to KPlanar to avoid an import cycle. `Chord.kdensity_of_maximal` reduces `KPlanarDensity` to edge-maximal drawings.
- Segment-to-face lemma DONE (FaceAccess.lean): `access_head`, `access_tail`, and `face_real_adj` (real vertices on a common planarization face are equal or adjacent). PState gained `vp_real` and `img`. The full build is clean.
- 03:37 PState gained `conn` (G connected implies the planarization is connected, via Density1.connected').

### 03:37 2-planar discharging: design and a new blocker
**Blocker T (touchings).** Pegden's `crossingSet` contains every common interior point of two edges. `transverse_intersections` only asks for *some* pair of non-parallel segments through the point. So at a bend of e₁, e₁ may *touch* e₂ in a V shape without crossing it. At such a dummy vertex the rotation is a,a,b,b instead of alternating a,b,a,b. Every T0/T1 structure lemma ("consecutive pieces at a dummy have different owners") needs alternation.
- Fix: a normalization lemma "touching removal". In the planarization the dummy is a vertex with Pegden's local disk. If its rotation does not alternate, the two pieces of e₁ are consecutive, and a 2-segment polyline through the free sector (each half less than π, so it stays in a convex cone inside the disk) bypasses the point. This gives one crossing fewer and keeps the drawing good and k-planar.
**Extremal choice instead of plain minimality.** Choose (G' ≥ G, D') good and k-planar, first maximizing |E(G')| and then minimizing the number of crossings. D' is then edge-maximal by chord insertion. It also has no touchings: by the lemma above, and because every redraw preserves good and k-planar. Every later redraw argument has to preserve those two properties too.
**Multi-edges (decision): local argument, no multigraph planarization.** In T1 = (u; x = a∩b, y = a∩c), with a = st and b, c incident to u, the faces at the corners s–x–u and u–y–t give u~s and u~t by `face_real_adj` (s ≠ u, since good drawings have no adjacent crossings). Then the curve u→x→s that hugs b and a has no crossings. If the edge us were crossed, redrawing it along that curve would reduce crossings, contradicting the extremal choice. So us and ut are uncrossed, and the faces next to T1 have real-real sides. These local consequences replace BKR's non-homotopic parallel edges, and are cheaper than a multigraph planarization. (Still to verify: that us is exactly the side of the corner face.)
**Counting facts (proved on paper, for alternating rotations):** each DD piece (the middle of an edge with 2 crossings) borders at most one deficient triangle. Across a T0 side lies a face p–x–y–q with p ≠ q real. Across the DD side of T1 lies a face of size at least 4. Rule draft: T0 takes 1/3 per side; T1 takes 0.4 across its DD side, or from the real-real faces next to the uncrossed us and ut when the DD-side face has no real vertex (the K_{2,2} chain case).
**Next order:** touching removal (in the planarization), then alternation at dummies, then T0/T1 structure lemmas, then the rules and the sum.

### 03:43 Feasibility check on the 2-planar discharging (blocker report)
- **Touchings:** solvable. Pegden's vendored `OrdinaryLabeledCrossingDiskCleanification` turns every crossing into a clean X, with an injective provenance map into the old crossings. So it keeps the drawing good and k-planar and never adds crossings. With the max-edges-then-min-crossings choice, the extremal drawing can be taken clean.
- **Alternation:** clean crossings are not enough by themselves. `PlaneFaceData` hides the angle construction, and its side strips are not local. We have to expose "clockwiseNext = next germ angle" from GeometricClockwiseSectors (like clockwiseNext_transitive) and show that the germ directions at a dummy are ±v₁, ±v₂. Medium size.
- **The published proof** (Binucci et al. 2023, arXiv 2308.13401, Thm 4; the same scheme as Pach–Tóth and BKR) needs two things:
  1. Lemma 2(a): two real vertices on a face force an edge uv **on that face's boundary**. This uses non-homotopic parallel edges. The simple-graph local argument only gives "uv exists and is uncrossed", which is not enough for the fix of the T0 triangles (faces f1 and f2 bounded by e′ and e″). So multigraph drawings are needed: Pegden's drawings are SimpleGraph-only, so we would need a subdivision encoding and the counting changes.
  2. Faces with several demands from T1 triangles (1-real quadrilaterals and 0-real pentagons and hexagons) are fixed by a Claim about curves and closed regions Δ that contain no vertex. That is a Jordan-region argument; we have no region or interior infrastructure for it.
- In 2-planar drawings the demand paths have length at most 2 (b and c have only two crossings each), which is simpler. But the multi-demand faces still need the Claim.
- Estimate: several thousand Lean lines (multigraph encoding, alternation, region lemmas, case analysis). This needs a scope decision from the user.

### 03:48 Option (B) chosen: the full programme, in layers
- Layers: L1 cleanification and extremal choice; L2 alternation (expose the angle construction); L3 multigraph encoding; L4 Jordan-region lemmas (reuse Begué); L5 the Binucci et al. Thm 4 case analysis.
- **L1 DONE** (Clean.lean): `clean_of` (Pegden's cleanification keeps the drawing good and k-planar and does not add crossings) and `exists_extremal` (a supergraph with the most edges, then a clean, edge-maximal, crossing-minimal good k-planar drawing). Axioms: propext, choice, Quot.sound.

### 04:07 Switch: a cheaper sound discharging route (layers L3 and L4 dropped)
A local discharging argument proves `m ≤ 5(n−2)` for clean 2-planar good drawings without edge-maximality, multigraphs or Jordan regions. Following the instruction "if a cheaper sound route shows up, document it and switch", L3 (multigraph encoding), L4 (region lemmas) and the edge-maximal setup are no longer needed for 2-planar. Clean.lean and Chord.lean stay useful for 3-planar.
- Charge per orbit (units of 1/15): ε(O) = 15|O| + 9v(O) − 60. The target ε ≥ 0 gives 0.4·#real-tail darts ≤ 4n − 8, so m ≤ 5n − 10.
- Rules:
  - R1: a 0-real triangle T0 takes 5 through each side.
  - R2: a 1-real triangle T1 takes 6 through its dummy–dummy side.
  - R3: a DDD corner at a dummy z takes 3 from the face at the opposite corner of z.
- Facts used:
  - Alternation (L2, proved).
  - In a 2-planar drawing each owner edge has ≤ 3 pieces and ≤ 2 dummies.
  - Hence the opposite corner of a DDD corner is RDR.
  - The face across a T0 side contains two distinct real endpoints, because the two owners cross so they share no endpoint.
  - The face across the DD side of a T1 is not a triangle: otherwise one owner would have 4 pieces.
  - In a 0-real quadrilateral, two opposite sides cannot both be demanded: otherwise the two owners would share both endpoints.
- Accounting: per dummy position, 0.4·[DD side] (split between the two ends) − 0.2·[DDD] + 0.2·[RDR] = 0.2 exactly. So a general face keeps ≥ 24v + 12d − 60 ≥ 0 when 2v + d ≥ 5. The cases T0, T1 and the 0-real quad are handled by the facts above. Orbits of size ≤ 2 are impossible when H is connected and n ≥ 3. The pentagram configuration is exactly tight.
- Credit: the scheme is a simplification in the spirit of Pach–Tóth and Binucci et al. (arXiv 2308.13401, Thm 4). It is credited in the README.
- 04:07 **L2 DONE** (Alternation.lean; axioms clean).
  - Two new PlaneFaceData fields, `germDirection_ray_distinct` and `clockwiseNext_antipodal_halfPlane`, are backported through Pegden's structures. The new Tablet/AntipodalNextHalfPlane.lean says that if the next germ is the opposite ray, the sector is a half-disk, so no ray lies on its clockwise side.
  - PState has a new field `dummy_pos`: a dummy's position lies in the relative interior of each owner's arc.
  - `arc_local`: near an interior point of a segment, the arc is that segment.
  - `germ_parallel`: germs at a dummy are parallel to the owner's segment.
  - `alternation`: in a clean drawing, clockwiseNext at a dummy always switches owner.
- 04:23 **2-planar density PROVED** (Discharge2.lean, Density2.lean; axioms propext, choice, Quot.sound; full build clean).
  - `Density2.density2 : KPlanarDensity V 2 5`. It assumes no adjacent crossings, at most one crossing per pair of edges, and at most 2 crossings per edge.
  - `chain_of'''` is the 203/9 chain input with the 0-, 1- and 2-planar densities discharged. Only the 3- and 4-planar densities remain as hypotheses there.
  - Proof outline: cleanify (Pegden), planarize with piece tracking, take Pegden's face data, then apply rules R1–R3 to each orbit (scaled by 15). The structural lemmas are `opp_corner`, `p2` (T0), `p3` (T1, using goodness), `p4` (0-real quad) and `orbit_ge3`. Then `orbit_main` (every orbit ends with ≥ 60), `sum_orbits`, and `orbit_charge` (Euler). Components are handled with a 5k−10 budget.
  - Next: 3-planar density (11/2), then PRTT.

## 3-planar density (11/2): status after the 2-planar proof (Nov 29, 2026, ~5 AM UTC-5)

Sanity check of `KPlanarDensity V 2 5` done (`Albertson/Sanity2.lean`). `K3_instance` shows a real drawing meets every hypothesis. `cr_ge_three_m` is `density2` used through `peel` with no hypotheses. `chain_of'''` passes `density2` to `peel` with `c = 5` unchanged. Scope: the statement covers good drawings, which is all the peel uses.

The cheap route does not carry over to the 3-planar density.
- The uniform 2-planar-style rule (each 0-triangle takes 1/3 through every side, scaled 11/3 at scale 11) fails by 1/3 on a realizable configuration: two 0-triangles meet at opposite sectors of one crossing, and both border the same D-D-D-R quadrilateral (surplus 7, demand 22/3). 0-pentagons and 0-hexagons whose sides all border 0-triangles also need a structural argument.
- Every published proof assumes a *saturated/filled* drawing: Pach–Radoičić–Tardos–Tóth 2006 (edge-maximal plus crossing-minimal), and Goetze–Hoffmann–Rutter–Ueckerdt 2025 (arXiv 2503.08365, "3-saturated": non-homotopic multigraph drawings where boundary vertices of a cell are joined along it). Ackerman's 4-planar density and BK 4(a) also use maximal drawings.
- Pegden's tablet has rerouting machinery (bigon/adjacent-edge reroutes) but no lemma that inserts an uncrossed edge inside a face.

So the remaining densities share one missing layer: **edge insertion into a face** (a polygonal arc between two boundary vertices inside a cell that meets the `OrdinaryPolygonalDrawing` conditions), plus either multigraph encoding or a simple-graph saturation variant. The alternative is a new saturation-free discharging, which is research risk.

## 3-planar density: design notes after the saturation layer (Nov 29, 2026, ~5:30 AM UTC-5)

Done: `Albertson/Saturate.lean`. `kdensity_of_saturated` reduces `KPlanarDensity V 3 (11/2)` to saturated good 3-planar drawings. In those, two real vertices on a common planarization face are joined by an uncrossed edge (`face_real_sat`).

Target, at scale 11: every face orbit ends with `Σ val ≥ 44`, where dart value = `11 + 7·[tail real]`. Then `4n−8 ≥ (4/11)·2m`, i.e. `m ≤ 11/2 (n−2)`.

Wedge (trail) facts. These are checked by hand and need only goodness, alternation and ≤3 crossings per edge.
- Across a 0-triangle side, the trail passes through at most one 0-quad. Its end cell has ≥4 sides and is not a 0-quad: the two bounding edges cross at the apex, so goodness and lens-freeness rule out a closing triangle.
- Across the DD side of a 1-triangle, the trail passes through at most two 0-quads. The end cell has ≥4 sides: the bounding edges share the real corner, so a closing triangle would need a parallel edge or an adjacent crossing.

Naive rule: a 0-triangle sends 11/3 down each of its 3 wedges, and a 1-triangle sends 4 down its DD wedge. A receiver with `s` sides and `r` reals has at most `s−r−1` 0-edges when `r ≥ 1`. So `7s + 11r − 40 ≥ 0` covers every receiver except three classes:
- **1-quads (R,D,D,D)**: short by 1. The two-0-triangle example is realizable.
- **0-pentagons**: excess 11. In a 0-pentagon, two directly attached 0-triangles must sit on adjacent sides; otherwise a side edge gets 4 crossings. Trails ending at 1-triangles still need a case analysis.
- **0-hexagons** with ≥5 incoming 1-triangle wedges.

These three classes are the whole remaining combinatorial core. Büngener–Kaufmann (GD 2024, §4.2) handle them with extra steps: 2-quads pay 0-triangles, 2-triangles pay 1-triangles, and 0-pentagons are paid through vertex-neighbours and minimal planar cycles. Their step 7 and Prop. 10(d) use filled faces and 2-connectivity. With simple saturation, (d) weakens to "joined by an uncrossed edge somewhere". Next step: a scheme that closes these three classes using only `face_real_sat`, goodness and alternation, then a formalization in the style of `Discharge2`.

## Parallel-edge encoding: route chosen (Nov 29, 2026, America/Bogota)
Fork: (i) geometric multigraph drawings (subdivision vertices) vs (ii) combinatorial plane maps.
Chose (ii), `Albertson/PMap.lean`: darts with `rev` and a rotation `rot`, faces = cycles of
`succ = rot ∘ rev`, Euler kept as `4 ≤ 2|W| − |D| + 2F`, owners `own : D → E` (parallel edges are
just distinct owners). This is the setting of Büngener–Kaufmann (maximally dense, filled drawings,
Prop. 10) and Goetze et al. (3-saturated, non-homotopic multigraph drawings); Faces3 (no face of
length ≤ 2) plays the role of "non-homotopic". Reasons: termination and face tracking are finite
combinatorics, not geometry.
Done (axioms: propext, choice, Quot.sound): chord insertion `ins`, face split `ins_split`,
`ins_euler`, `ins_faces3`, local k-plane axioms `Local` preserved (`ins_local`), and
`exists_filled` (filled = any two distinct real vertices on a face are joined by an uncrossed dart
on that face), by induction on 6|W| − |D| using |D| ≤ 6|W| − 12.
Next: build a PMap from the geometric planarization of a good k-plane drawing; charge inequality
from Euler; 3-planar discharging following Goetze et al./BK.

### PMap bridge done (Nov 29, 2026, ~5:05 AM UTC-5)
- `PMapOf.lean`: `toPMap S P` (planarization → map); `toPMap_euler`, `toPMap_faces3`,
  `toPMap_local` (deg 4, rotation transitive, alternation, straightness, one dart per owner at a
  real vertex, ≤k dummies per owner, two owners share ≤1 dummy, adjacent owners share none, each
  owner has exactly two real ends).
- `PMap.charge`: `|D| + R − 4F ≤ 4n_R − 8`; `card_real_darts`: `R = 2|E|`.
- `MapDensity.lean`: `MapBound k c` (filled maps with the local axioms have `|E| ≤ c(n_R − 2)`)
  and `kdensity_of_mapBound : 3/2 ≤ c → MapBound k c → KPlanarDensity V k c` (components,
  cleaning, planarization, filling). Axioms clean.
- **Gap found (to fix before the discharging): non-homotopy.** Goetze et al. use "parallel edges do
  not form an empty lens" (e.g. Lemma 9: a trail from a 1-triangle cannot end in a 1-triangle).
  `Faces3` is weaker. Plan: define trails combinatorially in `PMap` (needed anyway for the LP) and
  add the invariant "no trail joins two 1-triangles" (plus any other lens shape the LP lemmas use)
  to `MapBound`. It holds initially (simple graph: the two bounding owners would both be the same
  u–v edge) and is preserved by `ins`: chord insertion only splits faces with ≥ 2 real vertices,
  and both new faces contain both chord ends, so no 1-triangle or 0-quad is created or destroyed.
- Next: trails + lens invariant, then the 3-planar discharging (Goetze et al. LP, Fig. 12) as
  `MapBound 3 (11/2)`.

## Owner-path potentials (~5:20 AM 2026-11-29, America/Bogota)
- PState gains `tpos/tsep/tmono`: each G-edge carries a rational potential on W that is
  strictly monotone across every dummy (midpoint inserted at each split). This yields the
  PMap `Local.mono` field (owners are paths), plus `noloop`; `Filled` is now strong filling.
- Next: trails/τ, face types and the Goetze et al. (arXiv 2503.08365, Fig. 12) LP for
  MapBound 3 (11/2).

## Goetze LP on plane maps (~6:45 AM 2026-11-29, America/Bogota)
- `Albertson/Trails.lean`: face types, trails as an involution `tau` on inner darts (at most two
  Q0 cells, via straight-walk monotonicity + 3-planarity), bounding edges, exclusions T0–T0
  (once), T1–T0 (adjacent crossing), T1–T1 (`NoParX`: no two crossed edges with the same ends).
- Proved constraints (2.A–D), (5.A), (5.B, Euler), (6), (7′ = 7+8.A+8.B), (9.A), (9.B).
- `density3_of_config`: `|E| ≤ 11/2 (n−2)` by `linarith` (LP certificate of Goetze et al.,
  arXiv 2503.08365, Fig. 12), given the single configuration inequality `ConfigC`
  (= 3.A + 3.C + 3.D + 4.A + 4.B + 9.C), still an explicit hypothesis. Axioms clean.
- Remaining for the 3-planar density: prove `ConfigC`; `NoParX` for `toPMap` and under `ins`.
- (~6:55 AM) `MapNoPar.lean`: `NoParX` for `toPMap` (simple graph), preserved by `ins`;
  `exists_filled'`. `MapBound` now assumes `NoParX`. `kdensity3_of_config`:
  `KPlanarDensity V 3 (11/2)` from the single hypothesis `ConfigC` on filled maps. Axioms clean.

## ConfigC (in progress, Albertson/ConfigC.lean)
Goetze et al. 9.C as an injection of configuration claims into T2 darts with a dummy endpoint,
classified by the face type across. Done: t2_of (real-crossing-real face is T2), t1_side (KD),
kc (KC), rot4, ka (KA, claimA). Saturated P0: sat_local, dbl, good5 (decide), exists_good done. Next: final counting assembly (see notes).

## 3-planar density: DONE (2026-11-29, ~6:09 AM Bogota)
`Albertson/ConfigC.lean`: `PMap.configC` proves ConfigC for every map with Local 3, Filled, Faces3
(claims of T2 darts with a crossing endpoint, split by the face across: T1 = KD, Q1 = KC,
fr≥2 = KA; saturated P0 via a Fin 5 case check, `decide`). `Albertson/Density3.lean`:
`mapBound3`, `density3 : KPlanarDensity V 3 (11/2)`, `chain_of4` (only the 4-planar density
remains as hypothesis in the density chain). Axioms: [propext, choice, Quot.sound].
Credit: Goetze, Hoffmann, Rutter, Ueckerdt, arXiv 2503.08365 (LP + configurations).
Next: PRTT, Ackerman 4-planar density (KPlanarDensity V 4 6), BK 4(a).
### Self-check of density3 (6:15 AM)
- `density3 : KPlanarDensity V 3 (11/2)` is the same predicate as `density2 : KPlanarDensity V 2 5`
  (example in Density3.lean type-checks both side by side); used unchanged by `chain_of'''`.
- MapBound's invariants (Euler, Faces3, Local 3 incl. noloop/mono, NoParX, Filled) are all
  discharged in `conn_of_mapBound`: `toPMap_euler/faces3/local/noParX` then `exists_filled'`
  (which preserves NoParX); no hypothesis fields; axioms clean.
- `good5` is a kernel `decide` over all 2^10 Boolean patterns; sanity examples added showing
  the hypotheses are satisfiable by a non-trivial pattern and the witness is found.
### PRTT route (chosen): map-world discharging instead of PRTT's surgery induction
3X ≥ 7m − 25(n−2) ⇔ Σ_faces (7d + 9r − 25) ≥ 0 (Euler inequality direction is the right one).
Negative only T0 (−4), T1 (−2); trails from T0/T1 end in cells C ∉ {T0,T1,Q0} with
ch(C) ≥ 2 nI(C) (Q1 5≥4, P0 10≥10, Q2 7≥2, rest easy). Needs only Local 3 (τ), so reduce a
crossing-minimal drawing by peeling edges with ≥4 crossings (each costs ≥4 ≥ 7/3 crossings).
### PRTT map-level bound DONE (Albertson/PRTT.lean, axioms clean)
`PMap.cross3 : Euler → Faces3 → Local 3 → NoParX → 7|E| − 25(n−2) ≤ 3X` (no filling needed).
Next (drawing glue): `KPlanarCross V 3 (7/3) (25/3)` via toPMap per connected clean component
(Σ component crossings ≤ total; small components budget 0), then a peel-style induction
deleting edges with ≥4 crossings (each costs ≥4 ≥ 7/3) ⇒ cr(G) ≥ 7/3 m − 25/3 (n−2).
Credit: Pach–Radoičić–Tardos–Tóth (DCG 2006) for the statement; charging proof is ours via Goetze et al. trails.
### PRTT DONE (Albertson/PRTTDraw.lean, axioms [propext, choice, Quot.sound])
`Maps.prtt (hn : 3 ≤ |V|) G : 7/3·m − 25/3·(n−2) ≤ CrossingNumber G` — unconditional.
Glue: `cross_conn` (clean connected good 3-plane → toPMap → cross3), `cross_comp` (per component
via InducedSubdrawingBridge + Clean.clean_of), `cross_good` (sum over components; components with
<3 vertices have 2m ≤ n), `prtt` (peel: NoAdjacentMinimalDrawing; heavy edge ≥4 crossings deleted).
Next: Ackerman 4-planar density `KPlanarDensity V 4 6`, then BK 4(a).
### Ackerman 4-planar density — route chosen (6:26 AM)
Published route: Büngener, "A Simplified Proof for the Edge Density of 4-Planar Graphs"
(arXiv 2509.20999v2), simplifying Ackerman (Comput. Geom. 85, 2019). Charge |f|+v(f)−4
(total 4n−8), and the final charge is ≥ v(f)/3 ⇔ Σ_f (3|f|+2v(f)−12) ≥ 0.
- DONE: `Albertson/Ack4.lean`, `PMap.dens6_of_chg4`: on any Euler + Local k map,
  Σ_f(3|f|+2v−12) ≥ 0 ⇒ |E| ≤ 6(n−2). Axioms clean.
- Needed in map-world (each one a separate milestone):
  (A) Face classification: v≥3 ⇒ 3-triangle (from Filled); v=2 ⇒ 2-triangle, v=1 ⇒ 1-triangle or
      1-quadrilateral (Props 5–6). These need crossing-reducing reroutes, so the map must be
      crossing-minimal among maps with the same real set and ≥|E|.
  (B) Prop 2 (a separating crossing ⇒ split and induct on n).
  (C) Prop 7: every 0-triangle lies in an H* (needs the H*-replacement surgery and an extremal
      choice that maximises the number of H*). This is the hardest part.
  (D) Five-step discharging plus Props 8–12 (local, finite; `decide`-style case checks like ConfigC).
- Extremal choice: a counterexample is chosen minimal in (n, X), then by fewest 0-triangles not
  in an H*. Termination of (C) must be checked: does replacement lower the 0-triangles outside
  H*? This is open in the paper's wording; we must prove a measure.
Estimate: (D) 3–5k lines; (A)+(B)+(C) surgeries 8–15k lines. Multi-session.
Credit: Ackerman (2019); Büngener (2025) for the simplified discharging.
### Ack4 BLOCKER on Büngener route + proposed switch (6:28 AM)
Büngener's proof works with non-homotopic multigraphs, and its surgeries (Props 5–7) create
crossed parallel edges and loops. Formalising it needs:
(i) loops in PMap (`Local.noloop` is used throughout);
(ii) a combinatorial notion of homotopy for two edges on the punctured sphere, so that
    "non-homotopic" survives each reroute (the paper argues this topologically, via crossing
    minimality);
(iii) the H* replacement surgery. The paper does not check homotopy of the new H* boundary
    edges against outside edges, and gives no termination measure for the "max #H*" choice.
That is new theory, not a reuse of PMap/saturation.
Proposed switch: Ackerman's original proof (arXiv 1509.01932, Thm 4). It holds for ANY simple
topological graph with ≤4 crossings per edge. It needs no rerouting, H* or maximality. It uses only:
induction on n (n ≤ 10 trivial; delete a vertex of degree ≤ 6; Prop 2.1 splits at a cut vertex of
M(G), and for a cut crossing it is enough that only e1, e2 join the two sides, giving m ≤ 6n−22),
plus local discharging on 2-connected M(G) with δ ≥ 7. It uses the same charge |f|+|V(f)|−4 as
`dens6_of_chg4`. Our toPMap of a good drawing is exactly this setting (no filling, no parallel
edges). Plan: Core = map discharging under [Euler, Faces3, Local 4, NoPar, SimpleFaces, δ ≥ 7];
Wrapper = drawing-level induction using induced subdrawings.
Cost: the discharging is long (~25 pp of cases), but local and decide-friendly.
### Ack4 route = Ackerman original (decided 6:29 AM; credit Ackerman, Comput. Geom. 85 (2019), arXiv 1509.01932)
- DONE (6:37 AM) `Albertson/Ack4Wrap.lean`: `density4_of_core (hcore : AckCore) : KPlanarDensity V 4 6`,
  axioms clean. It covers Ackerman's whole induction: n ≤ 10; deleting a vertex of degree ≤ 6;
  cut vertex (Prop 2.1) via induced subdrawings; cut crossing in the form "deleting two crossing
  edges disconnects ⇒ m ≤ 6n−22".
- `AckCore` (the remaining hypothesis): clean good 4-plane connected drawing with n ≥ 11, δ ≥ 7,
  no cut vertex, and no crossing pair whose deletion disconnects ⇒ m ≤ 6(n−2).
  This is exactly Ackerman's discharging setting: these imply M(G) is 2-connected.
- Next: Core via toPMap. (1) Map facts: face boundaries are simple cycles (from the two
  connectivity conditions), wedge = trail through 0-quadrilaterals for Local 4 (generalise
  `tau`), Obs 2.3. (2) Steps 1–6 discharging and Props 2.6–2.23, then `dens6_of_chg4`.
- DONE (6:46 AM) `Albertson/PermCount.lean`: combinatorial genus bound
  `genus_bound' : cyc α + cyc β + cyc (α*β) ≤ |X| + 2·comp α β` (swap split/merge induction,
  axioms clean). Next: apply to PMaps (α = rev, β = rot) to get simple-cycle face boundaries
  (a repeated vertex on a face ⇒ map cut vertex ⇒ graph vertex cut / crossing 2-edge cut), then
  Local-4 wedges (Obs 2.3), then Ackerman Steps 1–6.
- DONE (6:49 AM) `Albertson/FaceSimple.lean`: `PMap.face_rep_cut` — on an Euler map where every
  vertex has a dart and rotations are vertex-transitive, a face visiting `w` twice yields two darts
  off `w` not joined by any walk that never turns at `w` (map cut vertex). Also `two_cyc_rev`,
  `cyc_rot`. Next: transfer map cut ⇒ graph cut (real `w`: `G − w` disconnected; crossing `w`:
  `G − {e₁,e₂}` disconnected) for maps from `PMapOf`.
- DONE `Albertson/FaceWalk.lean`: `reach_real`, `reach_other`, `reach_rot` (walks along owners via
  the monotone potential, never turning at `w`; hypothesis `Mono2` = `Local.mono` + piece
  separation, both supplied by `PState.tpos/tsep/tmono`). Next: `FaceGraph.lean` — for `toPMap`
  under the AckCore hypotheses, faces never repeat a vertex.
- DONE (6:55 AM) `Albertson/FaceGraph.lean`: `toPMap_face_simple` — **Ackerman Obs. 2.2**: under
  the AckCore hypotheses (no cut vertex, no crossing 2-edge cut, δ > 0, Euler), no face of
  `toPMap S P` repeats a vertex. Axioms: propext, choice, Quot.sound.
  Next: wedges for Local 4 (generalise `Trails` tau/strt/no3q; Obs 2.3), then Steps 1–6.
- DONE (7:02 AM) `Albertson/Wedge.lean`: **Ackerman Obs. 2.3**. Wedge = iteration of the bijection
  `T = succ² ∘ rev` until leaving `0`-quadrilaterals (`wj`, `wend`); termination by periodicity
  (no crossing count needed). `wend_inj`: distinct non-`0`-quad darts have distinct wedge-neighbour
  darts. `wend_size`: for a triangle edge joining two crossings, the wedge-neighbour has size ≥ 5
  or is a quadrilateral with a real vertex (monotone potential along `eₓ` + `once`/`adj`/`NoParX`).
  (`FaceWalk.head_rev` renamed `head_rev'` to avoid a clash with `Trails.head_rev`.)
  Next: the charge-flow framework (conservation) + Steps 1–3, Obs 2.4/2.5, Prop 2.6–2.8.
- DONE `Albertson/AckFlow.lean`: flow framework. A step is `fl r g` (face of `g` sends to face of
  `r`); `dens6_of_flow`: if every face's final scaled charge `fch fl d ≥ 0` then `|E| ≤ 6(n−2)`.
  So AckCore reduces to exhibiting Ackerman's Steps 1,3–6 as one flow and checking faces.
- DONE (7:08 AM) `Albertson/AckSteps.lean`: Steps 1 & 3 as flow `fl13` (Step 2 is inside `chg4`);
  **Obs. 2.4** `out13_le` (≤ 1/3 per dart, only through crossing–crossing edges; via `wend_inj`);
  **Obs. 2.8** `obs28` (all eleven cases, scaled ×3; 5-pentagons covered by the `≥6`-style
  general bound `fch13_ge`). Next: Prop 2.6/2.7/2.9, Steps 4–5, Props 2.10–2.13.
- DONE (7:10 AM) `Albertson/Count.lean`: crossing-count toolkit. `OChain c n` (straight through
  crossings); `OChain.own`, `OChain.up` (potential strictly monotone), `chainX` (its crossings),
  `OChain.count_le : n + [tail c₀ crossing] ≤ k`. Corollary `wj_le`: wedge length
  `wj + 1 + [apex is a crossing] ≤ k` (Ackerman's `j ≤ 4`).
- DONE (7:16 AM) `Count.lean` additions: `St` (straight step perm), `ochain_St`, `rot4`, `St_tail`.
  `Albertson/Prop27.lean`: **Prop. 2.7, tail side** `prop27_tail` — for a Step-3 receiver `r`
  (1-triangle, both neighbours 1-triangles), no Step-1/3 receiver has wedge dart `rot r`
  (= the edge of `face(rev r)` after `e` at `x`). Owner chain `z→w→x→y→u` count + `adj`/`NoParX`.
  Head side DONE 7:18 (`prop27_head`: no wedge dart precedes `rev r`). Next: Prop 2.6, 2.9, Steps 4–5, 2.10–2.13.
- DONE (7:33 AM) `Albertson/Prop29.lean`: **Proposition 2.9** (`prop29`: a `1`-triangle with
  `ch₃ < 0` has a neighbour with `ch₃ > 0`). Cores `p29_tail`/`p29_head`: a `1`-quadrilateral
  neighbour gives through at most one crossing edge (wedge chains `Ed_St`, `Gd_St` on both wedge
  sides + 4-crossing count + Prop 2.7). Also `fch13_gen` (`ch₃ ≥ 2|f|/3+|V(f)|−4`), `nonpos_cases`,
  `q1_ge`, `Giv`. Axioms std only.
  Kleitman: vendoring `AlbertsonK` (35 files, branch albertson-combinatorics @8a40bb97,
  `KUncond.lean` = unconditional `cq_bound`/`kct_bound`) into this tree; building.
  Route note: `hK` cannot be removed *inside* `Albertson.Sampling` (AlbertsonK imports it — cycle);
  instead downstream consumers use `AlbertsonK.cq_bound`/`kct_bound`.
- DONE (7:37 AM) `Albertson/AckS45.lean`: Steps 4 and 5 as flows (`R4`/`fl4`, `R5`/`fl5`,
  `ch3`/`ch4`/`ch5`), per-dart output bound `out_le` (Obs. 2.4 + 2.12: ≤1/3 crossing–crossing,
  ≤1/6 one real end, 0 real–real) and `ch5_gen : ch₅(f) ≥ 2|f|/3 + |V(f)| − 4` (scaled ×3).
  Hence Prop 2.13 reduces to: 0-triangles, 0-quadrilaterals, 1-triangles, 1-quadrilaterals.
  Next: those four cases (1-triangles: Prop 2.9 + Step 4(a)/(b); 1-quads: Prop 2.11).
- DONE `Albertson/AckTri.lean`: Prop 2.13 for 0-triangles (`ch5_tri0`), 0-quadrilaterals
  (`ch5_q0`) and 1-triangles (`ch5_tri1`: Prop 2.9 + rule 4(a)/(b) via `s4_one`, then Step 5).
  `q1_vals` (`ch₃` of a 1-quad ∈ {0,1/3,2/3}), `nb_tail_ge`/`nb_head_ge`. Axioms std only.
  Remaining for Prop 2.13: 1-quadrilaterals (Prop 2.11; uses min degree ≥ 7 — available in
  `AckCore`, must be added as a `PMap` hypothesis). Then Step 6.
- DONE (2026-12-04) `Albertson/AckQ1.lean`: **Prop. 2.11** (`prop211`: a 1-quadrilateral with
  `ch₃ = 1/3` does not give in Step 4 on both crossing edges; cases `p211_c1`/`p211_c2` by wedge
  chains + 4-crossing count + `NoParX`, no degree hypothesis needed) and Prop. 2.13 for
  1-quadrilaterals (`ch5_q1`), hence `ch5_nonneg`: after Step 5 only `0`-pentagons can be negative.
  `Albertson/AckStep6.lean`: Step 6 as a flow (`fl6`: a face with `ch₅ ≥ 0` shares it equally
  among its vertex-neighbour negative `0`-pentagons, one canonical dart per face via
  `Quotient.out`), `ch6_nonneg` and `dens6_of_pent6` from `Pent6` (the inequality of Lemmas
  2.19–2.27). `AckPent6Hyp` quantifies it over all Local-4, NoParX, NoPar, Faces3, Euler,
  FaceSimple maps (`NoPar`: no parallel edges at all, crossed or not; Ackerman's 0-pentagon
  lemmas use it in nine places, and the paper's other global assumptions, n ≥ 11 and δ ≥ 7, are
  not used after Prop. 2.1).
  `Albertson/AckCoreOf.lean`: `toPMap_noPar`, `ackCore_of_pent6 : AckPent6Hyp → AckCore` and
  `density4_of_pent6 : AckPent6Hyp → KPlanarDensity V 4 6`.
  `Albertson/AckP214.lean`: **Prop. 2.14** (`p214`, `p214_gen`, via `P'(f)` = `Pv`,
  `|P(f)| ≤ |P'(f)| ≤ |f| − |V(f)|`, `share_ge`), and `recv_one`/`recv_two` (Step 6 receipts).
  `Albertson/AckP216.lean`: **Prop. 2.16** (`p216 : 2 ≤ recv6 d₀`, `p216_nonneg`). Toolkit for
  the remaining 0-pentagon lemmas:
  - `real_end`: four straight steps through crossings, starting at a crossing, end at a real
    vertex.
  - `wedge_empty_Ed` / `wedge_empty_Gd`: a giving edge whose owner meets two more crossings has
    an empty wedge.
  - `nb_fr0`: the face across a giving edge has no real corner.
  - `pv_card_lt`: `P'(f)` misses a corner whose vertex-neighbour is not a negative 0-pentagon.
  - `A₂ ≠ B₄`: by `Local.adj` in the 0-triangle case and by `NoPar` in the 1-triangle case, with
    `P' ≠ A₂` from the potential `exists_up`.
  Remaining for Ackerman: `AckPent6Hyp` (Props. 2.17, 2.18, 2.22–2.25, Lemmas 2.19–2.21, 2.26,
  2.27).
