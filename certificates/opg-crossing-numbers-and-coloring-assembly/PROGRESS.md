- 07:30 Assembly skeleton: AlbertsonA/Main.lean, main_of (genuine PR #58236 statement) from 8 named hypotheses; std axioms. s ≤ 4 proved. AsmD.tri renamed triW (clash with KPar.tri on joint import). SMALLCASES_PLAN.md: 8 ≤ r ≤ 18 by uniform sampling + BK (n = r+2 via K_{r+2}∖C₅); r = 7 needs Borodin; r = 5, 6 need the 4CT (Lean ports: Emery MIT, Barish Apache, Wang Apache; v4.34/4.35 toolchains).

## Large range glue: proved
- `AlbertsonA.largeGlue : LargeGlue` (Large.lean, LargeAlg.lean). Sadhu Prop. 5.3: sample of size S = ⌈12n/s⌉
  (`sampling_lemma`), BK 4(b) unrounded on each sample, m ≥ (s−1)n/2 (`IsCritical.card_edges`),
  Z(s) ≤ Z̄(s) (`Zr_le`, parity), Z̄ − 1 = s⁴T(1/s) (`target_scale`).
  Key identity `large_identity`: largePoly 203 9 (s/n) (1/s) (S − 12n/s) = (s/n)(1−1/n)(1−2/n)(1−3/n)·E,
  where E > 0 is exactly the strict sampling inequality. `large_real` turns it into cr(H) > s⁴T(1/s).
- Main.lean split: Defs.lean (statement, reduction, named inputs), Main.lean (assembly).
  `albertson_of` no longer takes `LargeGlue`. Axioms: propext, Classical.choice, Quot.sound.
- Remaining hypotheses: SmallCasesHyp, BK4aHyp, AckermanHyp, HararyHillHyp, SmallExcessHyp, NearGlue, BoundedGlue.

## 2026-12-04: near and bounded range glue proved; Ackerman reduced to the 0-pentagon lemmas
- `AlbertsonA.nearGlue : NearGlue` (Near.lean, NearAlg.lean). Sadhu Prop. 4.4, c ≥ 6. Main case: reserved
  routing (L4.3) + smoothing (L4.4) + superadditivity + Kleitman on K_{c,b} + `near_arith`. Residual case
  (s ≤ 5c, s ≤ 45, which contains Sadhu's 19 pairs): 12-vertex sampling with BK 4(b), Gallai's bound and
  J(n/s, 1/s) > 0 (`near_real`). The NearGlue premise now includes HararyHillHyp, which the residual
  case needs and `albertson_of` already assumes.
- `AlbertsonA.boundedGlue : BoundedGlue` (Bounded.lean, BoundedLemmas.lean, BoundedAlg.lean,
  CliqueSample.lean, CliqueAlg.lean). Sadhu Prop. 5.2 + L5.1: take a maximum clique Q, w = |Q| < s,
  t = n − w, and evaluate the certificate at the graph point (n/s, w/s, 1/s).
  - Ordinary leaf: sampling with BK 4(b) rounded to 5m − ⌊203(p−2)/9⌋, the edge primitive m ≥ s²μ
    (`mu_le`, from minimum degree, Gallai and Theorem 3.4 `clique_edge`), then `ordinary_real`.
  - Clique leaf: two-part sampling (`clique_sampling`), edge counts by type
    (`edges_in_clique`, `edge_split`, `out_deg`), c₀ ≥ cr(K_w) ≥ C_w (`cq_bound`, `cn_eq`), the index
    rule (`index_graph`, `index_max`), then `clique_avg` and `clique_real`.
  - Gallai's bound is unconditional (`gallai_edge'`), so no Kostochka–Stiebitz input is used.
- Ackerman (foundations branch `albertson-foundations`):
  - `Albertson/AckQ1.lean`: **Prop. 2.11** (`prop211`, both cases: the wedge behind the giving
    crossing–crossing edge puts four crossings on the opposite edge of G, so the far neighbour of
    the 1-triangle has two real corners; an empty Step-3 wedge gives two crossed A–B edges, excluded
    by NoParX). Then `ch5_q1`, and **Prop. 2.13** `ch5_nonneg`: every face except a 0-pentagon has
    ch₅ ≥ 0. The min-degree hypothesis turned out to be unnecessary.
  - `Albertson/AckStep6.lean`: Step 6 as a flow (`fl6`: a face with ch₅ ≥ 0 shares ch₅ equally among
    its negative 0-pentagon vertex-neighbours). `ch6_nonneg` and `dens6_of_pent6` reduce
    |E| ≤ 6(n−2) to the per-pentagon inequality `Pent6`, which is exactly Ackerman's Lemmas
    2.19/2.20/2.21/2.26/2.27.
  - `Albertson/AckCoreOf.lean`: `ackCore_of_pent6` (the plane map of the planarization satisfies
    Euler, Faces3, Local 4, NoParX and FaceSimple, the last being Obs. 2.2) and
    `density4_of_pent6 : AckPent6Hyp → KPlanarDensity V 4 6`.
  - Assembly: `AckPentHyp`, `ackerman_of_pent`, `main_of_pent`.
  - `Albertson/AckP214.lean`: **Prop. 2.14** (`p214`, `p214_gen`: |P(f)| ≤ |P'(f)| ≤ |f| − |V(f)|
    and the share bound `share_ge`), plus `recv_one`/`recv_two` (a negative 0-pentagon receives at
    least the shares of its giving faces), the bookkeeping for Lemmas 2.19–2.27.
  - `Albertson/AckP216.lean` (foundations `57b21b2`): **Prop. 2.16** (`p216`, `p216_nonneg`).
    The setting: a negative 0-pentagon giving in Step 1 through e₀ and e₁, and through e₃ to a
    0-triangle or to a 1-triangle with one wedge quadrilateral. Such a pentagon gets ≥ 2/3 from
    f₀. New tools for the remaining 0-pentagon lemmas:
    - `real_end` (five crossings are too many);
    - `wedge_empty_Ed` / `wedge_empty_Gd` (empty wedges);
    - `nb_fr0` (the face across a giving edge has no real corner);
    - `pv_card_lt` (the P'(f) bound with one excluded corner).

### Open inputs after this session (hypotheses of `main_of_pent`) and what each needs
1. `SmallCasesHyp` (5 ≤ s ≤ 18). s = 5 is *equivalent* to the Four Colour Theorem; s = 6 uses the
   4CT (Oporowski–Zhao); s = 7 uses Borodin (1-planar ⇒ 6-colourable). The Lean 4CT ports (Emery,
   MIT; Barish, Apache-2.0; Wang, Apache-2.0) are on Lean v4.34/v4.35, not v4.33.1. They need a
   backport and a bridge from Pegden drawings with cr = 0 to their planar-map statement.
   8 ≤ s ≤ 18 has a uniform sampling route (SMALLCASES_PLAN.md §2). It needs the r+2 structure
   lemma, cr(TK_r) ≥ cr(K_r) and a tail argument.
2. `BK4aHyp`: Büngener–Kaufmann Thm 4(a), a discharging proof of the same kind as Ackerman's.
3. `AckPentHyp`: Ackerman Props. 2.17, 2.18, 2.22–2.25 and Lemmas 2.19–2.21, 2.26, 2.27. This is
   case analysis on 0-pentagons: wedge chains plus the four-crossings count, as in Prop. 2.11.
   Done so far: Props. 2.14 and 2.16 and the Step 6 bookkeeping.
4. `HararyHillHyp`: cr(K_r) ≤ Z(r). This needs an explicit polygonal drawing of K_r (the cylindrical
   Harary–Hill/Blažek–Koman drawing) inside the `Drawing` framework, with its crossings counted.
5. `SmallExcessHyp`: s ≥ 19, n ≤ s + 5. This needs the Barát–Tóth Cor. 11 / Luiz–Richter
   subdivision lemma, plus cr(TK_s) ≥ cr(K_s) by smoothing degree-2 vertices.

### Left to Solve status (checked 2026-12-04)
- The site still shows the old statement and credits #47739, which proves only the `ncard`
  loophole. The corrected-statement PR #58236 is open. The merger bot rejects it structurally (a
  pull request must add exactly one file), and trnorga agrees it needs a manual merge by the desk
  owner.
- Until #58236 merges, any proof or reduction filed against the corrected statement would be
  rejected as filed-early. A full proof must also be one self-contained file checked in 30 min /
  7 GB. The present development (821 modules, including the vendored Schoenflies/Tablet chain)
  does not fit that format. A submission would need the open inputs closed first, then a
  single-file extraction.
