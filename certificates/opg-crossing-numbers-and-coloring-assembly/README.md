# Albertson's conjecture: assembly skeleton

`AlbertsonA/Main.lean` states the genuine conjecture: `main` of
`statements/opg-crossing-numbers-and-coloring.lean`, the corrected statement of open-math-agents
PR #58236, restated verbatim. It proves it (`AlbertsonA.main_of`, axioms: propext,
Classical.choice, Quot.sound) from explicit named hypotheses only. No `sorry`, no axioms.

Route: A. Sadhu, *A Proof of Albertson's Conjecture*, arXiv:2609.01682v3 (§6).

**Proved and used here:**
- critical subgraphs (`AlbertsonComb.exists_critical_subgraph`);
- monotonicity of `crossingNumber` and `cr(K₄) = 0` (`Albertson.Regression`), so s ≤ 4 is closed;
- BK 4(b) from 4(a) + Ackerman (`KPlanar.bk4b_of`);
- Kleitman (`AlbertsonK.kleitmanHyp`);
- smoothing L4.4 (`AlbertsonK.smoothing`);
- the kernel-checked certificates (`AlbertsonCert`: bounded range without K–S, near `J`, large `H`).

**Open (hypotheses of `main_of`):**

| Hypothesis | Content | Module |
|---|---|---|
| `SmallCasesHyp` | Albertson for 5 ≤ s ≤ 18 (see SMALLCASES_PLAN.md) | 9 |
| `BK4aHyp` | BK Thm 4(a), cr ≥ 37/9 m − 155/9 (n−2) | 3c |
| `AckermanHyp` | 4-planar ⇒ m ≤ 6(n−2) | 3c |
| `HararyHillHyp` | cr(K_r) ≤ Z(r) | 2 |
| `SmallExcessHyp` | s ≥ 19, n ≤ s+5: BT/LR subdivision + cr(TK_s) ≥ cr(K_s) | 5 |
| `NearGlue` | Prop. 4.4, c ≥ 6, from Kleitman, smoothing, BK 4(b), `J` | 6/7 |
| `BoundedGlue` | Prop. 5.2 / L5.1, from Kleitman, BK 4(b), Harary–Hill, certificate | 7 |
| `LargeGlue` | Prop. 5.3, from BK 4(b), Harary–Hill, `H` | 7 |

The glue hypotheses take the proved inputs as premises. The assembled theorem discharges those
premises, so each glue statement says exactly what remains: the graph-to-polynomial translation
(module 7) and the range assemblies.

Build: `./mke.sh Main` with `.leanpath` = Kleitman chain + foundations + combinatorics +
certificate oleans (all Lean/Mathlib v4.33.1).
