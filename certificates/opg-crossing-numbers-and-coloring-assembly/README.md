# Albertson's conjecture: assembly skeleton

`AlbertsonA/Main.lean` states the genuine conjecture: `main` of
`statements/opg-crossing-numbers-and-coloring.lean`, the corrected statement of open-math-agents
PR #58236, restated verbatim. It proves it (`AlbertsonA.main_of_pent`, axioms: propext,
Classical.choice, Quot.sound) from explicit named hypotheses only. No `sorry`, no axioms.

Route: A. Sadhu, *A Proof of Albertson's Conjecture*, arXiv:2609.01682v3 (§6).

**Proved and used here:**
- critical subgraphs (`AlbertsonComb.exists_critical_subgraph`);
- monotonicity of `crossingNumber` and `cr(K₄) = 0` (`Albertson.Regression`), so s ≤ 4 is closed;
- BK 4(b) from 4(a) + Ackerman (`KPlanar.bk4b_of`);
- Kleitman (`AlbertsonK.kleitmanHyp`);
- smoothing L4.4 (`AlbertsonK.smoothing`);
- the kernel-checked certificates (`AlbertsonCert`: bounded range without K–S, near `J`, large `H`);
- the three range assemblies: `nearGlue` (Prop. 4.4, `Near.lean`), `boundedGlue`
  (Prop. 5.2 / L5.1, `Bounded.lean`), `largeGlue` (Prop. 5.3, `Large.lean`);
- Ackerman's Theorem 4 (4-planar ⇒ m ≤ 6(n−2)) from his `0`-pentagon lemmas
  (`ackerman_of_pent`; foundations `AckQ1`, `AckStep6`, `AckCoreOf`: Steps 1–6, Props. 2.6–2.13).

**Open (hypotheses of `main_of_pent`):**

| Hypothesis | Content | Module |
|---|---|---|
| `SmallCasesHyp` | Albertson for 5 ≤ s ≤ 18 (see SMALLCASES_PLAN.md); s = 5 is equivalent to the Four Colour Theorem, s = 6 uses it, s = 7 uses Borodin | 9 |
| `BK4aHyp` | Büngener–Kaufmann Thm 4(a), cr ≥ 37/9 m − 155/9 (n−2) | 3c |
| `AckPentHyp` | Ackerman Lemmas 2.19, 2.20, 2.21, 2.26, 2.27: negative `0`-pentagons are repaid in Step 6 | 3c |
| `HararyHillHyp` | cr(K_r) ≤ Z(r): an explicit drawing of K_r with Z(r) crossings | 2 |
| `SmallExcessHyp` | s ≥ 19, n ≤ s+5: Barát–Tóth / Luiz–Richter subdivision + cr(TK_s) ≥ cr(K_s) | 5 |

`main_of` is the same theorem with `AckermanHyp` (the full 4-planar density bound) in place of
`AckPentHyp`.

Build: `./mke.sh Main` with `.leanpath` = Kleitman chain + foundations + combinatorics +
certificate oleans (all Lean/Mathlib v4.33.1).
