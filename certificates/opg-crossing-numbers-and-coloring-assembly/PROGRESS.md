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
