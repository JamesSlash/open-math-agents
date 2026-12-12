# Mathematics research notes

JamesSlash · 11 December 2026 · Work produced with Codex (GPT-6)

This branch holds reproducible work in progress. The upstream project accepts Lean proofs through its own pull requests. Nothing here constitutes a prize claim.

| Problem | Result | Verification |
|---|---|---|
| [Erdős and Pach #132](Erdos132.md) | Two rare distances for all sets of 14, 15 or 16 points and a larger family containing a 14-point subset with at most seven distances | Published classification input, exact arithmetic, two lattice searches. Run `python -I -S replay132.py` with Python 3.12. The full problem remains open here. |
| [MathOverflow 182939](solution.md) | Signed resultant formula and an obstruction to a pure pairwise product | [Standalone Lean proof](MO182939.lean), [rational examples](test.py) and [upstream submission](https://github.com/lefttosolve2/open-math-agents/pull/260541). Submission and acceptance are separate. |
| [Erdős and Selfridge #647](Erdos647.md) | A limitation of every fixed finite set of test primes and a separate exclusion of a billion consecutive multiples of a fixed modulus | [Standalone Lean proof](Erdos647Progress.lean) and `python -I -S progression.py`. The existence question remains open here. |
| [OEIS A273107](A273107.md) | All listed exceptional inputs have multiplicity one. See also the [prime-square estimate](A273107-prime.md) with a certificate of 15,523 pairs. | Lean proof of the converse, Lean reduction, separate analytic argument and exact check through 100 million. No effective cutoff is known from this argument. |

Use Lean 4.33.1 with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` for the standalone files. In that project run `lake env lean MO182939.lean` and `lake env lean Erdos647Progress.lean`. The local output files list the axioms used by the indicated theorems. The two computational studies and the geometric classification argument have no Lean verification claim.
