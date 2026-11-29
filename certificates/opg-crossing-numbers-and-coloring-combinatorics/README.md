# Albertson's conjecture: colour-critical graph combinatorics (modules 1, 4, 5)

Lean 4 / Mathlib `v4.33.1`. Part of the JamesSlash formalization effort for
A. Sadhu, "A Proof of Albertson's Conjecture" (arXiv:2609.01682v3). The mathematics is classical:
G. A. Dirac (minimum degree of critical graphs, 1951–52), T. Gallai (Kritische Graphen I/II, 1963).
Mathlib and LeanPool contain no vertex-colour-critical graph theory, joins, or Gallai's theorems,
so everything here is built from scratch on `SimpleGraph`. Not an upstream submission.

## Proved (no sorry/admit/native_decide/axioms; `#print axioms` = propext, Classical.choice, Quot.sound)
* `Critical.lean`: `IsCritical G k` (not (k-1)-colourable, every proper `Subgraph` is);
  `IsCritical.colorable`, `IsCritical.chromaticNumber` (= k), `IsCritical.le_degree` (δ ≥ k-1),
  `IsCritical.card_edges` (2m ≥ (k-1)n, Sadhu L2.4 first part),
  `exists_critical_subgraph[_of_chromaticNumber]`.
* `Join.lean`: `join G H`, `colorable_join_iff`, `chromaticNumber_join` (χ(G∨H) = χG + χH).
* `Decomp.lean`: `IsCritical.of_iso`, `IsCritical.join_left/right` (factors of a critical join are
  critical, indices add), `IsCritical.decompose_of_compl_not_connected` (structural part of L2.5).

## Remaining
* Gallai's theorem (E5): k-critical with n ≤ 2k-2 ⇒ complement disconnected (Stehlík 2003 / Molloy 1999).
* |G_i| ≥ 2k_i - 1 for non-singleton factors; Gallai edge bound E6 (n ≤ 2k-2; noKS route, so n = 2k-1 not needed).
* L3.1, C3.2, L3.3, T3.4 (module 4).

## Build
`./mk.sh Critical Join Decomp` (LEAN_PATH from `.leanpath`, Mathlib cache of /workspace/albertson/fc), ~15 s total.
