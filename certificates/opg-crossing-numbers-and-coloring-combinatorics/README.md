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

* `Gallai1–5.lean`: **Gallai's theorem (E5)** `gallai`: k-critical with connected complement ⇒ n ≥ 2k−1;
  `stehlik` (every v: a k-colouring whose only singleton class is {v}); `gallai_join` (Sadhu L2.5:
  n ≤ 2k−2 ⇒ join of a- and b-critical induced subgraphs, a+b = k); `factor_size`.
  Proof: M. Stehlík, JCTB 89 (2003), as presented by Stiebitz–Storch–Toft, J. Comb. 7 (2016) §6;
  the shortest-path step of Claim 6.4.1 is recast as shortest alternating chains.
* `Terminal1–2.lean`: **Sadhu Lemma 3.3 (terminal factors)** `terminal`: H k-critical, α(H) ≤ 2,
  ω(H) ≤ c, ℓ = #components of Hᶜ ⇒ ℓ ≤ c, n = 2k−ℓ, m ≥ C(2k−ℓ,2) − (k−ℓ)(c−ℓ+1) − ⌊(c−ℓ+1)/2⌋.
  Ingredients: factors on components of Hᶜ are k_C-critical (`part_critical`), |C| = 2k_C−1
  (`card_part`, from `gallai`), Σ k_C = k (`sum_kf`), ψ-superadditivity (`terminal_arith`).
* `Dirac1–3.lean`: **Dirac's theorem (1957)** `dirac`: k ≥ 4, G k-critical, n > k ⇒
  2m ≥ (k−1)n + k − 3 (the full theorem, all n). Proof of Deuber–Kostochka–Sachs as in
  A. Kostochka, *Sparse color-critical graphs* (lecture notes, 2016), Thm 3: minimal counterexample,
  identification graph H(G;y,z) and its critical subgraph G* (`glue_package`), Dirac's
  (k−1)-edge-connectivity (`IsCritical.cut_ge`, via a cyclic colour shift), Cases 1–2.
* `E6.lean`: **Gallai's edge bound (E6; Sadhu Lemma 2.4 second part)** `gallai_edge'`:
  k-critical ⇒ 2m ≥ (k−1)n + (n−k)(2k−n) − 2 (we get it for all n; equivalently `compl_edges_le`:
  m(Hᶜ) ≤ (n−k)² + 1). Proof: split along components of Hᶜ; factor with n_C ≠ 2k_C−1 by min degree,
  n_C = 2k_C−1 by `dirac` (k_C ≥ 4) or min degree (k_C ≤ 3); then Σ(p_C² + [p_C>0]) ≤ (Σp_C)² + 1.

* `Descent1.lean`: **Sadhu Lemma 3.1 (deletion bounds)** `deletion_bounds`.
* `Descent2.lean`: **Sadhu Corollary 3.2 (descent bound)** `descent`: iterated independent-triple
  deletion down to a terminal `k`-critical graph with `α ≤ 2`, both summed estimates, packaged with
  the terminal data of Lemma 3.3 (`|H_t| = 2k − ℓ`, `1 ≤ ℓ ≤ min(k,w)`, edge bound).
* `Descent3.lean`: **Sadhu Theorem 3.4 (clique-sensitive edge bounds)** `clique_edge`:
  `D ≤ r + w`, (3.5) quadratic bound, (3.6) for `D ≥ 2w`, (3.7) for `D ≤ w` (all as `2m ≥ …` over ℤ).
  The paper's two exact identities for `2(Ξ_L − R)` and `2(Ξ_Q − Q_2)` are checked by `ring`.

* `Shannon.lean`: **Shannon's theorem** (C. E. Shannon, J. Math. Phys. 28, 1949) `Shannon.shannon`:
  a loopless multigraph of max degree q has a proper ⌊3q/2⌋-edge-colouring (Kempe-chain proof).
* `Routing1–7.lean`: **Sadhu Lemma 4.3 (reserved routing)** `reserved_routing`, following the routing
  argument of Fox–Pach–Suk (SoCG 2025): branch sets per Gallai factor (`avg_branch`, Lemma 4.1:
  4τ ≤ c(c+1)), private entrance maps, the auxiliary multigraph coloured by Shannon, the pool
  inequality, edge-disjoint routes (`route_disjoint`) avoiding a reserved `K_{c,b}` (`route_reserve`),
  passage bounds. Packaged as the structure `ReservedImmersion G r c b`.
* `SmoothingHyp` (Routing7): **Sadhu Lemma 4.4 (smoothing cost Λ) is an explicit hypothesis**,
  stated for a generic crossing-number functional. It is drawing-side and not proved here.

## Remaining
* Smoothing (L4.4) on the drawing side. Kleitman's theorem for `KleitmanHyp`: plan and size estimate
  only, in KLEITMAN_PLAN.md (huge).

## Build
`./mk.sh Critical Join Decomp Gallai1 Gallai2 Gallai3 Gallai4 Gallai5 Terminal1 Terminal2 Dirac1 Dirac2 Dirac3 E6 Descent1 Descent2 Descent3 Shannon Routing1 Routing2 Routing3 Routing4 Routing5 Routing6 Routing7` (LEAN_PATH from `.leanpath`, Mathlib cache of /workspace/albertson/fc), ~15 s total.
