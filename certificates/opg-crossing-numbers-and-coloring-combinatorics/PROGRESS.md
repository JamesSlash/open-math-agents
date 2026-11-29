# PROGRESS albertson-comb
- 01:50 start. Mathlib v4.33.1 & LeanPool: no vertex-critical graphs, no join χ, no Gallai (LeanPool GoldbergSeymour/Critical = edge-colouring only). Building from scratch.
- 02:05 Critical.lean OK (IsCritical, colorable, chromaticNumber=k, le_degree (Dirac), card_edges 2m≥(k-1)n, exists_critical_subgraph); axioms std. Next Join.lean.
- 02:12 Join.lean OK (join, colorable_join_iff, chromaticNumber_join additivity). Next Decomp.lean: iso invariance, factors of critical join critical, complement-disconnected ⇒ join.
- 02:25 Decomp.lean OK. Checkpoint 1; pushing.
- 01:45 pushed 76f6a2e4 to JamesSlash:albertson-combinatorics (earlier note times approximate). Next: Gallai E5 (Stehlík), factor size ≥2k_i-1, E6, L3.1–T3.4.
- 02:00 Session 2. Plan for Gallai E5: Stehlík's proof in the form of Stiebitz–Storch–Toft, J. Comb. 7 (2016) §6 (Prop 6.1–6.3, Claims 6.4.1–6.4.3); 6.4.1's shortest-path argument is recast as a shortest "alternating chain" a_t ~ϕ2 b_t ~ϕ1 a_{t+1} via Nat.find. Same paper, Main Thm 2 = Gallai edge bound E6 (m ≥ C(n,2) − p² − 1, n = k+p).
  Files: Gallai1 (iso sets, glue lemma, iso_adj), Gallai2 (chains, Claim 6.4.1), Gallai3 (6.4.2, 6.4.3, theorem).
- 01:54 Gallai1.lean OK (Iso1/isoSet, image_eq_univ, closed_card, iso_adj, glue_exists, glue_closed, iso_glue). Writing Gallai2 (chains + Claim 6.4.1).
- 01:56 Gallai2.lean OK (chains, 4 shortcut lemmas, 7 minimality lemmas). Writing Gallai3 (exchange ⇒ no minimal Good chain).
- 01:58 Gallai3.lean OK (no_min_good: exchange argument of Claim 6.4.1). Writing Gallai4 (6.3b, 6.4.1, 6.4.2, 6.4.3, Gallai's theorem).
- 01:59 Gallai4.lean OK (claim641, same_comp, claim642, claim643). Next: Gallai5 final theorem + counting; then E6 (reading SST §8 proof).
- 02:40 Gallai5.lean OK: IsCritical.exists_iso, stehlik (∃ colouring with I(f) = {v}), gallai (n ≥ 2k−1), compl_not_connected_of_card_le, gallai_join (L2.5), factor_size. Axioms std. Full rebuild of all 8 files ≈ 35 s.
- FINDING (E6 obstruction): Gallai's bound at n = 2k−2 for G = K1 ∨ H0 is algebraically identical to the n0 = 2k0−1 bound for H0
  (2m(H0) ≥ 2k0² − 2k0 − 2). So E6 on n ≤ 2k−2 is NOT independent of the n = 2k−1 case: the noKS route avoids μ_G at n = 2r−1 graph
  points, but proving μ_G at n ≤ 2r−2 still needs, for indecomposable critical H0 with n0 = 2k0−1, excess 2m − (k0−1)n0 ≥ k0 − 3
  (Dirac 1957). SST 2016 Thm 8.5 uses Kostochka–Yancey there; the other cases (Case 3) need only δ ≥ k−1 + Gallai.
  Note SST Thm 8.2 credits Gallai with 2 ≤ p ≤ k−1 (incl. n = 2k−1), which conflicts with audit G3's attribution.
- 02:03 pushed b539c0da (Gallai E5 + L2.5). Stopped at checkpoint; next: Dirac excess (k−3) for E6, then module 4.
- 02:11 Session 3. Terminal1.lean (NoIndep3, card_le_of_noIndep3, part/cross, induce_part_connected, induce_of_complete, kf, part_critical, card_part |C|=2k_C-1, sum_kf Σk_C=k) and Terminal2.lean (terminal_arith ψ-superadditivity, **terminal = Sadhu L3.3**: ℓ≤c, n=2k−ℓ, m ≥ C(2k−ℓ,2) − (k−ℓ)(c−ℓ+1) − ⌊(c−ℓ+1)/2⌋). Axioms std. ω(H)≤c stated as ∀ clique s, |s|≤c; ℓ = #components of Hᶜ.
- 02:32 Dirac route: DKS proof (Kostochka notes 2016, Thm 3). Dirac1 (cut_ge edge-connectivity via cyclic colour shift, clique_eq_univ, adj_of_card_eq) and Dirac2 (glue graph H(G;y,z), glue_package = relations (4)-(6)) compile, axioms std. Next Dirac3 main induction.
- 02:36 Dirac3.lean OK: **dirac** (k≥4, k-critical, n>k ⇒ (k−1)n + k−3 ≤ 2m), full theorem by strong induction (DKS proof). Axioms std. Next: E6.
- 02:38 E6.lean OK: compl_edges_le (m(Hᶜ) ≤ (n−k)²+1), gallai_edge, gallai_edge' (Sadhu form, all n, all k≥1). Axioms std. Next: L3.1, C3.2, T3.4.
- 02:47 Module 4 done: Descent1 (L3.1 deletion_bounds), Descent2 (C3.2 descent), Descent3 (T3.4 clique_edge; paper identities checked by ring). Axioms std.
- Session 5 (module 6, combinatorial half). Shannon.lean: **shannon** (loopless multigraph, max degree q ⇒ proper ⌊3q/2⌋-edge-colouring; Kempe-chain proof). Routing1–7: avg_branch (L4.1 averaging), factors from components of Gᶜ, private entrance maps, auxiliary multigraph J + Shannon colouring, pool inequality, routes, **route_disjoint**, **route_reserve**, ntriv_count (4τ ≤ c(c+1)), passage bounds; Routing7: `ReservedImmersion` structure and **reserved_routing** (Sadhu L4.3, after Fox–Pach–Suk SoCG 2025). Smoothing (L4.4) is the explicit hypothesis `SmoothingHyp` (drawing side; not proved). Axioms std.
- Kleitman (cr K_{5,n} = Z(5,n), to discharge `KleitmanHyp`): plan only, see KLEITMAN_PLAN.md — huge (needs Jordan-curve-level topology on polygonal drawings); not started.
