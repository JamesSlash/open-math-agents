# Kleitman odd case — plan (validated numerically, scratch/*.py)

Data of a good (no adjacent crossing) drawing of K_{5,n}: rotations π_u (white u, cyclic order of the
5 blacks), γ_i (black i, cyclic order of whites), and X^{uv}_{ij} = #(ui ∩ vj) + #(uj ∩ vi).
cr = Σ_{u<v} y_uv,  y_uv = Σ_{i<j} X^{uv}_{ij}.

**K_{2,3} parity law** (one geometric lemma, used for white pairs and for black pairs):
  X^{uv}_{ij} + X^{uv}_{ik} + X^{uv}_{jk} ≡ [π_u(ijk) = π_v(ijk)]  (mod 2)
  X^{uv}_{ij} + X^{uw}_{ij} + X^{vw}_{ij} ≡ [γ_i(uvw) = γ_j(uvw)]  (mod 2)
(The per-k form x_ik+x_jk ≡ … is wrong: C_ij = P_i ∪ P_j may self-cross.)
Proof sketch: P_k vs closed path C_ij; parallel copy of P_i; even intersections of closed paths
(Tablet.ClosedPolygonalPathEvenIntersections, after splitting at self-crossings).

**Combinatorial consequences** (finite, `decide`):
 - y_uv ≥ D(π_u,π_v) (min weight of the parity coset = Woodall antidistance; table 24×24, diag 4);
   y_uv ≡ s(u)+s(v) (mod 2) ⇒ cr even for n odd.
 - D(σ,π)+D(π',σ) ≥ 4 when D(π,π')=0.
**Proof of cr ≥ Z(5,2k+1) = 4k²** (induction; even case by `kleitman_of_odd`):
 1. antipodal pair (y_uv = 0): delete u,v; each w pays ≥ 4 ⇒ ≥ 4(k−1)² + 4(2k−1) = 4k².
 2. antipodal-free: deletion averaging + evenness ⇒ cr ≥ 4k²−2 (k ≥ 2; k = 1 direct).
    If cr = 4k²−2: deficits Σ_v (4k−2 − cr(v)) = 2. For "full" v, D−v is optimal for K_{5,2k}
    ⇒ cr_{D−v}(u) = 4k−4 for all u (Prop 6 of arXiv 1210.1988).
    (a) one vertex with deficit 2 ⇒ y = 0 to a full vertex: contradiction.
    (b) two with deficit 1: full pairs y = 2, y(x_i, full) = 1, y(x1,x2) = 2k−2.
        Rotations: full ones distinct, pairwise D ∈ {0,2}, D(x1,·)=1 ⇒ ≤ 5 full (finite) ⇒ k ≤ 3;
        k = 2 rotation-infeasible (finite); k = 3: the K_{5,6} core (5 full + x1) is infeasible
        under both parity laws with γ cyclic orders (finite: 24 configs × 32 parity choices × 720 γ₀).
Validation: SAT on the abstract system gives exactly Z(5,n) for n = 3,4,5.
