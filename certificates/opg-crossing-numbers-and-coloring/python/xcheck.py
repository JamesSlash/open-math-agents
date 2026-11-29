import sys, re, ast
from fractions import Fraction as Q
sys.path.insert(0, '/workspace/albertson-audit/src/zenodo/repo')
from sampling import edge_primitives, large_order_polynomial, ROOT
from search import ordinary, clique
from polynomials import Polynomial
txt = open('/workspace/albertson-cert/scratch/X1.out').read()
txt = txt.replace('(', '[').replace(')', ']')
data = ast.literal_eval(txt)
def todict(lst): 
    d = {}
    for (m, c) in [((a, b, e), c) for [[a, [b, e]], c] in lst] if False else []: pass
    for item in lst:
        mono, c = item
        a, b, e = mono
        d[(a, b, e)] = d.get((a, b, e), 0) + c
    return {k: v for k, v in d.items() if v}
prims = edge_primitives(((Q(5,4),Q(3)),(Q(0),Q(1)),(Q(0),Q(1,19))))  # box only matters for availability
ok = True
polys, L203, L407 = data
for t, (cl, od) in zip(['D','G','Q2','Q3','R'], polys):
    mu = prims.get(t)
    if mu is None:
        # recompute ignoring guards
        import sampling; from sampling import RHO, B, X
        d = 3 - RHO
        mu = {'Q3': (3+d*d-6*B*d+6*B*B)/2-3*X, 'R': (3-B*d)/2-(Q(3,2)+2*B-Q(3,2)*d)*X-Q(3,2)*X*X}[t]
    py = clique(14, 11, mu, Q(203, 9))
    for j, lp in zip([2, 3, 4], cl):
        a = todict(lp); b = {k: 128*v for k, v in py[j].terms.items()}
        ok &= (a == b); print(t, j, a == b)
    a = todict(od); b = {k: 128*v for k, v in ordinary(23, mu, Q(203, 9)).terms.items()}
    ok &= (a == b); print(t, 'F', a == b)
H, _ = large_order_polynomial()
a = todict(L203); b = {k: 128*9*v for k, v in H.terms.items()}
print('H203', a == b); ok &= a == b
print('ALL MATCH' if ok else 'MISMATCH')
