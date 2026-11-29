"""Robustness backup: regenerate the bounded-range certificate for BK constant 407/18
(Büngener-Kaufmann GD 2024 conference version) by re-searching / subdividing failing leaves.
Also combines with the G3 (no Kostochka-Stiebitz) guard."""
import sys, time
from boxes import *
from search import *
K407 = Q(407, 18)
src = sys.argv[1] if len(sys.argv) > 1 else '../data/bounded_noKS.cert'
dst = sys.argv[2] if len(sys.argv) > 2 else '../data/bounded_noKS_407.cert'
recs = read(src)

def leaf_ok(bx, kind, p, q, tag, K):
    prims = edge_primitives(bx)
    if tag not in prims or not legal(bx, kind, p, q): return False
    if tag == 'G' and not gallai_safe(bx): return False
    if kind == 'F':
        return minb(ordinary(p, prims[tag], K), bx) > 0
    ps = clique(p, q, prims[tag], K)
    return all(minb(ps[j], bx) > 0 for j in possible_modes(bx, p, q))

fails = []; new = []; nfail = 0; t0 = time.time()
for i, rec in enumerate(recs):
    path, kind, p, q, tag = rec
    bx = box_of(path)
    if leaf_ok(bx, kind, int(p), int(q), tag, K407):
        new.append(rec); continue
    nfail += 1
    L = certify2(path, bx, 0, K=K407, maxdepth=9, log=lambda s: print(s, flush=True))
    if not L:
        print('FAILED', path, flush=True); fails.append(path); new.append(rec); continue
    for pp, w in L:
        new.append([pp, w[0], str(w[1]), str(w[2]), w[3]])
    print(f'{i}/{len(recs)} {path}: {len(L)} leaves  [{time.time()-t0:.0f}s]', flush=True)
open(dst, 'w').write('\n'.join(' '.join(r) for r in new) + '\n')
print('re-certified', nfail, 'leaves; total leaves', len(new), 'UNRESOLVED', fails)
