"""G3: re-certify the 3 boxes whose mu_G witness relies on Kostochka-Stiebitz at n = 2r-1."""
from boxes import *
from search import *
recs = read('../data/bounded.cert')
bad = ['aAABBBXBa', 'aAABBBXbaXBa', 'aAABBBXbaXba']
new = []
for rec in recs:
    path = rec[0]
    bx = box_of(path)
    if rec[4] == 'G' and not gallai_safe(bx):
        assert path in bad, path
        print('re-certifying', path, rec)
        L = certify(path, bx, 0, maxdepth=6)
        assert L, path
        for p, w in L:
            print('   ', p, w[:4], float(w[4]))
            new.append([p, w[0], str(w[1]), str(w[2]), w[3]])
    else:
        new.append(rec)
open('../data/bounded_noKS.cert', 'w').write('\n'.join(' '.join(r) for r in new) + '\n')
print('leaves', len(new))
