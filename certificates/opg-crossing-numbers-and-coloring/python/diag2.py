from boxes import *; from search import *
p='aAABBBXbAXbAaaaaaabbbbbx'
bx=box_of(p); print([tuple(map(float,i)) for i in bx])
K=Q(407,18)
import itertools
prims=edge_primitives(bx)
# evaluate best test pointwise at corners (as degenerate tiny box via polynomial evaluate)
for corner in itertools.product(*bx):
    best=-1e18
    for t in prims:
        mu=prims[t]
        for s in range(4,80):
            if s*corner[2]<=corner[0]: best=max(best,float(ordinary(s,mu,K).evaluate(corner)))
        for u in range(4,45):
            for v in range(4,40):
                ps=clique(u,v,mu,K)
                best=max(best,float(min(ps[j].evaluate(corner) for j in (2,3,4))))
    print([float(c) for c in corner], 'r=',float(1/corner[2]), 'best', best)
