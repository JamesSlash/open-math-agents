import itertools, numpy as np
from joint import cyc
D=np.load('D.npy'); nodes=[(0,)+p for p in itertools.permutations(range(1,5))]
BP=list(itertools.combinations(range(5),2)); BT=list(itertools.combinations(range(5),3))
WP=list(itertools.combinations(range(6),2)); W4=list(itertools.combinations(range(6),4))
def cycN(a,b,c): return (a<b<c) or (b<c<a) or (c<a<b)
V={tuple(int(cycN(*[q[x] for x in t])) for t in itertools.combinations(range(4),3)) for q in itertools.permutations(range(4))}
def sols(r,s,y):
    return [b for b in range(1024) if bin(b).count('1')<=y and all(((b>>BP.index((i,j)))&1)^((b>>BP.index((i,k)))&1)^((b>>BP.index((j,k)))&1)==int(cyc(nodes[r],i,j,k)==cyc(nodes[s],i,j,k)) for i,j,k in BT)]
sig=[(0,)+p for p in itertools.permutations(range(1,6))]
surv=0; cnt=0
for rho in range(24):
    F=sorted(v for v in range(24) if D[rho,v]==1); rots=F+[rho]
    opts=[sols(rots[u],rots[v],2 if v<5 else 1) for u,v in WP]
    for ch in itertools.product(*opts):
        p={WP[t]:ch[t] for t in range(15)}
        def c(j,t):
            u,v,w=t; k=BP.index((0,j))
            return 1^((p[(u,v)]>>k)&1)^((p[(u,w)]>>k)&1)^((p[(v,w)]>>k)&1)
        for s0 in sig:
            o0=lambda t: int(cycN(s0[t[0]],s0[t[1]],s0[t[2]]))
            ok=True
            for j in range(1,5):
                for S in W4:
                    ts=list(itertools.combinations(S,3)); cnt+=1
                    if tuple(o0(t)^c(j,t) for t in ts) not in V: ok=False;break
                if not ok: break
            if ok: surv+=1
print(surv,cnt)
