import itertools, numpy as np
from joint import cyc
D=np.load('D.npy'); nodes=[(0,)+p for p in itertools.permutations(range(1,5))]
BP=list(itertools.combinations(range(5),2)); BT=list(itertools.combinations(range(5),3))
WP=list(itertools.combinations(range(6),2)); WT=list(itertools.combinations(range(6),3)); W4=list(itertools.combinations(range(6),4))
V={tuple(int(cyc(q,*t)) for t in itertools.combinations(range(4),3)) for q in itertools.permutations(range(4))}
def sols(r,s,y):
    return [b for b in range(1024) if bin(b).count('1')<=y and all(((b>>BP.index((i,j)))&1)^((b>>BP.index((i,k)))&1)^((b>>BP.index((j,k)))&1)==int(cyc(nodes[r],i,j,k)==cyc(nodes[s],i,j,k)) for i,j,k in BT)]
bad=0; total=0; star=0
for rho in range(24):
    F=sorted(v for v in range(24) if D[rho,v]==1); rots=F+[rho]
    opts=[sols(rots[u],rots[v],2 if v<5 else 1) for u,v in WP]
    for ch in itertools.product(*opts):
        total+=1
        p={WP[t]:ch[t] for t in range(15)}
        def c(q,t):
            u,v,w=t; k=BP.index(q)
            return 1^((p[(u,v)]>>k)&1)^((p[(u,w)]>>k)&1)^((p[(v,w)]>>k)&1)
        if any(c((i,j),t)^c((0,i),t)^c((0,j),t) for i,j in BP if i>0 for t in WT): star+=1; continue
        ok=False
        for S in W4:
            ts=list(itertools.combinations(S,3))
            cand=[pat for pat in V if all(tuple(a^c((0,j),t) for a,t in zip(pat,ts)) in V for j in range(1,5))]
            if not cand: ok=True;break
        if not ok: bad+=1
print("configs*choices",total,"killed by (*)",star,"not killed locally",bad)
