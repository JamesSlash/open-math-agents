import itertools, numpy as np
from joint import solve, D, nodes
idx={o:i for i,o in enumerate(nodes)}
# all survivors
sv=[]
for F in itertools.combinations(range(24),5):
    if not all(D[a,b] in (0,2) for a,b in itertools.combinations(F,2)): continue
    X=[x for x in range(24) if all(D[x,v]==1 for v in F)]
    for x1 in X:
        for x2 in X:
            if x1<=x2 and D[x1,x2]<=4 and D[x1,x2]%2==0: sv.append((F,x1,x2))
print(len(sv), "all infeasible:", not any(solve([nodes[v] for v in F]+[nodes[x1],nodes[x2]],
      {(u,v):(2 if v<5 else (4 if u==5 else 1)) for u,v in itertools.combinations(range(7),2)}) for F,x1,x2 in sv))
F,x1,x2=sv[0]
full=[nodes[v] for v in F]; rho=nodes[x1]
def yv(lab,u,v):
    a,b=lab[u],lab[v]
    if a=='F' and b=='F': return 2
    if a=='x' and b=='x': return 4
    return 1
for nf in range(0,6):
  for nx in (1,2):
    for S in itertools.combinations(range(5),nf):
        rots=[full[s] for s in S]+[rho]*nx; lab=['F']*nf+['x']*nx
        y={(u,v):yv(lab,u,v) for u,v in itertools.combinations(range(len(rots)),2)}
        if len(rots)>=2 and not solve(rots,y): print("UNSAT core: F",S,"x count",nx); break
# Zarankiewicz sanity
r=(0,1,2,3,4); rr=(0,4,3,2,1); rots=[r]*4+[rr]*3
y={(u,v):(4 if (u<4)==(v<4) else 0) for u,v in itertools.combinations(range(7),2)}
print("Zarankiewicz feasible:", solve(rots,y))
