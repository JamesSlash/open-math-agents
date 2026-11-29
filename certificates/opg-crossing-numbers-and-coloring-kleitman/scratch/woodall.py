import itertools, numpy as np
m=5
A=range(m)
# cyclic orders: permutations starting with 0
cyc_orders=[(0,)+p for p in itertools.permutations(range(1,m))]
def pos(o): return {a:i for i,a in enumerate(o)}
def cyc(o,i,j,k):
    p=pos(o); a,b,c=p[i],p[j],p[k]
    return (a<b<c) or (b<c<a) or (c<a<b)
pairs=list(itertools.combinations(A,2))
def w(o1,o2):
    # find x in Z2^pairs with x_ik+x_jk = [cyc1==cyc2] for all distinct i,j,k
    best=None
    for bits in range(1<<len(pairs)):
        x={pairs[t]:(bits>>t)&1 for t in range(len(pairs))}
        def X(a,b): return x[(min(a,b),max(a,b))]
        ok=all((X(i,j)+X(i,k)+X(j,k))%2==int(cyc(o1,i,j,k)==cyc(o2,i,j,k)) for i,j,k in itertools.combinations(A,3))
        if ok:
            c=bin(bits).count('1')
            best=c if best is None else min(best,c)
    return best
N=len(cyc_orders)
W=np.zeros((N,N),dtype=int)
for a in range(N):
    for b in range(N):
        W[a,b]=w(cyc_orders[a],cyc_orders[b])
print(sorted(set(W.flatten())))
print("diag",set(np.diag(W)))
rev=lambda o:(o[0],)+tuple(reversed(o[1:]))
idx={o:i for i,o in enumerate(cyc_orders)}
print("w(o,rev o)",set(W[i,idx[rev(o)]] for i,o in enumerate(cyc_orders)))
M=W-2*np.ones((N,N))
ev=np.linalg.eigvalsh(M)
print("eig min",ev.min(), "eigs", np.round(sorted(ev),3))
np.save('/workspace/albertson-kleit/scratch/W.npy',W)

# analysis
N=len(cyc_orders)
Wm=np.array(W)
print("W-2J eig", np.round(sorted(np.linalg.eigvalsh(Wm-2)),3))
# parity structure of w
par=Wm%2
import itertools as it
# check w ≡ s(a)+s(b) mod 2 for some s
for sv in range(1<<N):
    pass
s0=[par[0][b] for b in range(N)]  # guess s(b)=par[0][b] (s(0)=0 since diag even)
print("w parity = s(a)+s(b):", all(par[a][b]==(s0[a]+s0[b])%2 for a in range(N) for b in range(N)))
print("s counts", sum(s0))
# min of c^T (W) c over integer c, sum n, small n by local search/DP brute force
from functools import lru_cache
def minQ(n):
    best=[10**9]
    def rec(start,left,c):
        if left==0:
            Q=sum(Wm[a][b] for x,a in enumerate(c) for b in c[x+1:])
            best[0]=min(best[0],Q);return
        for a in range(start,N): rec(a,left-1,c+[a])
    rec(0,n,[]);return best[0]
for n in range(2,7): print(n,minQ(n), (n//2)*((n-1)//2)*4)
