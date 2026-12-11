"""Second check of the triangular-lattice enumeration. Standard library, Python >=3.10.
Loads only the list of core representatives and the first check's candidate function.
Recomputes candidates and bounds with different algorithms."""
import itertools as it
from collections import Counter
from math import gcd
from extension132 import independent, candidates
S=(1,3,4,7,9,12,13)
def qv(x,y):return x*x+x*y+y*y
def delta(x,y,m,p):
    return qv(x-m*p[0],y-m*p[1])
def lengths(P,Q):
    x,y,b=P
    u,v,c=Q
    h=qv(x*c-u*b,y*c-v*b)
    k=b*b*c*c
    d=gcd(h,k)
    return (h//d,k//d)
def centers(Y):
    # Enumerate centers by subtracting equations on 3 noncollinear sites.
    # A repeated new value gives a circumcenter. Otherwise use three old labels.
    points=set()
    for A,B,C in it.combinations(Y,3):
        a,b=A[:2]
        u,v=B[0]-a,B[1]-b
        s,t=C[0]-a,C[1]-b
        d=3*(u*t-v*s)
        if d==0:continue
        for r,e,f in it.chain([(0,0,0)],it.product(S,repeat=3)):
            g=qv(u,v)+r-e
            h=qv(s,t)+r-f
            x=g*(s+2*t)-h*(u+2*v)
            y=h*(2*u+v)-g*(2*s+t)
            if r==0 or qv(x,y)==r*d*d:
                z=gcd(x,y,d)*(1 if d>0 else -1)
                points.add(((x+a*d)//z,(y+b*d)//z,d//z))
    # Four old collinear hits determine both possible centers by their heights.
    for (a,b,_),(c,d,_) in it.permutations(Y,2):
        u,v=c-a,d-b
        if qv(u,v)!=1 or (a+2*u,b+2*v,1) not in Y or (a+3*u,b+3*v,1) not in Y:continue
        for r,e in it.product(S,repeat=2):
            if 2*e-r+2 not in S or 3*e-2*r+6 not in S:continue
            j=1+r-e
            if j*j>4*r:continue
            parts=[k for k in range(-5,6) if j*j+3*k*k==4*r]
            assert parts
            for k in parts:
                x=2*a+j*u-k*(u+2*v)
                y=2*b+j*v+k*(2*u+v)
                m=gcd(x,y,2)
                points.add((x//m,y//m,2//m))
    old={(s,1) for s in S}
    return {p for p in points.difference(Y) if len({lengths(p,q) for q in Y}-old)<=5}
def check(Y,V,r,tmax):
    # Encode each normalized squared length by a bit. At a node B, P consists
    # of the remaining points, each with all its edge labels to the chosen set.
    pos={(d,1):i for i,d in enumerate(S)}
    def tag(p,q):
        v=lengths(p,q)
        return pos.setdefault(v,len(pos))
    n0=len(Y)
    m=len(V)
    H=[Counter(tag(p,y) for y in Y) for p in V]
    edges=[[tag(p,q) if p!=q else -1 for q in V] for p in V]
    base=Counter(tag(p,q) for p,q in it.combinations(Y,2))
    assert len(base)==7
    P=[(i,sum(1<<k for k in H[i])) for i in range(m)]
    P.sort(key=lambda z: z[1].bit_count())
    stats=Counter()
    # In an at-most-one-rare example with 7+r distances we only need n>=2*(7+r).
    min_size=max(n0,2*(7+r))
    def visit(n,P,bits,hist):
        if n>tmax:raise AssertionError(('size',n))
        if n>=min_size and bits.bit_count()==7+r:
            assert sum(hist.values())==n*(n-1)//2
            assert sum(v<=n for v in hist.values())>=2
            if n==25 and r==5:assert max(hist.values())>27
            stats[n]+=1
        while n+len(P)>=min_size and P:
            i,g=P.pop()
            B=bits|g
            if B.bit_count()>7+r:continue
            Q=[]
            for j,h in P:
                l=h|1<<edges[i][j]
                if (l|B).bit_count()<=7+r: Q.append((j,l))
            if n+1+len(Q)<min_size:continue
            # The labels and their counts are recomputed from the selected vertices.
            J.append(i)
            h=hist.copy()
            h.update(H[i])
            h.update(edges[i][j] for j in J[:-1])
            visit(n+1,Q,B,h)
            J.pop()
    J=[]
    visit(n0,P,127,base)
    return stats
if __name__=='__main__':
    total=Counter()
    for index,Y in enumerate(independent()):
        C=centers(Y)
        assert C==set(candidates(Y,5))
        V=sorted(C)
        for r,bound in enumerate([16,19,21,24,27,27]):
            stats=check(Y,V,r,bound)
            for n,v in stats.items():total[n,r+7]+=v
        if index%10==0:print(index,sum(total.values()),flush=True)
    print(sorted(total.items()))
