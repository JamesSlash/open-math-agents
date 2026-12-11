"""Exact extensions for the triangular-lattice part of Erdős 132. Python 3, standard library."""
from itertools import combinations,product
from collections import Counter
from functools import lru_cache
from pathlib import Path
from math import gcd,isqrt
import json,sys
S=frozenset((1,3,4,7,9,12,13))
def N(x,y): return x*x+x*y+y*y
def norm(p):
    x,y,m=p;return N(x,y), m*m
def reduce(x,y,m):
    g=gcd(x,y,m)*(1 if m>0 else -1)
    return (x//g,y//g,m//g)
def diff(p,q):
    x,y,m=p;u,v,k=q
    return reduce(x*k-u*m,y*k-v*m,m*k)
def lab(p,q):
    a,b=norm(diff(p,q))
    g=gcd(a,b)
    return a//g,b//g
def newlabels(p,Y,r):
    x,y,m=p; mm=m*m
    allowed={a*mm for a in S}
    vals=set()
    for u,v,k in Y:
        assert k==1
        a=N(x-u*m,y-v*m)
        if a in allowed:continue
        if a==0:return None
        vals.add(a)
        if len(vals)>r:return None
    return frozenset((v//gcd(v,mm),mm//gcd(v,mm)) for v in vals)
@lru_cache(None)
def two(dx,dy):
    c=N(dx,dy)
    ans=set()
    for a,b in product(S,repeat=2):
        V=a+c-b
        D=4*a*c-V*V
        if D<0 or 3*isqrt(D//3)**2!=D:continue
        for W in {isqrt(D//3),-isqrt(D//3)}:
            ans.add(reduce(V*dx-W*(dx+2*dy),V*dy+W*(2*dx+dy),2*c))
    return ans
def candidates(Y,r):
    assert r<=5
    # Four collinear core points are consecutive unit-spaced points. If all
    # four have old labels, four times the squared height is 3 times a square.
    for a,b in product(S,repeat=2):
        h=4*a-(1+a-b)**2
        if h>=0 and 2*b-a+2 in S and 3*b-2*a+6 in S:
            assert h==3*isqrt(h//3)**2
    cand=set()
    for (a,b,_),(c,d,_),(e,f,_) in combinations(Y,3):
        u,v,w,z=2*(c-a)+(d-b),c-a+2*(d-b),2*(e-a)+(f-b),e-a+2*(f-b)
        D=u*z-v*w
        if D!=0:
            h=N(c,d)-N(a,b)
            j=N(e,f)-N(a,b)
            cand.add(reduce(h*z-j*v,u*j-w*h,D))
    # With no equal triple in the new labels, at most 2*r points bear new labels.
    for (a,b,_),(c,d,_) in combinations(Y[:2*r+2],2):
        for x,y,m in two(c-a,d-b):cand.add((x+a*m,y+b*m,m))
    return {p:E for p in sorted(cand) if (E:=newlabels(p,Y,r)) is not None}
def readY():
    return [tuple((int(a),int(b),1) for a,b in s['points']) for s in json.loads(Path(__file__).with_name('fourteen.json').read_text())['sets']]
def all_y():
    # Lexicographic minimum at (0,0). The norm bound implies |x|,|y| <= 4.
    B=[(x,y,1) for x in range(5) for y in range(-4,5) if (x,y)>(0,0) and N(x,y) in S]
    def extend(Y,B):
        if len(Y)==14:
            yield tuple(Y)
            return
        for i,p in enumerate(B):
            if len(Y)+i+1>=14:
                yield from extend(Y+[p],[q for q in B[:i] if lab(p,q) in old])
    yield from extend([(0,0,1)],B)
old={(s,1) for s in S}
def canon(Y):
    a=[(x,y) for x,y,_ in Y]
    def shapes():
        nonlocal a
        for _ in range(6):
            a=[(-y,x+y) for x,y in a]
            for b in (a,[(y,x) for x,y in a]):
                u,v=min(b)
                yield tuple(sorted((x-u,y-v) for x,y in b))
    return min(shapes())
def independent():
    shapes={canon(Y) for Y in all_y()}
    assert len(shapes)==81
    return [tuple((x,y,1) for x,y in shape) for shape in sorted(shapes)]
def test(Y,r,tmin):
    census=Counter(lab(p,q) for p,q in combinations(Y,2))
    assert set(census)==old and min(census.values())>=2
    c=candidates(Y,r)
    groups=Counter(map(len,c.values()))
    pool=sorted(c,key=lambda p: (len(c[p]),p))
    L={(p,q):lab(p,q) for p,q in combinations(pool,2)}
    out=Counter()
    values=Counter(lab(p,q) for p,q in combinations(Y,2))
    star={p:tuple(Counter(lab(p,y) for y in Y).items()) for p in pool}
    def rec(B,P):
        if len(B)>=tmin:
            n=len(Y)+len(B)
            rare=sum(1 for v in values.values() if 0<v<=n)
            distinct=sum(1 for v in values.values() if v>0)
            assert distinct<=len(S)+r
            assert sum(values.values())==n*(n-1)//2
            if n==25 and distinct==12:assert max(values.values())>27
            out[n,distinct,rare]+=1
            if rare<2:
                raise ArithmeticError((Y+B,values))
        if len(B)+len(P)<tmin:return
        for i,(p,e) in enumerate(P):
            if len(B)+len(P)-i<tmin:return
            C=[]
            for q,f in P[i+1:]:
                g=e|f
                if len(g)>r:continue
                a=L[p,q]
                if a not in old:g=g|{a}
                if len(g)<=r:C.append((q,g))
            if len(B)+1+len(C)<tmin:continue
            for a,b in star[p]:values[a]+=b
            for q in B:values[L[q,p]]+=1
            rec(B+(p,),C)
            for q in B:values[L[q,p]]-=1
            for a,b in star[p]:values[a]-=b
    rec((),[(p,c[p]) for p in pool])
    return groups,out
if __name__=='__main__':
    r=int(sys.argv[1]) if len(sys.argv)>1 else 4
    k=int(sys.argv[2]) if len(sys.argv)>2 else 6
    reps=independent()
    if '--compare' in sys.argv: assert {canon(Y) for Y in reps}=={canon(Y) for Y in readY()}
    tot=Counter(); gr=Counter()
    for i,Y in enumerate(reps):
        groups,out=test(Y,r,k)
        if i%10==0:print(i,groups,sum(out.values()),flush=True)
        tot.update(out);gr.update(groups)
    print('Groups',sorted(gr.items()))
    print('Results by (n, number of distances, number of rare distances), counted with chosen core',sorted(tot.items()))
