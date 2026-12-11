"""Finite field obstruction to extending a circular core. No floating point."""
from itertools import combinations,permutations
from math import isqrt
def prime(n):return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def generator(m):
    p=next(i for i in range(1000001,1500000) if (i-1)%(2*m)==0 and prime(i))
    for a in range(2,p):
        z=pow(a,(p-1)//(2*m),p)
        if pow(z,2*m,p)==1 and all(pow(z,i,p)!=1 for i in range(1,2*m)):return p,z
def audit(m,q):
    p,z=generator(m)
    c=lambda i:(pow(z,i,p)+pow(z,-i,p))%p
    V=range(int(m==15),m)
    old={(2-c(2*(i-j)))%p for i,j in combinations(V,2)}
    if m==13:old.add(1)
    assert len(old)==7 and 0 not in old
    ans=set()
    for axis in range(m):
        C={c(2*j-axis) for j in V}
        assert len(C)>=q-7+2
        for U,W in combinations(C,2):
            for a,b in permutations(old,2):
                r=(a-b)*pow(W-U,-1,p)%p
                assert r
                values={(1+r*r-r*w)%p for w in C}
                if (1+r*r-r*U-a)%p or len(values|old)>q:continue
                if m==13 and len(values|old|{r*r%p})>q:continue
                # A residue equal to a polygon vertex has only that lift,
                # since every nonzero chord value is distinct modulo p.
                if (r==1 and axis%2==0) or (r==p-1 and (axis+m)%2==0):
                    continue
                # The two hits determine the exact algebraic radius, so each
                # tuple bounds the number of actual extra points by one.
                ans.add((axis,U,W,a,b))
    print('m',m,'q',q,'p',p,'z',z,'nonvertex noncenter possibilities',len(ans))
    return ans
if __name__=='__main__':
    for m in (13,14,15):
        for q in (11,12):
            options=audit(m,q)
            assert len(options)==(6 if (m,q)==(15,12) else 0)
