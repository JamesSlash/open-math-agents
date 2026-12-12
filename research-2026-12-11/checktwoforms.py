"""Small independent checks of the ternary-form argument and the fast counting code."""
from twoforms import binary_counts, exceptions, full
import numpy as np
from math import isqrt
import itertools
def A(u,v,w):return 2*u*u+2*u*v+9*v*v+w*w
def B(u,v,w):return 3*u*u+2*u*v+13*v*v+w*w
def check():
    for Q,rows,det in [(A,{1:(0,0,1),2:(1,0,0),3:(1,0,1),5:(0,1,2),6:(1,0,2)},17),
                       (B,{7:(1,0,2)},38)]:
        for r,(u,v,w) in rows.items():
            Mv=(2*u+v,u+9*v,w) if Q==A else (3*u+v,u+13*v,w)
            i=next(i for i,c in enumerate(Mv) if c%2)
            assert Q(u,v,w)%8==r
            for R in range(r,1024,8):
                t=[u,v,w]
                for j in range(3,10):
                    if (Q(*t)-R)%2**(j+1):t[i]+=2**(j-1)
                    assert (Q(*t)-R)%2**(j+1)==0
        units={Q(*t)%8 for t in itertools.product(range(4),repeat=3) if Q(*t)%2}
        assert {a*b%8 for a,b in itertools.product(units,repeat=2)}=={1,3,5,7}
    assert (7**2+2)%17==0 and (4**2+3)%19==0
    print('Dyadic lifts through 1024, unit classes and exceptional odd primes checked.')
    N=1_000_000
    base=np.zeros(N+1,dtype=np.int64)
    # Independent traversal of all x,y in the first quadrant.
    for x in range(isqrt(N)+1):
        for y in range(int(x==0),isqrt(N-x*x)+1):
            for k in (2,5):
                z,r=divmod(2*x+3*y,k)
                b=x*x+y*y+z*z
                if r or b>N:continue
                assert isqrt((8*x+12*y)**2+225*z*z)**2==(8*x+12*y)**2+225*z*z
                base[b]+=1
    fast=binary_counts(N)
    assert np.array_equal(base,fast)
    brute=np.zeros_like(base)
    for w in range(isqrt(N)+1):
        brute[w*w:]+=base[:N+1-w*w]
    small=[(n,int(brute[n])) for n in range(1,N+1) if n%4 and brute[n]<2]
    assert small==exceptions(fast)
    print('All two-form counts through one million independently traversed.')
    assert len(small)==112 and small[-1]==(24671,1)
    print('All 112 residual restricted counts agree.')
if __name__=='__main__':check()
