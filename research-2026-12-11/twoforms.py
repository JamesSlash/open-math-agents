"""Deterministic finite test for the two ternary forms and full A273107.
Use python twoforms.py [bound]. Python 3.12 + NumPy, about 6 bytes per input.
For each b count pairs (form,parameters), then add w*w. For each unresolved
input check the original predicate over all nonnegative tuples directly."""
from math import isqrt
import sys
import numpy as np

def binary_counts(N):
    L=isqrt(N)
    assert 4*L<65536
    a=np.zeros(N+1,dtype=np.uint16)
    for z in range(1,L+1):
        # 2*x + 3*y = 2*z. Write x=z-3*v, y=2*v.
        v=np.arange(z//3+1,dtype=np.int64)
        b=(z-3*v)**2+4*v*v+z*z
        np.add.at(a,b[b<=N],1)
        # 2*x + 3*y = 5*z. Write x=z+3*v, y=z-2*v.
        v=np.arange(-(z//3),z//2+1,dtype=np.int64)
        b=(z+3*v)**2+(z-2*v)**2+z*z
        np.add.at(a,b[b<=N],1)
    # Per fixed z each positive-definite binary restriction has <=2 roots
    # for a given b. The two forms are disjoint as z is positive.
    return a

def as_bits(v):
    return int.from_bytes(np.packbits(v,bitorder='little').tobytes(),'little')

def exceptions(a):
    N=len(a)-1
    # Two bit sets track at least one and at least two representations.
    # The first block is evaluated in parallel with shifts by w^2.
    B=as_bits(a>0)
    C=as_bits(a>=2)
    one=two=0
    stop=min(isqrt(N)+1,128)
    for w in range(stop):
        shifted=B<<(w*w)
        two|=(one&shifted)|(C<<(w*w))
        one|=shifted
    # Discard inputs divisible by four and move to direct lookups.
    size=max((N+8)//8,(two.bit_length()+7)//8)
    bits=np.unpackbits(np.frombuffer(two.to_bytes(size,'little'),dtype=np.uint8),bitorder='little')[:N+1]
    bits[::4]=1
    idx=np.flatnonzero(bits==0)
    cnt=np.zeros(len(idx),dtype=np.int64)
    for w in range(isqrt(N)+1):
        j=idx.searchsorted(w*w)
        cnt[j:]+=a[idx[j:]-w*w]
        if w%32==31 or w==isqrt(N):
            active=cnt<2
            idx=idx[active]
            cnt=cnt[active]
    return list(zip(map(int,idx),map(int,cnt)))

def full(n):
    count=restricted=0
    for x in range(isqrt(n)+1):
        for y in range(int(x==0),isqrt(n-x*x)+1):
            for z in range(1,isqrt(n-x*x-y*y)+1):
                w2=n-x*x-y*y-z*z
                if isqrt(w2)**2!=w2:continue
                h2=(8*x+12*y)**2+225*z*z
                if isqrt(h2)**2!=h2:continue
                count+=1
                restricted+=int(2*x+3*y in (2*z,5*z))
    return count,restricted

if __name__=='__main__':
    N=int(sys.argv[1]) if len(sys.argv)>1 else 100_000_000
    assert N>=1375
    a=binary_counts(N)
    print('Bound',N,'triples in two families',int(a.sum()),flush=True)
    residual=exceptions(a)
    print('Residual for 4 not dividing n',len(residual),flush=True)
    print('Last ten',residual[-10:],flush=True)
    D={1,2,5,6,7,9,10,23,25,26,31,42,55}
    small={}
    for n,r in residual:
        c,c2=full(n)
        assert r==c2
        if c<2:small[n]=c
    assert set(small)==D and {n for n,c in small.items() if not c}=={1,5}
    for m in (7,9,23,25,31,55):assert full(4*m)[0]>=2
    assert full(4)[0]==full(20)[0]==1
    print('Original predicate below two for 4 not dividing n',small)
    print('PASS. Scaling and the checked transitions imply the conjecture through',N)
