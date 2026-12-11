"""Exact counts for Sun's A273107. Run with Python 3 and NumPy."""
from math import isqrt
import sys
import numpy as np

def counts(N):
    L=isqrt(N)
    assert 2*(L+1)**4 < 2**63
    w2=np.arange(L+1,dtype=np.int64)**2
    a=np.zeros(N+1,dtype=np.int64)
    for z in range(1,L+1):
        # t=2*x+3*y, 0<t^2<=13*(N-z^2), and the other leg is 15*z.
        for t in range(2,isqrt(13*(N-z*z))+1):
            c=16*t*t+225*z*z
            if isqrt(c)**2!=c: continue
            for y in range(t%2,t//3+1,2):
                x=(t-3*y)//2
                b=x*x+y*y+z*z
                if b<=N:
                    # These indices are distinct within each update.
                    a[b+w2[:isqrt(N-b)+1]]+=1
    return a

def allowed(n):
    if n in (7,9,23,25,31,55): return True
    k=(n&-n).bit_length()-1
    m=n>>k
    return (k>=1 and m in (1,5)) or (k%2==1 and m in (3,13,21))

def check(N):
    a=counts(N)
    print('N =',N,'sum =',int(a.sum()))
    print('First 60 counts:',*a[1:61])
    zeros=[int(n) for n in np.flatnonzero(a==0) if n]
    ones=[int(n) for n in np.flatnonzero(a==1)]
    print('Zeros:',zeros)
    print('Ones:',ones)
    print('Exceptions to only-if:',[n for n in ones if not allowed(n)])
    print('Instances allowed but not unique:',[n for n in range(1,N+1) if allowed(n) and a[n]!=1])
    print('Fewest with 4 not dividing n, n>55:',sorted((int(a[n]),n) for n in range(56,min(N,10000)+1) if n%4)[:12])
    assert not any(n>5 for n in zeros)
    assert all(allowed(n) for n in ones)
if __name__=='__main__': check(int(sys.argv[1]) if len(sys.argv)>1 else 1000000)
