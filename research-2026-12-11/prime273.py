"""Python 3 + NumPy. Emit integer witnesses for the finite part of H2."""
from math import isqrt
import numpy as np
from pathlib import Path

def witnesses(n,A):
    a,b=(2,9) if A else (3,13)
    s=set()
    U=np.arange(isqrt(n//a)+1,dtype=np.int64)
    O=n-a*U*U
    for v in range(0,isqrt(n//b)+1):
        lo=v if A else 2*v
        r=O[lo:]-2*v*U[lo:]-b*v*v
        r=r[:np.searchsorted(-r,1)]
        W=np.sqrt(r).astype(np.int64)
        for j in np.nonzero(W*W==r)[0]:
            u,w=int(j)+lo,int(W[j])
            if not u:continue
            t=(u-v,2*v,u+2*v,w) if A else (u+3*v,u-2*v,u,w)
            s.add(t)
            if len(s)==2:return sorted(s)
        if not len(r):break
    if n>100000: raise RuntimeError(n,s)
    for z in range(1,isqrt(n)+1):
        for t in range(2,isqrt(13*(n-z*z))+1):
            h2=16*t*t+225*z*z
            if isqrt(h2)**2!=h2: continue
            for y in range(t%2,t//3+1,2):
                x=(t-3*y)//2
                r=n-x*x-y*y-z*z
                if r>=0 and isqrt(r)**2==r:
                    s.add((x,y,z,isqrt(r)))
                    if len(s)==2:return sorted(s)
    raise RuntimeError(n,s)

if __name__=='__main__':
    with Path("prime273.txt").open("w") as out:
        for m in (1,2,5,6,10,26,42,7,23,31,55):
            A=m%8!=7
            count=0
            for p in range(7,16384 if A else 4096,2):
                if any(p%d==0 for d in range(3,isqrt(p)+1,2)):continue
                t1,t2=witnesses(m*p*p,A)
                print(m,p,*t1,*t2,file=out)
                count+=1
            print(m,count,flush=True)
