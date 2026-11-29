# Feasibility of 5<=r<=18 by Sadhu's method: fixed-size sampling (L2.3) with BK 4(b) a=5,b=203/9,
# edge lower bounds: Dirac (n>=r+2) m >= n(r-1)/2+(r-3)/2 ; Gallai exact f_r(n) for r+2<=n<=2r-1 (n=2r-1 is KS);
# Gallai-for-n<=2r-2 only variant ('noKS'). Upper bound cr(K_r) <= Z(r) (Harary-Hill). Subdivision covers n<=r+4 (BT Cor 11).
from fractions import Fraction as F
from math import ceil, comb
def Z(r): return (r//2)*((r-1)//2)*((r-2)//2)*((r-3)//2)//4
def mlow(r,n,ks):
    m = ceil(F(n*(r-1),2))
    if n>=r+2: m=max(m, ceil(F(n*(r-1)+r-3,2)))
    if r+2<=n<=2*r-1 and (ks or n<=2*r-2): m=max(m, ceil(F(n*(r-1)+(n-r)*(2*r-n)-2,2)))
    return m
def crlow(n,m):
    best=F(-10**9)
    for s in range(3,n+1):
        v=F(5*m*(n-2)*(n-3),(s-2)*(s-3)) if s>3 else None
        if s==3: continue
        v=v-F(203,9)*F(n*(n-1)*(n-2)*(n-3),s*(s-1)*(s-3))
        best=max(best,v)
    return best
for ks in (True,False):
  print("with K-S" if ks else "without K-S")
  for r in range(5,19):
    fails=[]
    for n in range(r+5, 40*r):
        m=mlow(r,n,ks)
        if crlow(n,m) <= Z(r)-1: fails.append(n)
    print(r, Z(r), "fails n:", (fails[:6], len(fails)) if fails else "none")
