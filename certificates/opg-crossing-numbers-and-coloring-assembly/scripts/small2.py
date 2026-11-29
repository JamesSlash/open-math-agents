from fractions import Fraction as F
from math import ceil
def Z(r): return (r//2)*((r-1)//2)*((r-2)//2)*((r-3)//2)//4
def mlow(r,n):
    m = ceil(F(n*(r-1),2))
    if n>=r+2: m=max(m, ceil(F(n*(r-1)+r-3,2)))
    if r+2<=n<=2*r-2: m=max(m, ceil(F(n*(r-1)+(n-r)*(2*r-n)-2,2)))
    return m
B={'euler(1,3)':(1,F(3)),'d1(2,7)':(2,F(7)),'d2(3,12)':(3,F(12)),'d3hyp(4,35/2)':(4,F(35,2)),'BK(5,203/9)':(5,F(203,9))}
def crlow(n,m,bounds):
    best=F(0)
    for s in range(4,n+1):
        for a,b in bounds:
            v=F(a*m*(n-2)*(n-3),(s-2)*(s-3))-b*F(n*(n-1)*(n-2)*(n-3),s*(s-1)*(s-3))
            best=max(best,v)
    return best
sets={'proved(euler,d1,d2)':[B['euler(1,3)'],B['d1(2,7)'],B['d2(3,12)']],'+d3hyp':[B['euler(1,3)'],B['d1(2,7)'],B['d2(3,12)'],B['d3hyp(4,35/2)']],'+BK':list(B.values())}
for name,bs in sets.items():
  print(name)
  for r in range(5,19):
    fails=[n for n in range(r+2, 12*r) if n!=r+1 and crlow(n,mlow(r,n),bs) <= Z(r)-1]
    print(' ',r,Z(r),'fails',len(fails), fails[:4], fails[-2:] if fails else '')
