"""Check all finite H2 witnesses, the analytic inequalities and aperture bounds.
Python 3, standard library only. Run without -O.
"""
from math import isqrt
from fractions import Fraction as F
from pathlib import Path
if not __debug__: raise RuntimeError("Run with assertions enabled")
for x,y,K,k,h,l,M,N in [(3,26,F(4),3,128,45,F(3),F(3,2)),(6,986,F(3,2),1,64,15,F(5,2),F(5,2))]:
    assert x*x*(K+1)**2<y*(K-1)**2
    mu=(1-K/(2*k+1))/(2*k+3)
    s2=(1-2*K/(4*k+3)+3*K*K/((4*k+1)*(4*k+3)))/(4*k+5)
    assert l==(k+2)*(2*k+3)
    assert mu>0 and s2>0
    assert h*h*mu>4*M
    assert (h*h*mu-4*M)**2 > 4*h*h*M*N*l*s2
    print("threshold",h*h,"mean",mu,"second moment",s2)
primes=set(range(2,16384))
for i in range(2,129):
    primes.difference_update(range(i*i,16384,i))
need={(m,p) for m in [1,2,5,6,7,10,23,26,31,42,55] for p in primes if 7<=p and (m%8!=7 or p<4096)}
print("pairs",len(need))
for line in Path("prime273.txt").read_text().splitlines():
    m,p,*v=map(int,line.split())
    need.remove((m,p))
    assert len(v)==8 and v[:4]!=v[4:]
    for x,y,z,w in [v[:4],v[4:]]:
        assert min(x,y,z,w)>=0 and x+y>0 and z>0
        assert x*x+y*y+z*z+w*w==m*p*p
        h2=(8*x+12*y)**2+(15*z)**2
        assert isqrt(h2)**2==h2
assert not need
print("PASS")
