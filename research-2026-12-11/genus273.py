"""Exact local and elementary numerical checks in the genus comparison. Python 3."""
from fractions import Fraction as F
from itertools import product
from math import factorial
from collections import Counter
if not __debug__: raise RuntimeError("Enable assertions")
forms={'A':(2,1,9,17,17,3,F(4),3,26),
       'B':(3,1,13,38,19,1,F(3,2),6,986),
       'C':(13,-6,10,94,47,1,F(3,2),2,850)}
def active(r):
    if r%8==7: return 'BC'
    if r%16==10: return 'AC'
    return 'AB'
for label,(a,b,c,D,q,k,K,U,V) in forms.items():
    assert a*c-b*b==D and (q==D or 2*q==D)
    assert any((i*i+a)%q==0 for i in range(q))
    assert U**2*(K+1)**2 < V*(K-1)**2
    mu=(1-K/(2*k+1))/(2*k+3)
    s2=(1-2*K/(4*k+3)+3*K*K/((4*k+1)*(4*k+3)))/(4*k+5)
    avg=2*mu-s2
    # Use pi < 22/7 and compare positive squares.
    assert (avg*12*F(7,22)*F(4,3)*F(q-1,q+1))**2>D*F(57,1000)**2
    counts=Counter((a*x*x+2*b*x*y+c*y*y+z*z)%32
        for x,y,z in product(range(32),repeat=3) if ((a*x+b*y)|(b*x+c*y)|z)%4)
    used=[r for r in range(32) if r%4 and label in active(r)]
    assert all(counts[r]>=1024 for r in used)
    for r in used:
        # Odd square factors have no effect on the odd part mod 8.
        m=-D*r
        while m%4==0:m//=4
        assert m%8!=1
    print(label, 'mean',avg,'smallest dyadic count',min(counts[r] for r in used))
def exp_bounds(x):
    N=96
    first=sum(x**j/factorial(j) for j in range(N))
    return first,first+x**N/factorial(N)/(1-x/(N+1))
lo,hi=F(1386,100),F(1388,100)
assert exp_bounds(lo)[1]<F(10**8,94)<exp_bounds(hi)[0]
assert exp_bounds(F(1048,100))[0]>4*94**2
assert exp_bounds(1+F(1048,100)/lo)[1]<F(58,10)
assert F(57,1000)*F(655,1000)/F(58,10)>F(1,160)
assert 10**4/(160*hi)>F(9,2)
print('PASS')
