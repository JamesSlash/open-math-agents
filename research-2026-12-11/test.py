from fractions import Fraction as F
from itertools import product,permutations
from math import prod,factorial
def direct(z,w):
 return sum(prod(1/(z[j]-x)**2 for j,x in zip(p,w)) for p in permutations(range(len(z))))
def pair(z,e,x):
 # Value and first derivative, propagated through polynomial multiplication.
 p,dp,r,dr=1,0,0,0
 for a,u in zip(z,e):
  p,dp,r,dr=p*(x-a),dp*(x-a)+p,r*(x-a)+u*p,dr*(x-a)+r+u*dp
 return p,r*dp-dr*p
def closed(z,w):
 num=0
 for e in product([1,-1], repeat=len(z)):
  num+=prod(e)*prod(pair(z,e,x)[1] for x in w)
 return num/(F(2)**len(z)*prod(prod(x-a for a in z) for x in w)**2)
for n in range(8):
 for z,w in [([F(3*i+1,2) for i in range(n)],[F(-j,7) for j in range(n)]),
             ([F((i%3)+1) for i in range(n)],[F(-j%2-1) for j in range(n)]),
             ([F(1) for i in range(n)],[F(0) for j in range(n)])]:
  assert direct(z,w)==closed(z,w)
 if n>=2:
  def v(x,y,t):
   return n*direct(list(map(F,[x,y]+[1]*(n-2))),list(map(F,[t]+[0]*(n-1))))
  defect=v(1,1,2)*v(-1,-1,2)*v(1,-1,0)*v(-1,1,0)-v(1,-1,2)*v(-1,1,2)*v(1,1,0)*v(-1,-1,0)
  assert defect==-F(64,81)*factorial(n)**4*n**2
 print('n =',n,'passed')
