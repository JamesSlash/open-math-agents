"""Upper bounds for mass via reduced ternary Gram matrices. Python 3."""
from itertools import product
from math import isqrt
from fractions import Fraction as F
def det(M):
    a,b,c,d,e,f=M
    return a*b*c+2*d*e*f-a*f*f-b*e*e-c*d*d
def dot(M,X,Y):
    a,b,c,d,e,f=M
    x,y,z=X
    u,v,w=Y
    return (a*x+d*y+e*z)*u+(d*x+b*y+f*z)*v+(e*x+f*y+c*z)*w
def vals(M,k):
    count=[0]*k
    for X in product(range(k),repeat=3):
        count[dot(M,X,X)%k]+=1
    return count
def reduced(D):
    for a in range(1,5):
        for b in range(a,isqrt(8*D//(3*a))+1):
            for c in range(b,8*D//(3*a*b)+1):
                for d,e,f in product(range(a//2+1),range(a//2+1),range(-(b//2),b//2+1)):
                    M=a,b,c,d,e,f
                    if det(M)==D: yield M
def vectors(M,n):
    a,b,c,d,e,f=M
    limits=[isqrt(n*k//det(M)) for k in (b*c-f*f,a*c-e*e,a*b-d*d)]
    return [X for X in product(*(range(-k,k+1) for k in limits)) if dot(M,X,X)==n]
def iso(M,N):
    a,b,c,d,e,f=N
    xs,ys,zs=[vectors(M,n) for n in (a,b,c)]
    return sum(1 for X in xs for Y in ys if dot(M,X,Y)==d for Z in zs if dot(M,Y,Z)==f and dot(M,X,Z)==e)
for L,q in [((2,9,1,1,0,0),17),((3,13,1,1,0,0),19)]:
    D=det(L)
    counts={k:vals(L,k) for k in (8,q)}
    classes=[L]
    for M in reduced(D):
        if all(vals(M,k)==counts[k] for k in counts) and not any(iso(M,N) for N in classes):
            classes.append(M)
    orders=[iso(M,M)//2 for M in classes]
    mass=sum(F(1,h) for h in orders)
    print(D,'SO mass upper bound',mass,'orders',orders)
    for M,h in zip(classes,orders):
        print(M,h,mass*h,[m for m in [1,2,5,6,7,10,23,26,31,42,55] if vectors(M,m)])
