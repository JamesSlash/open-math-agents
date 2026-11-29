from fractions import Fraction as Q
import math
ROOT=((Q(5,4),Q(3)),(Q(0),Q(1)),(Q(0),Q(1,19)))
AX={'a':(0,0),'A':(0,1),'b':(1,0),'B':(1,1),'x':(2,0),'X':(2,1)}
def box_of(path, root=ROOT):
    bx=[list(i) for i in root]
    for ch in path:
        ax,up=AX[ch]; lo,hi=bx[ax]; mid=(lo+hi)/2
        bx[ax]=[mid,hi] if up else [lo,mid]
    return tuple(tuple(i) for i in bx)
def read(path):
    return [l.split() for l in open(path) if l.strip() and not l.startswith('#')]
def line_points(bx):
    """graph points with n=2r-1 (rho=2-1/r, x=1/r, r>=19 integer) in the box (finite or 'inf')."""
    (r0,r1),(b0,b1),(x0,x1)=bx
    if x0==0: rmax=math.inf
    else: rmax=math.floor(1/x0)
    rmin=max(19, math.ceil(1/x1))
    pts=[]
    if rmax==math.inf:
        # rho=2-1/r -> 2; in box iff r0<=2-1/r<=r1
        if r1>=2 and r0<2: return 'inf'
        rmax=10**6
    for r in range(rmin, int(min(rmax,10**6))+1):
        if r0<=2-Q(1,r)<=r1: pts.append(r)
    return pts
