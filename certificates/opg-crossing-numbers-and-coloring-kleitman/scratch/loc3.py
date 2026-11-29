import numpy as np
rng=np.random.default_rng(2)
cr=lambda a,b:a[0]*b[1]-a[1]*b[0]
def segx(p,q,r,s):
    d1=cr(q-p,r-p); d2=cr(q-p,s-p); d3=cr(s-r,p-r); d4=cr(s-r,q-r)
    return (d1>0)!=(d2>0) and (d3>0)!=(d4>0)
def cone(dl,a,b):
    M=np.array([a,b]).T; s,t=np.linalg.solve(M,dl); return int(s>0 and t>0)
side=lambda dl,d: int(cr(d,dl)>0)
def cyc(a,b,c):
    th=[np.arctan2(v[1],v[0])%(2*np.pi) for v in (a,b,c)]
    return ((th[1]-th[0])%(2*np.pi)) < ((th[2]-th[0])%(2*np.pi))
nrm=lambda v:v/np.linalg.norm(v)
stats={}
for _ in range(3000):
    P=rng.normal(size=(5,2)); u,v,x,y,z=P
    dl=nrm(rng.normal(size=2))*1e-7
    A=[(u,x),(x,v),(v,y),(y,u)]; B=[(u,y),(y,v),(v,z),(z,u)]
    tot=sum(segx(a,b,c+dl,d+dl) for a,b in A for c,d in B)
    X=sum(segx(*e,*f) for e,f in [((u,x),(v,y)),((u,x),(v,z)),((u,y),(v,z)),((u,y),(v,x)),((u,z),(v,x)),((u,z),(v,y))])
    c=lambda dl,a,b: cone(dl,a,-b)
    D=lambda p,q: nrm(q-p)
    fu=(c(dl,D(u,x),D(u,y))+c(dl,D(u,x),D(u,z))+c(dl,D(u,y),D(u,z))+side(dl,D(u,y)))%2
    fv=(c(dl,D(v,x),D(v,y))+c(dl,D(v,x),D(v,z))+c(dl,D(v,y),D(v,z))+side(dl,D(v,y)))%2
    k=(tot%2, (X+fu+fv+1)%2, (X + (cyc(D(u,x),D(u,y),D(u,z))==cyc(D(v,x),D(v,y),D(v,z))))%2)
    stats[k]=stats.get(k,0)+1
print(stats)
names=['ux','xv','vy','yu']; namesB=['uy','yv','vz','zu']
from collections import Counter
cnt=Counter()
for _ in range(3000):
    P=rng.normal(size=(5,2)); u,v,x,y,z=P
    dl=nrm(rng.normal(size=2))*1e-7
    A=[(u,x),(x,v),(v,y),(y,u)]; B=[(u,y),(y,v),(v,z),(z,u)]
    D=lambda p,q: nrm(q-p)
    c=lambda a,b: cone(dl,a,-b)
    pred={('ux','uy'):c(D(u,x),D(u,y)),('ux','zu'):c(D(u,x),D(u,z)),('yu','zu'):c(D(u,y),D(u,z)),
          ('xv','yv'):c(D(v,x),D(v,y)),('xv','vz'):c(D(v,x),D(v,z)),('vy','vz'):c(D(v,y),D(v,z)),
          ('vy','uy'):c(D(y,v),D(y,u)),('yu','yv'):c(D(y,u),D(y,v))}
    for i,(a,b) in enumerate(A):
        for j,(cc,d) in enumerate(B):
            key=(names[i],namesB[j])
            if key in pred and segx(a,b,cc+dl,d+dl)!=pred[key]: cnt[key]+=1
print(cnt)
cnt=Counter()
for _ in range(3000):
    P=rng.normal(size=(5,2)); u,v,x,y,z=P
    dl=nrm(rng.normal(size=2))*1e-7
    A=[(u,x),(x,v),(v,y),(y,u)]; B=[(u,y),(y,v),(v,z),(z,u)]
    D=lambda p,q: nrm(q-p)
    c=lambda a,b: cone(dl,a,-b)
    tot=sum(segx(a,b,cc+dl,d+dl) for a,b in A for cc,d in B)
    X=sum(segx(*e,*f) for e,f in [((u,x),(v,y)),((u,x),(v,z)),((u,y),(v,z)),((u,y),(v,x)),((u,z),(v,x)),((u,z),(v,y))])
    Xp=sum(segx(a,b,cc+dl,d+dl) for (a,b),(cc,d) in [((u,x),(y,v)),((u,x),(v,z)),((x,v),(u,y)),((x,v),(z,u)),((v,y),(z,u)),((y,u),(v,z))])
    fu=c(D(u,x),D(u,y))+c(D(u,x),D(u,z))+c(D(u,y),D(u,z))
    fv=c(D(v,x),D(v,y))+c(D(v,x),D(v,z))+c(D(v,y),D(v,z))
    fy=c(D(y,v),D(y,u))+c(D(y,u),D(y,v))
    cnt[(tot%2,(Xp+fu+fv+fy)%2,X==Xp)]+=1
print(cnt)
