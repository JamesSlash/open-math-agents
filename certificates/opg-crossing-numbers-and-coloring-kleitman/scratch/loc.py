import numpy as np, itertools
rng=np.random.default_rng(1)
cr=lambda a,b:a[0]*b[1]-a[1]*b[0]
def cone(dl,a,b):  # dl in open cone(a,b)
    # solve s a + t b = dl
    M=np.array([a,b]).T; s,t=np.linalg.solve(M,dl); return int(s>0 and t>0)
def side(dl,d): return int(cr(d,dl)>0)
def cyc(a,b,c):
    th=[np.arctan2(v[1],v[0])%(2*np.pi) for v in (a,b,c)]
    # ccw order a->b->c
    return ((th[1]-th[0])%(2*np.pi)) < ((th[2]-th[0])%(2*np.pi))
def unit(): 
    t=rng.uniform(0,2*np.pi); return np.array([np.cos(t),np.sin(t)])
res={}
for _ in range(20000):
    dx,dy,dz,dl=unit(),unit(),unit(),unit()
    c=lambda a,b: cone(dl,a,-b)
    fu=(c(dx,dy)+c(dx,dz)+c(dy,dz)+side(dl,dy))%2
    k=(cyc(dx,dy,dz),fu); res[k]=res.get(k,0)+1
print(res)
res={}
for _ in range(20000):
    a,b,dl=unit(),unit(),unit()
    fy=(cone(dl,a,-b)+cone(dl,b,-a)+side(dl,a)+side(dl,b))%2
    res[fy]=res.get(fy,0)+1
print(res)
def segx(p,q,r,s):
    d1=cr(q-p,r-p); d2=cr(q-p,s-p); d3=cr(s-r,p-r); d4=cr(s-r,q-r)
    return (d1>0)!=(d2>0) and (d3>0)!=(d4>0)
bad=0
for _ in range(5000):
    dx,dy,dz,dl=unit(),unit(),unit(),unit(); dl=dl*1e-3; u=np.zeros(2)
    A=[(u,dx),(u,dy)]; B=[(u,dy),(u,dz)]
    tot=sum(segx(u,u+a,u+dl,u+dl+b) for _,a in A for _,b in B)
    c=lambda a,b: cone(dl,a,-b)
    pred=(c(dx,dy)+c(dx,dz)+c(dy,dz))%2
    if tot%2!=pred: bad+=1
print("bad",bad)
for _ in range(2000):
    dx,dy,dz,dl=unit(),unit(),unit(),unit(); dl=dl*1e-3; u=np.zeros(2)
    A=[dx,dy]; B=[dy,dz]
    terms=[(i,j,segx(u,u+a,u+dl,u+dl+b),cone(dl,a,-b)) for i,a in enumerate(A) for j,b in enumerate(B) if not (i==1 and j==0)]
    if any(t[2]!=t[3] for t in terms): print(terms,dx,dy,dz,dl); break
