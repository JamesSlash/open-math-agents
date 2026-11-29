exec(open('loc.py').read().split('res={}')[0])
def segx(p,q,r,s):
    d1=cr(q-p,r-p); d2=cr(q-p,s-p); d3=cr(s-r,p-r); d4=cr(s-r,q-r)
    return (d1>0)!=(d2>0) and (d3>0)!=(d4>0)
for _ in range(5000):
    dx,dy,dz,dl=unit(),unit(),unit(),unit(); dl=dl*1e-3; u=np.zeros(2)
    A=[dx,dy]; B=[dy,dz]
    tot=[segx(u,u+a,u+dl,u+dl+b) for a in A for b in B]
    pred=[cone(dl,dx,-dy),cone(dl,dx,-dz),False,cone(dl,dy,-dz)]
    if tot!=pred: print(tot,pred); break
M=np.array([dx,-dy]).T; print(np.linalg.solve(M,dl), dx, dy, dl)
