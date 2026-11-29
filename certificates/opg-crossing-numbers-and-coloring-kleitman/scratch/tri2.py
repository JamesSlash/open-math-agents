import numpy as np
rng=np.random.default_rng(0)
cr=lambda a,b:a[0]*b[1]-a[1]*b[0]
o=lambda x,y,w: cr(y-x,w-x)
P=lambda x:bool(x>0)
bad=0
for _ in range(100000):
    a,b,p,q,r=rng.normal(size=(5,2))
    a1,a2,a3=o(p,q,a),o(q,r,a),o(r,p,a); b1,b2,b3=o(p,q,b),o(q,r,b),o(r,p,b); gp,gq,gr=o(a,b,p),o(a,b,q),o(a,b,r)
    xc=lambda s1,s2,t1,t2: int((P(s1)!=P(s2)) and (P(t1)!=P(t2)))
    lhs=xc(a1,b1,gp,gq)+xc(a2,b2,gq,gr)+xc(a3,b3,gr,gp)
    ins=lambda x,y,z: int(P(x)==P(y)==P(z))
    if (lhs-ins(a1,a2,a3)-ins(b1,b2,b3))%2: bad+=1
print(bad)
