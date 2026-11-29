import numpy as np, itertools
rng=np.random.default_rng(0)
bad=0; pats=set()
for _ in range(200000):
    a1,a2,a3,gp,gq,gr=rng.normal(size=6)
    b1=a1+gp-gq; b2=a2+gq-gr; b3=a3+gr-gp
    P=lambda x:bool(x>0)
    xc=lambda s1,s2,t1,t2: (P(s1)!=P(s2)) and (P(t1)!=P(t2))
    # pq: segment p,q ; o(p,q,a)=a1,o(p,q,b)=b1 ; o(a,b,p)=gp,o(a,b,q)=gq
    lhs=int(xc(a1,b1,gp,gq))+int(xc(a2,b2,gq,gr))+int(xc(a3,b3,gr,gp))
    ins=lambda x,y,z: P(x)==P(y)==P(z)
    rhs=int(ins(a1,a2,a3))+int(ins(b1,b2,b3))
    if (lhs-rhs)%2: bad+=1
print(bad)
