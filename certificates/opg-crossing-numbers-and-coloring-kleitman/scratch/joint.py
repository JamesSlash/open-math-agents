import itertools, numpy as np, sys
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
D=np.load('D.npy'); nodes=[(0,)+p for p in itertools.permutations(range(1,5))]
def cyc(o,i,j,k):
    p={a:t for t,a in enumerate(o)}; a,b,c=p[i],p[j],p[k]
    return (a<b<c) or (b<c<a) or (c<a<b)
def solve(rots, y, nB=5, extra=None):
    nW=len(rots); pool=IDPool(); cl=[]
    WP=list(itertools.combinations(range(nW),2)); BP=list(itertools.combinations(range(nB),2))
    P=lambda uv,ij: pool.id(('p',uv,ij))
    O=lambda i,t: pool.id(('o',i,t))
    def xor(lits,val):  # sum of vars (positive ids) == val mod 2
        for signs in itertools.product([0,1],repeat=len(lits)):
            if sum(signs)%2!=val:  # forbid assignment signs
                cl.append([(-l if s else l) for l,s in zip(lits,signs)])
    def xorc(vars_, consts):  # vars xor == consts handled by folding
        pass
    for (u,v) in WP:
        for (i,j,k) in itertools.combinations(range(nB),3):
            xor([P((u,v),(i,j)),P((u,v),(i,k)),P((u,v),(j,k))], int(cyc(rots[u],i,j,k)==cyc(rots[v],i,j,k)))
        lits=[P((u,v),ij) for ij in BP]
        cl.extend(CardEnc.atmost(lits,bound=y[(u,v)],vpool=pool,encoding=EncType.seqcounter).clauses)
    for (i,j) in BP:
        for t in itertools.combinations(range(nW),3):
            u,v,w=t
            # p_uv+p_uw+p_vw + o_i + o_j == 1
            xor([P((u,v),(i,j)),P((u,w),(i,j)),P((v,w),(i,j)),O(i,t),O(j,t)],1)
    # cyclic order axioms via 4-sets
    four_pats={}
    for q in itertools.permutations(range(4)):
        pat=tuple(int(cyc(q,*t)) for t in itertools.combinations(range(4),3))
        four_pats[pat]=1
    for i in range(nB):
        for S in itertools.combinations(range(nW),4):
            ts=list(itertools.combinations(S,3))
            for pat in itertools.product([0,1],repeat=4):
                if pat not in four_pats:
                    cl.append([(-O(i,t) if b else O(i,t)) for t,b in zip(ts,pat)])
    s=Cadical153(bootstrap_with=cl); r=s.solve(); return r
if __name__=="__main__":
    F=[(0,1,2,3,4),(0,1,3,4,2),(0,2,1,4,3),(0,2,3,1,4),(0,4,2,1,3)]; rho=(0,4,3,1,2)
    rots=F+[rho,rho]; y={}
    for u,v in itertools.combinations(range(7),2):
        y[(u,v)]=2 if v<5 else (4 if u==5 else 1)
    print("n=7 case(b) survivor feasible:", solve(rots,y))
    # sanity: planar-ish K_{5,2} antipodal
    print("K52 antipodal y=0:", solve([(0,1,2,3,4),(0,4,3,2,1)],{(0,1):0}))
    print("K52 same rot y=3 (should be False):", solve([(0,1,2,3,4)]*2,{(0,1):3}))
