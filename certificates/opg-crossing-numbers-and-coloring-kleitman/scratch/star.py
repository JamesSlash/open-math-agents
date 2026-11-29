import itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from joint import cyc
def solve2(rots,y,nB=5,use_o=False):
    nW=len(rots); pool=IDPool(); cl=[]
    WP=list(itertools.combinations(range(nW),2)); BP=list(itertools.combinations(range(nB),2))
    P=lambda uv,ij: pool.id(('p',uv,ij))
    def xor(l,val):
        for s in itertools.product([0,1],repeat=len(l)):
            if sum(s)%2!=val: cl.append([(-a if b else a) for a,b in zip(l,s)])
    for (u,v) in WP:
        for (i,j,k) in itertools.combinations(range(nB),3):
            xor([P((u,v),(i,j)),P((u,v),(i,k)),P((u,v),(j,k))], int(cyc(rots[u],i,j,k)==cyc(rots[v],i,j,k)))
        cl.extend(CardEnc.atmost([P((u,v),ij) for ij in BP],bound=y[(u,v)],vpool=pool,encoding=EncType.seqcounter).clauses)
    for (i,j,k) in itertools.combinations(range(nB),3):
        for (u,v,w) in itertools.combinations(range(nW),3):
            l=[P(e,b) for e in [(u,v),(u,w),(v,w)] for b in [(i,j),(i,k),(j,k)]]
            xor(l,1)
    return Cadical153(bootstrap_with=cl).solve()
if __name__=="__main__":
    F=[(0,1,2,3,4),(0,1,3,4,2),(0,2,1,4,3),(0,2,3,1,4),(0,4,2,1,3)]; rho=(0,4,3,1,2)
    rots=F+[rho]; y={(u,v):(2 if v<5 else 1) for u,v in itertools.combinations(range(6),2)}
    print("core with (*) only:", solve2(rots,y))
    r=(0,1,2,3,4); rr=(0,4,3,2,1); rots=[r]*4+[rr]*3
    y={(u,v):(4 if (u<4)==(v<4) else 0) for u,v in itertools.combinations(range(7),2)}
    print("Zarankiewicz (*) feasible:", solve2(rots,y))
