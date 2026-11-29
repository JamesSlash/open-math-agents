import itertools, sys
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from joint import cyc
nodes=[(0,)+p for p in itertools.permutations(range(1,5))]
def run(n,bound,nB=5):
    pool=IDPool(); cl=[]
    WP=list(itertools.combinations(range(n),2)); BP=list(itertools.combinations(range(nB),2)); BT=list(itertools.combinations(range(nB),3))
    P=lambda uv,ij: pool.id(('p',uv,ij)); R=lambda u,r: pool.id(('r',u,r)); O=lambda i,t: pool.id(('o',i,t))
    A=lambda u,t: pool.id(('a',u,t))  # orientation of black triple t at white u
    def xor(l,val):
        for s in itertools.product([0,1],repeat=len(l)):
            if sum(s)%2!=val: cl.append([(-a if b else a) for a,b in zip(l,s)])
    for u in range(n):
        cl.extend(CardEnc.equals([R(u,r) for r in range(24)],1,vpool=pool).clauses)
        for r in range(24):
            for t in BT: cl.append([-R(u,r), A(u,t) if cyc(nodes[r],*t) else -A(u,t)])
    E=pool.id('E')  # unused
    for (u,v) in WP:
        for t in BT:
            i,j,k=t
            # p_ij+p_ik+p_jk = 1 + a_u + a_v
            xor([P((u,v),(i,j)),P((u,v),(i,k)),P((u,v),(j,k)),A(u,t),A(v,t)],1)
    for (i,j) in BP:
        for t in itertools.combinations(range(n),3):
            u,v,w=t
            xor([P((u,v),(i,j)),P((u,w),(i,j)),P((v,w),(i,j)),O(i,t),O(j,t)],1)
    pats={tuple(int(cyc(q,*t)) for t in itertools.combinations(range(4),3)) for q in itertools.permutations(range(4))}
    for i in range(nB):
        for S in itertools.combinations(range(n),4):
            ts=list(itertools.combinations(S,3))
            for pat in itertools.product([0,1],repeat=4):
                if pat not in pats: cl.append([(-O(i,t) if b else O(i,t)) for t,b in zip(ts,pat)])
    allp=[P(uv,ij) for uv in WP for ij in BP]
    cl.extend(CardEnc.atmost(allp,bound=bound,vpool=pool,encoding=EncType.seqcounter).clauses)
    return Cadical153(bootstrap_with=cl).solve()
for n,b in [(int(a),int(b)) for a,b in [x.split(":") for x in sys.argv[1:]]]:
    print(n,b,run(n,b)); sys.stdout.flush()
