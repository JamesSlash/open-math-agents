import itertools, numpy as np, collections
m=5
def canon(t):
    i=t.index(0); return t[i:]+t[:i]
nodes=sorted({canon(p) for p in itertools.permutations(range(m))})
idx={o:i for i,o in enumerate(nodes)}; N=len(nodes)
def nbrs(o):
    for i in range(m):
        l=list(o); j=(i+1)%m; l[i],l[j]=l[j],l[i]; yield canon(tuple(l))
dist=np.zeros((N,N),dtype=int)
for s in nodes:
    d={s:0}; q=collections.deque([s])
    while q:
        u=q.popleft()
        for v in nbrs(u):
            if v not in d: d[v]=d[u]+1; q.append(v)
    for t,dd in d.items(): dist[idx[s],idx[t]]=dd
rev=lambda o:canon(tuple(reversed(o)))
D=np.array([[dist[a,idx[rev(nodes[b])]] for b in range(N)] for a in range(N)])
np.save('D.npy',D); W=np.load('W.npy')
# align orderings: woodall.py nodes are (0,)+perm; same as canon sorted?
print(nodes==[(0,)+p for p in itertools.permutations(range(1,m))])
print("D vals",sorted(set(D.flatten())),"diag",set(np.diag(D)),"D>=W",(D>=W).all(),"D==W",(D==W).all())
