exec(open('small2.py').read().split("sets=")[0])
pr=[B['euler(1,3)'],B['d1(2,7)'],B['d2(3,12)']]
def crl(n,m,bs):
    best=F(0)
    for s in range(4,n+1,max(1,n//300)):
        if s>n: continue
        for a,b in bs:
            best=max(best,F(a*m*(n-2)*(n-3),(s-2)*(s-3))-b*F(n*(n-1)*(n-2)*(n-3),s*(s-1)*(s-3)))
    return best
for r in (8,9,10):
    f=[n for n in range(12*r,80*r) if crl(n,mlow(r,n),pr)<=Z(r)-1]; print(r,'proved tail fails',len(f),f[:3])
for r in range(11,19):
    f=[n for n in range(12*r,80*r) if crl(n,mlow(r,n),list(B.values()))<=Z(r)-1]; print(r,'BK tail fails',len(f),f[:3])
