import itertools
def sgnprod(*xs):
    p=1
    for x in xs: p*=x
    return p
def cone(sab, sad, sbd):  # delta in cone(a,-b): sign(b×δ)=sign(b×a)=sign(a×δ); b×a=-ab, b×δ=bd
    if sab==0: return 0
    return int(sbd==-sab==sad)
def side(sbd): return int(sbd<0)   # side(δ,b) = [b×δ>0]?? define below
bad=[];cnt=0
for ab,ac,bc in itertools.product([1,-1,0],repeat=3):
    if [ab,ac,bc].count(0)>1: continue
    for ad,bd,cd in itertools.product([1,-1],repeat=3):
        # GP: ab*cd - ac*bd + ad*bc = 0 sign feasibility
        terms=[ab*cd,-ac*bd,ad*bc]; nz=[t for t in terms if t!=0]
        if nz and (all(t>0 for t in nz) or all(t<0 for t in nz)): continue
        if ab==0 and not (ac==-bc and ad==-bd): continue
        if ac==0 and not (ab==-(-bc) and ad==-cd): pass
        # antipodal a,c: a=-c: a×b = -c×b = b×c -> ab == bc ; a×δ=-c×δ -> ad==-cd
        if ac==0 and not (ab==bc and ad==-cd): continue
        if bc==0 and not (ab==ac*-1*-1 and True): pass
        # b=-c: a×b=-a×c -> ab==-ac ; bd==-cd
        if bc==0 and not (ab==-ac and bd==-cd): continue
        cnt+=1
        c=lambda sxy,sxd,syd: cone(sxy,sxd,syd)
        # side(δ,b)=[b×δ>0]
        f=(c(ab,ad,bd)+c(ac,ad,cd)+c(bc,bd,cd)+int(bd>0))%2
        cyc=int([ab>0,bc>0,-ac>0].count(True)>=2)
        if f!=cyc: bad.append((ab,ac,bc,ad,bd,cd,f,cyc))
print(cnt,len(bad),bad[:6])
