import itertools
def loc(ab, ad, bd):  # loc(a,b): sign values
    if ab==0: return 0
    return int(((ad>0)!=(ab>0)) and ((-bd>0)!=(-ab>0)))
bad=0;cnt=0
for ab,ac,bc in itertools.product([1,-1,0],repeat=3):
    if [ab,ac,bc].count(0)>1: continue
    for ad,bd,cd in itertools.product([1,-1],repeat=3):
        terms=[ab*cd,-ac*bd,ad*bc]; nz=[t for t in terms if t!=0]
        if nz and (all(t>0 for t in nz) or all(t<0 for t in nz)): continue
        if ab==0 and not (ac==-bc and ad==-bd): continue
        if ac==0 and not (ab==bc and ad==-cd): continue
        if bc==0 and not (ab==-ac and bd==-cd): continue
        cnt+=1
        f=(loc(ab,ad,bd)+loc(ac,ad,cd)+loc(bc,bd,cd)+int(bd>0))%2
        cyc=int([ab>0,bc>0,-ac>0].count(True)>=2)
        if f!=cyc: bad+=1
        # LY: loc(a,b)+loc(b,a)+side a+side b == 1  (a,b two dirs, ab may be 0)
print(cnt,bad)
bad=0
for ab in [1,-1,0]:
    for ad,bd in itertools.product([1,-1],repeat=2):
        if ab==0 and ad==bd: continue
        f=(loc(ab,ad,bd)+loc(-ab,bd,ad)+int(ad>0)+int(bd>0))%2
        if f!=1: bad+=1
print("LY bad",bad)
