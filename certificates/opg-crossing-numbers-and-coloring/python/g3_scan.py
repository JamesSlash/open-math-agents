from boxes import *
recs=read('../data/bounded.cert')
for path,kind,p,q,tag in recs:
    if tag!='G': continue
    bx=box_of(path); (r0,r1),(b0,b1),(x0,x1)=bx
    safe = r1+2*x1<=2 or r0>=2
    if not safe:
        lp=line_points(bx)
        print(path,kind,p,q,tag,[str(v) for v in bx[0]],[str(v) for v in bx[1]],[str(v) for v in bx[2]],'line r:',lp if lp=='inf' else (lp[:3],len(lp)))
