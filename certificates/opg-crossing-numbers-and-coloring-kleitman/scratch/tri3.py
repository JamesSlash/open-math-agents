import itertools, numpy as np
from scipy.optimize import linprog
# vars a1 a2 a3 gp gq gr ; b determined
def feasible(sg):
    # sg: signs for a1,a2,a3,b1,b2,b3,gp,gq,gr  (+1/-1)
    rows=[]
    # a1..a3, gp..gr directly; b1=a1+gp-gq etc
    M=np.zeros((9,6))
    M[0,0]=M[1,1]=M[2,2]=1
    M[3]=[1,0,0,1,-1,0]; M[4]=[0,1,0,0,1,-1]; M[5]=[0,0,1,-1,0,1]
    M[6,3]=M[7,4]=M[8,5]=1
    A=-(np.array(sg)[:,None]*M); b=-np.ones(9)
    r=linprog(np.zeros(6),A_ub=A,b_ub=b,bounds=[(None,None)]*6)
    return r.status==0
P=lambda s:s>0
bad=[]
for sg in itertools.product([1,-1],repeat=9):
    a1,a2,a3,b1,b2,b3,gp,gq,gr=sg
    xc=lambda s1,s2,t1,t2: int((P(s1)!=P(s2)) and (P(t1)!=P(t2)))
    lhs=xc(a1,b1,gp,gq)+xc(a2,b2,gq,gr)+xc(a3,b3,gr,gp)
    ins=lambda x,y,z: int(P(x)==P(y)==P(z))
    if (lhs-ins(a1,a2,a3)-ins(b1,b2,b3))%2==0: continue
    # bilinear sign constraints
    c1={a2*gp,a3*gq,a1*gr}; c2={b2*gp,b3*gq,b1*gr}
    if len(c1)==1 or len(c2)==1: continue
    if not feasible(sg): continue
    bad.append(sg)
print(len(bad), bad[:5])
