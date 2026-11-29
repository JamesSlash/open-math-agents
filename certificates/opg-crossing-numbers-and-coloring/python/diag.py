from boxes import *; from search import *
import time
bx=box_of('aAABBBXbAXbA'); print([tuple(map(str,i)) for i in bx])
t=time.time(); L=certify2('aAABBBXbAXbA',bx,0,K=Q(407,18),maxdepth=12); print(L and len(L), L, time.time()-t)
