import re,sys,os
root='/workspace/albertson/found'
seen=[]
def visit(m):
    if m in seen: return
    f=os.path.join(root,m.replace('.','/')+'.lean')
    for l in open(f):
        r=re.match(r'import (\S+)',l)
        if r:
            n=r.group(1)
            if n.split('.')[0] in ('Albertson','Schoenflies','Tablet'): visit(n)
    seen.append(m)
for r in sys.argv[1:]: visit(r)
print(' '.join(seen))
