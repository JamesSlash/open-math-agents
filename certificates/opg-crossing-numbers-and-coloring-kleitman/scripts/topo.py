import re,sys,os
roots=sys.argv[1:]
seen=[];ext=set()
def visit(m):
    if m in seen: return
    f='AlbertsonK/%s.lean'%m
    for l in open(f):
        r=re.match(r'import (\S+)',l)
        if r:
            n=r.group(1)
            if n.startswith('AlbertsonK.'): visit(n[11:])
            elif not n.startswith('Mathlib'): ext.add(n)
    seen.append(m)
for r in roots: visit(r)
print(' '.join(seen)); print('EXT',' '.join(sorted(ext)),file=sys.stderr)
