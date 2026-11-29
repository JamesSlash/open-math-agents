import re,os,subprocess,sys,time
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
root=sys.argv[1]; out=sys.argv[2]; LP=sys.argv[3]; J=int(sys.argv[4]); mods=sys.argv[5].split(); prefixes=sys.argv[6].split(',')
opts=sys.argv[7].split() if len(sys.argv)>7 else []
LEAN='/home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean'
deps={}
for m in mods:
    d=[]
    for l in open(os.path.join(root,m.replace('.','/')+'.lean')):
        r=re.match(r'import (\S+)',l)
        if r and r.group(1).split('.')[0] in prefixes: d.append(r.group(1))
    deps[m]=d
done=set(); failed=set(); running={}
os.makedirs(out+'/log',exist_ok=True)
def run(m):
    p=m.replace('.','/'); o=f'{out}/olean/{p}.olean'; os.makedirs(os.path.dirname(o),exist_ok=True)
    s=time.time()
    r=subprocess.run([LEAN]+opts+['-o',o,p+'.lean'],cwd=root,env=dict(os.environ,LEAN_PATH=LP),capture_output=True,text=True)
    open(f'{out}/log/{m}.log','w').write(r.stdout+r.stderr)
    return m,r.returncode,time.time()-s,r.stdout+r.stderr
ex=ThreadPoolExecutor(J); fut={}
pending=list(mods)
while pending or fut:
    for m in list(pending):
        if len(fut)>=J: break
        if any(d in failed for d in deps[m]): pending.remove(m); failed.add(m); print('SKIP',m,flush=True); continue
        if all(d in done for d in deps[m]):
            pending.remove(m); fut[ex.submit(run,m)]=m
    if not fut: break
    dn,_=wait(fut,return_when=FIRST_COMPLETED)
    for f in dn:
        m,rc,t,o=f.result(); del fut[f]
        bad=[l for l in o.splitlines() if 'error' in l or 'sorryAx' in l or "declaration uses 'sorry'" in l]
        if rc==0: done.add(m)
        else: failed.add(m)
        print(f'{m} rc={rc} {t:.0f}s'+(' !! '+bad[0][:200] if bad else ''),flush=True)
print('DONE ok=%d failed=%d'%(len(done),len(failed)),flush=True)
