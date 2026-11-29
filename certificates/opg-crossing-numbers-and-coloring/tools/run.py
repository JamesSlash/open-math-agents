import sys, subprocess, resource, time, os
root = "/workspace/albertson-cert"
lp = open(f"{root}/.leanpath").read().strip()
lean = "/home/box/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean"
for m in sys.argv[1:]:
    f = m.replace('.', '/') + '.lean'
    o = f"olean-out/{m.replace('.', '/')}.olean"
    os.makedirs(os.path.dirname(f"{root}/{o}"), exist_ok=True)
    t = time.time()
    p = subprocess.run([lean, "-o", o, f], cwd=root, env={**os.environ, "LEAN_PATH": f"{root}/olean-out:{lp}"},
                       capture_output=True, text=True)
    ru = resource.getrusage(resource.RUSAGE_CHILDREN)
    out = (p.stdout + p.stderr).strip()
    print(f"{m}: rc={p.returncode} wall={time.time()-t:.1f}s maxrss(all children so far)={ru.ru_maxrss/1024:.0f}MB", flush=True)
    if out: print(out[:3000], flush=True)
