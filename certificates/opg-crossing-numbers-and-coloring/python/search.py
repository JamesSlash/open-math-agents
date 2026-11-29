"""Witness search for re-certifying boxes (uses the author's polynomial/sampling code for
speed; every result is re-verified independently and in Lean)."""
import sys, math
from fractions import Fraction as Q
sys.path.insert(0, '/workspace/albertson-audit/src/zenodo/repo')
import sampling
from polynomials import bernstein_fast
from sampling import edge_primitives, legal, possible_modes, RHO, B as BV, X as XV, TARGET, fall
from boxes import line_points

K = Q(203, 9)

def ordinary(s, mu, K):
    I = Q(math.floor(K * (s - 2)))
    den = RHO*(RHO-XV)*(RHO-2*XV)*(RHO-3*XV)
    return 5*fall(s,2)*mu*(RHO-2*XV)*(RHO-3*XV) - I*den - fall(s,4)*TARGET

def clique(u, v, mu, K):
    g=RHO-BV; den=BV*g*(g-XV)
    f1=(u+v-1)*BV-v*RHO+v*XV; f2=2*v*RHO-(u+2*v-1)*BV-2*v*XV
    en=Q(v*(v-1),2)*den+u*f1*g*(1-XV)+u*f2*(mu-BV*(BV-XV)/2)
    ln=5*en-Q(math.floor(K*(u+v-2)))*den
    b4=BV*(BV-XV)*(BV-2*XV)*(BV-3*XV); h=80*(BV-6*XV); q=BV-7*XV
    ONE=sampling.ONE
    pairs={2:(BV-XV,ONE),3:(g-2*XV,ONE),4:((g-2*XV)*(g-3*XV),BV)}
    out={}
    for j,(dj,dn) in pairs.items():
        nj=fall(u,j)*fall(v,4-j)
        out[j]=h*dj*ln-fall(v,4)*q*den*dj-nj*dn*(h*TARGET-b4*q)
    return out

def gallai_safe(bx):
    (r0,r1),_,(x0,x1)=bx
    if r1+2*x1<=2 or r0>=2: return True
    if x0>0 and line_points(bx)==[]: return True
    return False

def minb(poly, bx):
    c,_=bernstein_fast(poly, bx)
    return min(c.values())

def find_witness(bx, K=K, allowG=True, umax=45, vmax=40, smax=80):
    prims = edge_primitives(bx)
    tags = [t for t in prims if (t != 'G' or allowG)]
    best=None
    # ordinary
    for t in tags:
        for s in range(4, smax):
            if not legal(bx,'F',s,0): continue
            m = minb(ordinary(s, prims[t], K), bx)
            if m > 0: return ('F', s, 0, t, m)
            if best is None or m>best[-1]: best=('F',s,0,t,m)
    for t in tags:
        for u in range(4, umax):
            for v in range(4, vmax):
                if not legal(bx,'C',u,v): continue
                ps = clique(u, v, prims[t], K)
                ms = [minb(ps[j], bx) for j in possible_modes(bx,u,v)]
                m = min(ms)
                if m > 0: return ('C', u, v, t, m)
                if best is None or m>best[-1]: best=('C',u,v,t,m)
    return ('FAIL',)+tuple(best or ())

AXL=('aA','bB','xX')
def certify(path, bx, depth, K=K, maxdepth=8, log=print, allowG_fn=gallai_safe):
    """returns list of (path, witness) leaves or None"""
    w = find_witness(bx, K, allowG=allowG_fn(bx))
    if w[0] != 'FAIL':
        return [(path, w)]
    if depth >= maxdepth:
        log(f"  give up at {path} best={w}")
        return None
    # try splitting along each axis, pick first success (prefer widest relative axis)
    for ax in (0, 2, 1):
        lo, hi = bx[ax]; mid = (lo+hi)/2
        b1 = list(bx); b1[ax] = (lo, mid); b2 = list(bx); b2[ax] = (mid, hi)
        L = certify(path+AXL[ax][0], tuple(b1), depth+1, K, maxdepth, log, allowG_fn)
        if L is None: continue
        H = certify(path+AXL[ax][1], tuple(b2), depth+1, K, maxdepth, log, allowG_fn)
        if H is None: continue
        return L + H
    return None

def certify2(path, bx, depth, K=K, maxdepth=12, log=print, allowG_fn=gallai_safe):
    """Greedy-axis bisection: split along the axis whose halves have the best margins."""
    w = find_witness(bx, K, allowG=allowG_fn(bx))
    if w[0] != 'FAIL':
        return [(path, w)]
    if depth >= maxdepth:
        log(f"  give up at {path} best={w[:5]}")
        return None
    def sc(w): return 1e9 if w[0] != 'FAIL' else (float(w[-1]) if len(w) > 1 else -1e18)
    cands = []
    for ax in (0, 1, 2):
        lo, hi = bx[ax]; mid = (lo+hi)/2
        b1 = list(bx); b1[ax] = (lo, mid); b1 = tuple(b1)
        b2 = list(bx); b2[ax] = (mid, hi); b2 = tuple(b2)
        s1 = sc(find_witness(b1, K, allowG=allowG_fn(b1))); s2 = sc(find_witness(b2, K, allowG=allowG_fn(b2)))
        cands.append(((s1 >= 1e9) + (s2 >= 1e9), min(s1, s2), ax, b1, b2))
    cands.sort(key=lambda c: (-c[0], -c[1]))
    _, _, ax, b1, b2 = cands[0]
    L = certify2(path+AXL[ax][0], b1, depth+1, K, maxdepth, log, allowG_fn)
    if L is None: return None
    H = certify2(path+AXL[ax][1], b2, depth+1, K, maxdepth, log, allowG_fn)
    if H is None: return None
    return L + H
