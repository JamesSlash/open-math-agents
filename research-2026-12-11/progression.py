"""Check Erdős 647 on one billion multiples of W, starting just above 10^23.

Run python progression.py to replay using only the standard library and
the supplied list of explicit divisors. Use --build with SymPy installed
to generate the residual certificates. No primality claims are needed.
"""
from pathlib import Path
import sys, math, json

W=963761198400
start=(10**23+W-1)//W
count=1_000_000_000
chunk=10_000_000
shifts=[1,2,3,4,5,6,8,9,10,12,16,18,20,24]
limit=10007
file=Path(__file__).with_name("residual-divisors.json")

def require(test):
    if not test:
        raise ArithmeticError("certificate failed")

def small_primes():
    for p in range(29,limit+1):
        if all(p%i for i in range(2,math.isqrt(p)+1)):
            yield p

def congruences():
    for k in shifts:
        # n = W*t and q = (W/k)*t - 1. Then n-k=k*q and gcd(k,q)=1.
        require(W%k==0 and all((W//k)%p==0 for p in range(2,k+1)
                 if k%p==0 and all(p%d for d in range(2,p))))
        require(4*sum(k%i==0 for i in range(1,k+1))>k+2)
        require((W//k)*start-1>limit**2)
    for p in small_primes():
        for k in shifts:
            # Exactly the residue of t with p dividing q. The four divisors
            # 1,p,q/p,q are distinct since q>p^2, so tau(n-k)>k+2.
            a = W//k
            r = pow(a,-1,p)
            require((a*r-1)%p==0)
            yield p, r

def scan():
    classes=list(congruences())
    for offset in range(0,count,chunk):
        lo=start+offset
        size=min(chunk,count-offset)
        alive=bytearray(b'\1')*size
        for p,r in classes:
            first=(r-lo)%p
            alive[first::p]=bytes(len(range(first,size,p)))
        i=alive.find(b'\1')
        while i!=-1:
            yield (lo+i)*W
            i=alive.find(b'\1',i+1)

def build(n):
    from sympy import divisors
    for k in range(1,200000):
        d=[int(v) for v in divisors(n-k,generator=True)]
        if len(d)>=k+3:
            return [k,sorted(d)[:k+3]]
    raise ValueError(f"Test all remaining shifts for n={n}")

if __name__=='__main__':
    building='--build' in sys.argv
    table={} if building else json.loads(file.read_text())
    nleft=0
    worst=0
    print('W',W,'t',start,start+count-1,'n',start*W,(start+count-1)*W,flush=True)
    for n in scan():
        if building:
            table[str(n)] = build(n)
        k,divs=table[str(n)]
        require(0<k<n and len(set(divs))>=k+3 and all(d>0 and (n-k)%d==0 for d in divs))
        nleft+=1
        if k>worst:
            worst=k
            print('endpoint',n,'certified bad shift',k,flush=True)
    require(len(table)==nleft)
    if building:
        file.write_text(json.dumps(table,indent=1)+'\n')
    print('Excluded',count,'endpoints.',count-nleft,'by congruences and',nleft,
          'by explicit divisor lists. Largest listed shift',worst,flush=True)
