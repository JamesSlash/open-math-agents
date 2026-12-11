"""Compare the tabulations with the same cutoff. Run from this directory."""
import ast
from collections import Counter
from pathlib import Path
def read(name):
    raw=Path(name).read_bytes()
    text=raw.decode('utf-16' if raw[:2] in (b'\xff\xfe',b'\xfe\xff') else 'utf-8-sig')
    tail=text.strip().splitlines()[-1]
    return ast.literal_eval(tail[tail.index('['):])
C=Counter()
for name,lo,hi in [('ext9.log',14,19),('exact132.log',20,23),('ext12.log',24,27)]:
    for (n,q,rare),v in read(name):
        assert rare>=2
        if lo<=n<=hi and n>=2*q:C[n,q]+=v
assert sorted(C.items())==read('second132.log')
assert sum(C.values())==3161974
print('Agreed on',sum(C.values()),'marked extensions.')
for q in range(7,13):
    print(q,sum(v for (n,s),v in C.items() if s==q),max(n for n,s in C if s==q))
