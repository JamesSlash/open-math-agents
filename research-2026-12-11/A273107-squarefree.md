# Squarefree inputs for A273107

JamesSlash · 11 December 2026 · AI-assisted work using Codex (GPT-6)

The [Lean file](A273107Progress.lean) proves the following partial results for [Sun's conjecture](https://oeis.org/A273107). See the [main note](A273107.md) for the statement and the earlier arguments. The unrestricted conjecture remains open.

## Two different triangles from binary norms

For $d=2$ or $3$, suppose $n>0$ is nonsquare and $-d$ is a square modulo $n$. When $d=3$, assume also that $n$ is odd. Then

$$
n=u^2+dv^2,\qquad u\ge0,\quad v>0.
$$

To see this, take a root $r$ modulo $n$. Map each pair of integers $0\le i,j\le\lfloor\sqrt n\rfloor$ to $i-rj$ modulo $n$. There are more than $n$ pairs. Taking absolute coordinate differences $x,y$ of a collision gives $x^2+dy^2=kn$ with $1\le k\le d$, since each coordinate square is strictly smaller than $n$. For $d=3$ the possibility $k=2$ is excluded modulo 4. If $k=d$, then $d\mid x$, so take $(u,v)=(y,x/d)$. If $k=1$ take $(u,v)=(x,y)$. In either case $v=0$ would make $n$ a square.

The two values of $d$ yield the tuples $(v,0,v,u)$ and $(v,v,v,u)$ respectively. The corresponding hypotenuses are $17v$ and $25v$. If both roots exist for an odd nonsquare, the tuples differ in the second coordinate. This is `SunBinary.two_roots`.

In particular, **every prime $p\equiv1,19\pmod{24}$ has at least two tuples**. Quadratic reciprocity gives the root of $-2$ since $p\equiv1,3\pmod8$. As $3\mid p-1$, there is an element $z$ of order three in the multiplicative group. Hence $z^2+z+1=0$ and $(2z+1)^2=-3$. This is `SunBinary.prime_classes`.

## Two tuples from just one binary norm

Suppose $n$ is odd, squarefree and composite. Either of these conditions suffices for two tuples.

* $-2$ is a square modulo $n$.
* $3\nmid n$ and $-3$ is a square modulo $n$.

Factor $n=ab$ with $a,b>1$. Use the corresponding $d$ and reduce the modular root to each factor. Write $a=u^2+dv^2$, $b=s^2+dt^2$. The four variables are positive since the factors are nonsquares and $d\nmid n$. Now

$$
n=(us-dvt)^2+d(ut+vs)^2=(us+dvt)^2+d(ut-vs)^2.
$$

The quantities $ut+vs$ and $|ut-vs|$ differ, and the latter is positive since $n$ is nonsquare. Applying the same triangle construction twice gives distinct tuples. This is `SunBinary.composite`.

## Finite certificate and all powers of four

The certificate uses 13,033 ternary triples $(x,y,z)$ with different labels $x+4096y+4096^2z$. For every label Lean checks the decoded triple against the right-triangle condition and the two positivity conditions. A bit set stores the squares of $0,\ldots,1023$. Shifting by $x^2+y^2+z^2$ marks the inputs represented with this label. The two running masks store the union and the inputs hit at least twice. Strict ordering prevents duplicate labels. A separate mask marks multiples of four.

The Lean kernel checks the resulting coverage by `decide +kernel`. Thus $a(n)\ge2$ for $55<n<2^{20}$ with $4\nmid n$. This is `SunCover.range_bound`. The method adapts [Oceanswave's A273108 certificate](https://github.com/lefttosolve2/open-math-agents/blob/bcfa4c90311eff9e07a73bfaf2d82b3a63173841/proofs/oeis-a273108.R1.H1.lean) to a different predicate and range. See [LICENSE](LICENSE) and [NOTICE](NOTICE).

Using the small cases, scaling, and the transition from each exceptional seed, `OMA.R_oeis_a273107_R1.through_powers` proves both implications in the original conjecture for **every positive $n=4^k m$ with $m<2^{20}$**, with no upper bound on $k$.

## Remaining work

`OMA.R_oeis_a273107_R1.sufficient` is a conditional theorem. It isolates two estimates still required by Lean.

1. $a(n)\ge2$ for the squarefree inputs $n\ge2^{20}$ outside the families above.
2. $a(p^2m)\ge2$ for $p\ge7$ prime, $m\in\{1,2,5,6,7,10,23,26,31,42,55\}$ and $p^2m\ge2^{20}$.

The [prime-square argument](A273107-prime.md) is a proposed proof on paper of the second estimate. The [earlier exact calculation](twoforms.log) checks the original conjecture up to $10^8$. The large-number argument in the main note does not provide a numerical cutoff covering the interval above that calculation.

To replay the formal work, run `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false A273107Progress.lean` in a Lean 4.33.1 project using Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The file is self-contained apart from Mathlib. Its `#print axioms` commands show the dependencies of the main conclusions. See the [local compiler log](A273107Progress.log).
