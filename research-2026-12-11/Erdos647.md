# Erdős 647 — a limit on divisor searches and a certified sparse search

[Erdős and Selfridge's question](https://www.erdosproblems.com/647) asks whether there exists $n>24$ such that $\tau(n-k)\le k+2$ for every $1\le k<n$. The historical £25 offer is for an example. The results below do not settle the question.

## What a fixed set of primes can detect

Let $M\ge 3$ encode the chosen primes as its prime divisors. A divisor is visible if it divides some power of $M$ or its complementary divisor does. This allows unlimited exponents, so visible divisors need not be small.

**Theorem.** For each fixed $M$ there are arbitrarily large $n$ that fail the original condition at $k=1$, yet at every shift $k$ the number of visible divisors of $n-k$ is at most $k+2$.

More generally, let $r\ge1$, $a\ge r^2 2^r$, $M^a\mid n$ and $n\le 2^{(r-1)a}$. If $k$ is a violating shift, write $m=n-k$, $g=\gcd(m,M^a)$ and $u=m/g$. Then
$$
 k<2^a,\quad g\mid k,\quad \gcd(u,M)=1,\quad u>1,\quad
 u\ \text{is composite},\quad \tau(g)\tau(u)>k+2.
$$
These hypotheses are sufficient for the screen theorem and are intentionally conservative. They are not assumptions on the separate numerical search.

**Proof.** For each prime power $p^b$, the inequality $b+1\le r2^{\lfloor b/r\rfloor}$ gives $(b+1)^r\le r^r p^b$. For $p\ge2^r$, the simpler inequality $b+1\le2^b$ removes the factor $r^r$. Multiplication gives
$$
 \tau(m)^r\le (r^r)^{2^r}m\le 2^a m\le (2^a)^r.
$$
Therefore every violation has $k<2^a$. If $p\mid M$ also divided $u$, then $p^{a+1}$ would divide $m$, so $p^a$ would divide both $n$ and $m$, hence $k$. This contradicts $0<k<2^a$. Since $g\mid k$, every divisor of $m$ supported on the primes of $M$ divides $k$. Counting these and their partners gives at most $2\tau(k)\le k+2$, because a proper divisor is at most $k/2$. Also $\tau(m)=\tau(g)\tau(u)$, so $\tau(u)>2$. For a concrete infinite family choose $r=M+1$ and take $n=M^a$ with $a$ arbitrarily large. The factors $1,M-1,(M^a-1)/(M-1),M^a-1$ are distinct divisors of $n-1$.

The formal proof in [Erdos647Progress.lean](Erdos647Progress.lean) uses a [gcd lemma from an upstream Lonely Runner proof](https://github.com/lefttosolve2/open-math-agents/blob/9ae139deef73d7ebde1195f6d2ed68705554498a/proofs/LonelyRunnerConjecture.lonely_runner_conjecture.variants.tao_2017.R1.H1.R1.H2.R1.H2.lean#L22-L37). It extends the fixed divisor-size cutoff considered by another contributor in the [problem notes](https://lefttosolve.com/p/Erdos647.erdos_647).

## A separate search over one billion endpoints

Set $W=963761198400$. Take $n=Wt$ with $103760143246\le t\le104760143245$. These are exactly one billion consecutive **multiples of $W$** beginning just above $10^{23}$. The gaps between these multiples remain untested by this search.

For $k\in\{1,2,3,4,5,6,8,9,10,12,16,18,20,24\}$, put $q=(W/k)t-1$. We have $\gcd(k,q)=1$ and $4\tau(k)>k+2$. If $29\le p\le10007$ is prime and $t\equiv (W/k)^{-1}\pmod p$, then $1,p,q/p,q$ are distinct divisors of $q$ since $q>10007^2$. Thus $\tau(n-k)=\tau(k)\tau(q)>k+2$.

The residue tests exclude 999,999,640 endpoints. The remaining 360 each have an explicit list of $k+3$ distinct positive divisors of $n-k$, with $k\le9$. The list for each endpoint is in [residual-divisors.json](residual-divisors.json).

Run `python -I -S progression.py` with Python 3.12 to replay the full search and independently check every residual list using only integer arithmetic and the standard library. This computational result was replayed separately from the Lean proof. It does not assert a contiguous exclusion interval or a prize claim.
