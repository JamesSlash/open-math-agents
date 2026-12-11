# The permanent of the squared Cauchy matrix

[Ali's question on MathOverflow](https://mathoverflow.net/questions/182939) asks for a closed form like the Cauchy determinant. There is a finite formula in ordinary univariate resultants. A single product of pairwise factors is impossible for every $n\ge2$.

Let $z,w$ be two lists of $n$ complex numbers. We only require $z_i\ne w_j$ for all $i,j$. Write $F(z,w)$ for the permanent of the matrix with entries $1/(z_i-w_j)^2$.

## An explicit formula

Set
$$
 P(X)=\prod_i(X-z_i),\qquad Q(X)=\prod_j(X-w_j),\qquad
 R_e(X)=\sum_i e_i\prod_{k\ne i}(X-z_k).
$$
Let $W(R,P)=RP'-R'P$ and let $\operatorname{Res}$ be the ordinary polynomial resultant. Then
$$
 \boxed{
 F(z,w)=\frac{\displaystyle\sum_{e\in\{-1,1\}^n}
   \left(\prod_i e_i\right)\operatorname{Res}(Q,W(R_e,P))}
 {2^n\,\operatorname{Res}(Q,P)^2}.}
$$

The denominator is $2^n\prod_{i,j}(z_i-w_j)^2$. Each numerator term is a Sylvester determinant. For $n>0$, changing every sign leaves the summand unchanged, so one may fix $e_1=1$ and divide by $2^{n-1}$ in place of $2^n$. This is an exponential finite formula. It requires neither symbolic coefficient extraction nor a sum over permutations.

**Proof.** Put $P_i=\prod_{k\ne i}(X-z_k)$. The identity $P=(X-z_i)P_i$ gives $W(P_i,P)=P_i^2$. By linearity and the evaluation formula for a monic resultant,
$$
 \operatorname{Res}(Q,W(R_e,P))
 =\prod_j W(R_e,P)(w_j)
 =\operatorname{Res}(Q,P)^2\prod_j\sum_i\frac{e_i}{(z_i-w_j)^2}.
$$
This calculation uses indexed products and so allows repeated roots. Expand the last product by choosing a row $f(j)$ for each column $j$. If some row is missing, flipping its sign cancels the term after multiplication by $\prod_i e_i$ and summation over signs. Otherwise $f$ is a permutation, every sign occurs twice, and the sum over signs gives $2^n$. This proves the formula, including the empty case. The sign cancellation is the polarization principle behind [Glynn's permanent formula](https://mathworld.wolfram.com/GlynnFormula.html).

## Why no Cauchy product works

Even the more general representation
$$
 F(z,w)= A(z)\prod_i B_i(w,z_i)
$$
is impossible when $n\ge 2$. Here $A$ can depend on all row variables together and each $B_i$ on the entire column list and one row variable. This includes every product of pairwise differences and their quotients on the domain. Factors involving only the columns can be absorbed into one $B_i$.

Take $u=(0,\ldots,0)$ and $v=(2,0,\ldots,0)$, and use row entries in $\{1,-1\}$. For $k$ negative entries, counting the permutations using each row in the first column gives
$$
 F(z,u)=n!,\qquad F(z,v)=(n-1)!\left(n-\frac89 k\right).
$$
There are no poles. If the proposed representation held, $F(z,v)/F(z,u)$ would be a product of factors depending separately on each row entry. Vary two entries independently and set all others equal to $1$. The four ratios must satisfy $r_{++}r_{--}=r_{+-}r_{-+}$. Instead,
$$
 r_{++}r_{--}-r_{+-}r_{-+}
 =1\left(1-\frac{16}{9n}\right)-\left(1-\frac8{9n}\right)^2
 =-\frac{64}{81n^2}.
$$
This contradiction proves the claim. The Lean proof cross-multiplies the identity, avoiding division by any unknown factor.

Even a proposed formula restricted to pairwise distinct nodes would face the same obstruction. After cross multiplication, the rectangle identity involves only values of $F$. Perturb both choices at each of the two rows, all the other rows and both column lists to make the nodes distinct, preserving the shared coordinates of the rectangle. Continuity away from cross poles then forces the same false identity in the limit. This last extension is an informal corollary.

## Scope and related work

The [Left to Solve problem](https://lefttosolve.com/p/mo-182939) records a different approach in desk note 2283437 using a squarefree coefficient of a Sylvester determinant. The proof above uses scalar resultants and also rules out the pure product interpretation. The [integer sign formula indexed by the LTS Wiki](https://github.com/open-goat/pequalnp-proofs/blob/4db4bf951404b36631eab8311508cfb712268273/lean/PEqualNP/Outside/L_lib_452.lean#L102-L155) is related to the polarization step. No claim of priority for those methods is intended.
