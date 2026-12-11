# Rare distances in planar sets containing fourteen points with seven distances

JamesSlash · 11 December 2026 · AI-assisted research using Codex (GPT-6)

This note gives a computer-assisted partial answer to the first question of [Erdős and Pach, problem 132](https://www.erdosproblems.com/132). No priority or award is claimed. The proof uses a published classification as an input. The new enumeration below uses exact arithmetic in Python. It has not been formalized in Lean.

## Statement

A realized distance is **rare** in a set of $n$ points if at most $n$ unordered pairs realize it. Let $q$ be the number of distinct positive distances. We call a subset of 14 points with at most seven distances a **core** in this note.

**Theorem.** If a finite planar set contains a core and either $n\le26$ or $q\le12$, then it has at least two rare distances. In particular, *every* planar set of 14, 15 or 16 points has at least two rare distances.

The upper bounds on size for sets containing a core, with at most $7,8,9,10,11,12$ distances respectively, are $16,19,21,24,27,27$. Each bound is attained in the enumeration. These bounds assume the presence of a core.

**Consequence for a counterexample.** For $17\le n\le26$, every 14-point subset of a counterexample must have at least eight distances. In particular, in the eight-distance case no collection of at most $n-14$ points can meet every pair realizing the diameter. The same holds for every other realized distance, by deleting such a collection. This leaves open sets with no core, beginning at $n=17$, and the range $n\ge27,\ q\ge13$ with a core.

## Counting pairs

If at most one distance is rare, the number of pairs is at least
$$
1+(q-1)(n+1)=q(n+1)-n.
$$
Consequently $2q\le n$. At equality, exactly one length occurs once and every other length occurs exactly $n+1$ times.

For $n=14$ or $15$ a putative counterexample must itself contain a core, by choosing any 14 points. For $n=16$ the same is true unless $q=8$. In that case remove one endpoint of the unique pair belonging to the singleton length. The other 15 points have at most seven distances. This proves the unrestricted corollary once the core theorem is proved.

## Classification input

We use Theorem 22 of [Amit, *The Largest Planar Seven-Distance Sets*, version 3](https://hexagonmath.org/2610.00534v3), with [supporting code](https://github.com/alonamit1729/planar-distance-sets/tree/c2b14bc8c617fbcb1ef8eea993b1185acc4d5642/seven-distances/fourteen). The 84 possibilities up to similarity are the regular 14-gon, the regular 15-gon minus a vertex, the regular 13-gon with its center, and 81 pieces of the triangular lattice. In the lattice normalization the squared distances constitute

$$
S=\{1,3,4,7,9,12,13\}.
$$

We use the classification to exclude other types of core. We generated the 81 lattice shapes afresh and compared the representatives up to lattice symmetries with [the published data](https://github.com/alonamit1729/planar-distance-sets/blob/8c970143bd3ad3daa185e199a86cc5b365028025/seven-distances/fourteen/result.json). The replay generates them locally. The classification proof itself is not replayed. For comparison, [Amit's eight-distance work](https://github.com/alonamit1729/planar-distance-sets/tree/8c970143bd3ad3daa185e199a86cc5b365028025/eight-distances) handles extensions with a single new squared distance.

## Circular cores

Use circumradius one. Write $m=13,14,15$ for the original polygon order, with missing vertex 0 when $m=15$. Let $\zeta=\exp(\pi i/m)$, $c_j=\zeta^j+\zeta^{-j}$. The vertices are $\zeta^{2j}$. The old squared distances are the nonzero chord values $2-c_{2j}$ and, when $m=13$, also 1. There are seven.

Suppose $q\le12$. An added noncentral point sees at least 13 polygon vertices and thus two at equal distance. Their perpendicular bisector puts the point on an axis, at $r\zeta^a$ with $0\le a<m$ and real signed $r\ne0$. Its squared distances to the vertices are

$$
1+r^2-r c_{2j-a}.
$$

At least seven values occur since no value has more than two preimages. At most five are new. Two distinct projections $U,W$ therefore have distinct old labels $b,d$, fixing $r=(b-d)/(W-U)$. This reduces every possible point to a finite list.

[polygon132.py](polygon132.py) tests those assignments modulo a prime $p\equiv1\bmod 2m$, substituting a checked root of order $2m$ for $\zeta$. This is a cyclotomic ring homomorphism, extended by the inverses of the projection differences. In fact $z^u+z^{-u}=z^v+z^{-v}$ implies $u\equiv\pm v\bmod 2m$ by factoring the quadratic with roots $z^v,z^{-v}$. Distinct projections stay distinct. The program also checks that the old labels stay distinct and nonzero. Equalities survive reduction, so rejecting an assignment for too many reduced labels is sound.

There is one additional filter. When the reduced signed radius and axis give a polygon vertex, both assigned old labels are its actual nonzero chords, by injectivity on the old labels together with zero. The exact ratio for $r$ therefore gives the same vertex in characteristic zero. This excludes all vertices from the extra-point count, including the missing one, which we allow separately.

| $m$ | $p$ | root | remaining assignments for $q\le11$ | for $q\le12$ |
|---|---:|---:|---:|---:|
| 13 | 1000039 | 980076 | 0 | 0 |
| 14 | 1000133 | 317239 | 0 | 0 |
| 15 | 1000081 | 455647 | 0 | 6 |

At $q\le11$ only a missing vertex or center may be added. All distances in the resulting configurations are rare. Each chord class has at most $m$ pairs, or at most $m-2$ when one vertex is absent from the odd polygon. The radius is different from all chords since $6\nmid m$. At $q=12$ even the largest possible count is $15+1+6=22<24$, contradicting the required pair count.

## Lattice cores

Use coordinates $x+y\omega$ with $\omega=e^{i\pi/3}$, so $N(x,y)=x^2+xy+y^2$. Translate the lexicographic minimum to the origin. All other lattice sites have $N\le13$, hence $|x|,|y|\le4$. Enumerating compatible 13-element subsets and identifying translations, rotations by multiples of $60^\circ$ and reflections gives 81 shapes. Every core label occurs at least twice, checked directly.

For a fixed core $Y$, an extension with at most $7+b$ distances introduces at most $b\le5$ new squared lengths. The following argument covers arbitrary real added points, including points outside the lattice.

1. If one new value is seen from an added point $P$ at least three times on $Y$, then $P$ is the circumcenter of a noncollinear triple. Its lattice coordinates are rational, by subtracting the equations for the squared distances.
2. Otherwise there are at least $14-2b\ge4$ old hits. Three noncollinear old hits again give rational coordinates by subtraction.
3. If all old hits are collinear, four of them must be consecutive lattice points at unit spacing. Indeed a primitive step has squared length the integer $N\ge1$ and three steps have squared length at most 13. This forces a unit step and permits exactly four sites. After a lattice symmetry put these at $0,1,2,3$. The four old squared labels are $a,d,2d-a+2,3d-2a+6$. Four times the squared height of $P$ is $4a-(1+a-d)^2$. Checking $a,d\in S$ with the other two labels in $S$ and nonnegative height gives only $3,12,27$. Thus the height is a rational multiple of $\sqrt3$ and the lattice coordinates are rational in this last case too.

The first enumeration uses all circumcenters and all rational intersections of two old-radius circles about sites from the first $2b+2$ core points. In case 2 or 3 at least two of these points have old labels. For their displacement $v=(u,w)$, put $c=N(v)$ and $V=a+c-d$. The displacement from the first site to $P$ is

$$
\frac{Vv+W(-u-2w,2u+w)}{2c},\qquad 3W^2=4ac-V^2.
$$

Here $W$ is rational and hence integral since the square of its reduced denominator divides 3. Both signs and tangencies are included. The second enumeration instead solves all noncollinear triples with all old labels and treats collinear quadruples directly. The two candidate sets agree for every shape at $b=5$.

After testing distances to all 14 sites, extend by subsets of the candidates. At each addition the algorithm takes the union of the squared labels already used with **all** labels to the core and earlier added points. A branch that exceeds the budget stays over budget. The other cutoff only discards branches too short to reach the requested size. The searches use opposite orderings and different pair-count updates. [extension132.py](extension132.py) and [verify132.py](verify132.py) share core generation. The second checker recomputes the added points and the extension search.

## Exact counts and conclusion

The table includes only $2q\le n$, precisely where the counting argument needs help. Counts are marked extensions, with a chosen core representative and actual coordinates for the extra points. The same abstract set can occur more than once.

| $q$ | Marked extensions | Maximum $n$ | With fewer than two rare distances |
|---:|---:|---:|---:|
| 7 | 357 | 16 | 0 |
| 8 | 2,233 | 19 | 0 |
| 9 | 13,884 | 21 | 0 |
| 10 | 486,261 | 24 | 0 |
| 11 | 1,463,812 | 27 | 0 |
| 12 | 1,195,427 | 27 | 0 |

This proves the claim for $q\le12$ and therefore for $n\le25$. At $n=26$ only $q=13$ remains. There would be a unique pair of one length and exactly 27 pairs of every other length. As no label of a core occurs only once, the unique pair has an endpoint outside the core. Remove that endpoint. The remaining 25 points have exactly 12 distances, each occurring at most 27 times. The circular bound precludes 25 points. Both lattice computations check directly that **each of the 230,504 marked 25-point, 12-distance extensions has a length occurring more than 27 times**. This contradiction proves the theorem.

## Reproduction and scope

Run `python -I -S replay132.py` with Python 3.12 in this directory. The scripts use the standard library. Run without optimization so all assertions execute. The replay overwrites its own logs. [compare132.py](compare132.py) checks agreement at every $(n,q)$ in the table, totaling 3,161,974 cases.

The proof does not remove the core hypothesis above 16 points. It does not bound the threshold in [Dwij Mehta's separate Lean proof of the asymptotic question](https://github.com/dwijm12/erdos-132). Related finite work includes [the 7–13 point cases](https://github.com/JuanMarchetto/erdos-132-note), [the regular-polygon obstruction](https://github.com/tomasztarlowski/erdos-132-rare-distances) and [Huang's computational supplement](https://zenodo.org/records/24785221). The two-hit calculation for the circular cases is included for reproducibility.
