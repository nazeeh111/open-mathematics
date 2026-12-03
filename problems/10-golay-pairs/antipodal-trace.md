# A finite-field test for antipodal products at every odd half-length

Let $n=2m>2$ with $m$ odd. For one sign row $A$, let $F_i=[A_i\ne A_{i+m}]$ and let $c=(m-1)/2$. Arithmetic below is in the cyclic ring $R=\mathbb F_2[z]/(1+z^m)$. Put $f=z^{-c}F$, let $\bar f(z)=f(z^{-1})$, and set $C=f+\bar f$. The two centered agreement folds of a binary aperiodic Golay pair must satisfy
$$\bar X=X,\quad \bar Y=Y,\quad XY=1,\quad X+Y=C.$$
These identities apply when the partner of the specified row is arbitrary. Coincidence of the folds has already been ruled out by the ordinary, noncyclic selector identity. [Fold identities and proof of noncoincidence](antipodal-asymmetry.md)

## Exact test at the cyclic level

For each divisor $d>1$ of $m$, let $e_d$ be the least positive $e$ such that $2^e\equiv\pm1\pmod d$. Partition the primitive $d$th roots in characteristic two into orbits under squaring and inversion. There are $r_d=\varphi(d)/(2e_d)$ orbits. On a representative $\zeta$, $C(\zeta)$ belongs to $K_d=\mathbb F_{2^{e_d}}$.

**The cyclic equations have a solution exactly when each nonzero $C(\zeta)$ satisfies**
$$\operatorname{Tr}_{K_d/\mathbb F_2}\!\left(1/C(\zeta)\right)=0.$$
A zero component fixes $X(\zeta)=1$. A nonzero admissible component gives two choices independently of those at all other orbits. This tests compatibility of folds. The full polynomial identity, sign conditions, and integer autocorrelations impose additional restrictions.

Indeed the polynomial $1+z^m$ is squarefree. On the inversion-fixed subalgebra the CRT decomposition gives one component $\mathbb F_2$ at $z=1$ and one $K_d$ for each orbit just described. If inversion acts within a Frobenius orbit, take its fixed subfield. If it exchanges two Frobenius orbits, choosing the value on one determines the value on the other. These choices reconstruct a polynomial over the binary field by CRT. The value of $C$ at one is zero and $X(1)=1$. In $K_d$ the equation is $X^2+CX+1=0$. For $C\ne0$, set $u=X/C$. Then $u^2+u=1/C^2$. The map $u\mapsto u^2+u$ has kernel of size two and its image is the trace-zero subspace, by the trace identity and dimension. The trace of a square equals the trace of its root. This proves the test and the root counts.

Write $r=\sum_{d\mid m,d>1}r_d$. Exactly $2^{(m-1)/2-r}$ different $C$ pass this cyclic test, including zero. Each comes from $2^{(m+1)/2}$ raw antipodal patterns $F$, because reflection pairs the noncentral sites. Removing the impossible zero gives at most
$$2^{m-r}-2^{(m+1)/2}$$
possible raw antipodal patterns for an actual pair. The coefficient of $v^t$ in $\prod_{d\mid m,d>1}(1+(2^{e_d-1}-1)v)^{r_d}$ counts the admissible $C$ with exactly $2^t$ ordered fold choices. [Component and fiber count checker](antipodal_trace.py)

## Two positions of disagreement with reversal

If the antipodal pattern differs from its reversal at just two positions, $C=z^j+z^{-j}$ for $1\le j\le(m-1)/2$. At every $m$th root $\zeta$, $X(\zeta)$ must equal $\zeta^j$ or $\zeta^{-j}$.

**Let $M$ be the product of all prime powers $\ell^a\parallel m$ for which the multiplicative order of two modulo $\ell$ is even. The two-position defect is compatible with the cyclic equations if and only if $M\mid j$.**

To see this, first consider an order $d\mid m$ for which inversion acts within a Frobenius orbit. Then $-1$ is a power of two modulo $d$. An inversion-fixed $X(\zeta)$ must be fixed by that Frobenius power. The two proposed values are exchanged and coincide only when $d\mid j$. For every odd prime power, the unit group is cyclic and its only involution is $-1$. The order of two at $\ell^a$ differs from its order at $\ell$ by an odd factor. Thus the stated product $M$ must divide $j$. Conversely every self-reciprocal order $d$ divides $M$, because each nontrivial prime-power component of $d$ also has $-1$ as a power of two. For the other orders the two Frobenius orbits exchanged by inversion are distinct. Choose either proposed value on the first orbit and the inverse choice on its reciprocal orbit. When $d\mid j$ the values coincide. CRT gives all solutions. The number of ordered choices for an admissible displacement is
$$2^{\sum_{d\mid m,\ d\nmid j}\varphi(d)/(2\operatorname{ord}_d(2))}.$$

In particular, whenever every prime divisor of $m$ has even order of two, the antipodal product pattern of **either** row of an actual pair differs from its reversal in at least four positions. This includes mixed lengths such as $m=85$, where no single power of two equals $-1$ simultaneously modulo 5 and 17. The bound four is attained at length ten. [Direct CRT generation](two_antipodal_mismatches.py)

The following direct controls enumerate every symmetric binary fold at the chosen half-length, compute its inverse in the cyclic ring and compare the sizes of all fibers and all two-position candidate sets.

~~~sh
python3 antipodal_trace.py 21 --control
python3 two_antipodal_mismatches.py 21 --control
~~~


## Formal verification

[AntipodalTrace.lean](lean/AntipodalTrace.lean) proves the finite-field equivalence `trace_iff_inverse_sum` and the self-reciprocal root obstruction `two_site_obstruction`. The passage from a pair of rows to the cyclic ring, the CRT enumeration and the integer sign checks are supplied separately. Use Lean 4.19.0 with the [pinned mathlib checkout](lean/ternary-product-verification.md). From that checkout run `lake env lean -DwarningAsError=true /absolute/path/to/AntipodalTrace.lean`.


## Ordinary lift at lengths through 2,000

For every odd $1<m\le1000$, the antipodal-product word of either row at length $2m$ must differ from its reversal in at least four positions. Remove half-lengths containing a prime congruent to three modulo four by the classical binary length obstruction. For each remaining $m$, the component count above gives the exact number of two-position folds for each displacement. Only ten half-lengths have a nonzero total. The range audit covers all 2,450 displacements at those ten lengths, including the displacements with no cyclic solutions.

| Half-length | Ordered cyclic folds |
|---:|---:|
| 73 | 576 |
| 89 | 704 |
| 233 | 1,856 |
| 337 | 43,008 |
| 365 | 9,216 |
| 445 | 11,264 |
| 601 | 1,228,800 |
| 881 | 112,640 |
| 937 | 7,488 |
| 949 | 2,359,296 |

A row reversal exchanges the two agreement masks. Their distinct folds thus need one representative per pair. Of 1,887,424 representatives, 1,152,834 give consistent [affine lift equations](odd-fold.md). All 1,888,346 assignments in those affine spaces fail the ordinary polynomial identity. These figures refer solely to two-position differences. [Coverage receipt](certificates/two-position-through-2000.json) · [Coverage audit](two_mismatch_range.py) · [Displacement search](two_mismatch_scan.py) · [Independent Python lift](antipodal_lift.py).

From the problem folder, reproduce the complete receipt with the following commands. The native checker uses fixed-size storage up to half-length 2,047. An [unbounded implementation](big_sparse_folds.cpp) has the same input and output format.

~~~sh
mkdir -p .fold-run
c++ -O3 -std=c++17 big_sparse_folds_fast.cpp -o .fold-run/big-sparse
python3 replay_two_mismatch.py certificates/two-position-through-2000.json .fold-run/big-sparse --jobs 4
~~~
