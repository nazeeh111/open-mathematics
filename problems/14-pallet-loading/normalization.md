# Count-preserving dimension normalization

Given positive binary integers `A, B, a, b, n`, a deterministic polynomial-time transformation returns an equivalent decision instance with the same count `n`, tile sides at most $2n$ and pallet sides at most $2n^2$. Equivalence means that the original pallet can hold at least $n$ tiles exactly when the transformed pallet can. The transformed input has $O(\log(n+1))$ bits.

Consequently, unless P = NP, no polynomial-time many-one reduction from SAT to binary pallet loading can have a target count bounded by a polynomial in the SAT input length. This leaves open reductions with superpolynomial target counts and leaves general NP membership open.

## Which comparisons preserve the answer

It suffices to consider packings of exactly $n$ tiles, since surplus tiles can be deleted. Fix each tile's orientation and one separation inequality per pair. For example, if tile $u$ precedes tile $v$ horizontally, record the directed edge $u\to v$ with constraint $x_v\ge x_u+w_u$, where $w_u$ is tile $u$'s width. Use the analogous constraint on $y$ for vertical edges. The horizontal and vertical graphs of any feasible packing are acyclic because every directed edge imposes a strictly positive separation.

Conversely, for any such choice with acyclic graphs, assign each tile's lower coordinate on each axis the longest incoming path weight, using zero for the empty path. These coordinates are nonnegative and satisfy every chosen separation. The upper coordinate of each tile is the longest sum of side lengths along a directed path ending there, including the side length of the final tile. Every such path contains at most $n$ tiles and its sum has the form $ia+jb$ with $i,j\ge0$ and $i+j\le n$. The dimensions admit the chosen orientations and graphs exactly when all these sums fit on the corresponding axis. Thus preserving each comparison $ia+jb\le D$ for $D\in\{A,B\}$ and $i+j\le n$ preserves the answer in either direction.

## Compressing the tile aspect ratio

Order the sides so $a\ge b$ and write $r=b/a$. The order of the forms $i+jr$ for $i,j\ge0$ and $i+j\le n$ can change only at a crossing ratio with reduced denominator at most $n$. If $r$ already has reduced denominator at most $n$, use its reduced numerator and denominator as the two new sides.

Otherwise bracket $r$ between $p/q=0/1$ and $P/Q=1/1$. Maintain strict bracketing, $q,Q\le n$, and $Pq-pQ=1$. While $q+Q\le n$, compare $r$ with the mediant $(p+P)/(q+Q)$. Equality is impossible by the reduced-denominator assumption. If the mediant is below $r$, replace the lower fraction by $(p+kP)/(q+kQ)$ with

$$
k=\min\left(\left\lfloor\frac{n-q}{Q}\right\rfloor,
             \left\lfloor\frac{bq-ap-1}{aP-bQ}\right\rfloor\right).
$$

The first bound keeps the denominator within $n$, and the second keeps the fraction strictly below $r$. If the mediant is above $r$, use the corresponding upper update $(P+kp)/(Q+kq)$, exchanging the denominators and the two positive gaps $bq-ap$ and $aP-bQ$ in the expression for $k$. Each update has $k\ge1$ and preserves determinant one.

When the denominator bound sets $k$, the new pair has denominator sum greater than $n$. Otherwise the gap bound makes the updated gap at most the other gap. Hence the direction reverses at the next iteration if it exists, since equality of gaps would place $r$ at the mediant. Two alternating steps at least double the smaller denominator, so the loop takes $O(\log(n+1))$ iterations. At termination, every fraction strictly inside the bracketing interval has denominator at least $q+Q$. Indeed, its numerator-denominator vector is a positive integer combination of $(p,q)$ and $(P,Q)$ by determinant one. The final mediant is therefore in the same interval between crossing ratios as $r$. Set $a'=q+Q$ and $b'=p+P$. These positive sides are at most $2n$ and preserve the order of all chain sums, including ties.

## Compressing the pallet dimensions

For each dimension $D$, compute

$$
D'=\max\{ia'+jb' : i,j\ge0,\ i+j\le n,\ ia+jb\le D\},
$$

where $i$ and $j$ are integers. The preserved ordering ensures that $ia+jb\le D$ if and only if $ia'+jb'\le D'$ on the truncated domain. If $D'=0$ for either dimension, neither side of any positive-size tile can fit on that original axis. In that case return a unit-square pallet with a $2\times1$ tile and the same count, a valid NO instance. Otherwise $D'\le na'\le2n^2$.

The implementation uses binary search on $0\le M\le na'$ to find the largest attained threshold $M$. For a fixed integer $j\in[0,n]$, the lower and upper real bounds on $i$ for the threshold test are

$$
\ell(j)=\max\left(0,\frac{M-b'j}{a'}\right),
\qquad
u(j)=\min\left(n-j,\frac{D-bj}{a}\right).
$$

For each of the four choices of active lower and upper lines, intersect the interval $[0,n]$ with the inequalities enforcing their activity and $\ell\le u$. Each inequality is linear in $j$ and gives an integer interval bound by cross multiplication and division. On the resulting interval, the number of eligible integers $i$ at a given $j$ is $1+\lfloor u(j)\rfloor+\lfloor-\ell(j)\rfloor$. This count is nonnegative since $\ell(j)\le u(j)$. Two signed floor sums from [thin.py](thin.py) evaluate its aggregate. Tied line choices can count the same pair twice, which is harmless for the existence test.

Let $L$ be the total input bit length. All intermediate integers have $O(L)$ bits since their magnitudes are bounded by fixed powers of the largest input magnitude. Computing the ratio uses $O(L)$ Euclidean or accelerated Farey steps, and each dimension uses $O(L)$ binary-search iterations. Each threshold test makes a constant number of floor-sum calls, each of which takes $O(L)$ Euclidean steps. The complete transformation therefore uses $O(L^2)$ integer operations on $O(L)$-bit operands, or $O(L^4)$ bit operations with schoolbook multiplication and division.

## Consequence for hardness

Suppose a polynomial-time many-one reduction maps SAT formulas of length $s$ to instances with $n\le p(s)$ for a fixed polynomial $p$. Apply normalization and encode each of the five output integers in unary, separating them by a fixed delimiter. The resulting string has polynomial length in $s$. The unary pallet-loading language is sparse because for strings of length at most $m$ there are at most $m^5$ positive tuples. It is in NP by listing and checking the $n$ tile locations and orientations. Integer positions suffice because flooring positions preserves separation by integral side lengths. This would yield a sparse NP-complete language, which by Mahaney's theorem implies P = NP. The normalization does not give such an encoding in polynomial time when the binary count is superpolynomial. [Mahaney](https://doi.org/10.1016/0022-0000(82)90002-2)

Earlier work preserves all fitting sums and studies minimum-size representatives of full equivalence classes. This transformation only needs sums that can occur on a path through at most $n$ tiles. Its output is chosen by Farey bracketing and need not be a minimum-size representative. [Martins and Dell](https://doi.org/10.1016/j.ejor.2006.03.009) · [Lu and Cha](https://www.sciencedirect.com/science/article/pii/S0377221714001234)

## Reproduction

Run `python3 -m unittest -v test_normalization` from this directory. The tests compare both sides of the transformation with an independent exhaustive placement search on small pallets, check individual truncated-chain comparisons against direct enumeration, exercise a 1,025-bit count, and cover invalid inputs and the positive NO instance.
