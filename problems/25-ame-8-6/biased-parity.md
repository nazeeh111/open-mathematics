# Which product involutions can stabilize an AME(8,6)?

Suppose a non-scalar product of eight local Hermitian involutions has a putative AME(8,6) state as an eigenvector. **At least five local factors must have three-dimensional positive and negative eigenspaces.** This is a necessary condition for unrestricted complex states.

Write $U_i$ for the factors and $b_i=\operatorname{Tr}(U_i)/6$. Measure them in the state and denote their outcomes by $Y_i\in\{1,-1\}$. Four-uniformity means that any four outcomes are independent, with means $b_i$. The eigenvector hypothesis says $\prod_iY_i=\epsilon$ almost surely. For every four-set $S$ this gives
$$
\prod_{i\in S}b_i=\epsilon\prod_{i\notin S}b_i .
$$
If there are one to four zero biases, placing them all on one side gives a contradiction. If no bias vanishes, the absolute product on each four-set is the same (its square is the absolute product on all eight sites). Comparing sets differing by one site shows that all $|b_i|$ agree. Flip local signs to make the biases positive. The eigensign must now be positive as well. The scalar case has all biases one. In the other cases each minority outcome has the same probability $p\in\{1/6,1/3\}$.

Let $X$ count minority outcomes. It is always even. Its first four factorial moments equal those of a binomial random variable with parameters $8,p$, by four-wise independence. The polynomial
$$
L(x)=x(x-2)(x-4)(x-6)
=(x)_4-6(x)_3+15(x)_2-15x
$$
uses falling factorials. It is nonnegative on the five possible even counts, but its expectation is $-127/27$ at $p=1/6$ and $-16/27$ at $p=1/3$. This contradiction proves the assertion. [Lean check of the moment argument](lean/ParityMoment.lean).

The five-site threshold is sharp for the classical measurement constraints. With at least five balanced factors, start with independent uniform six-symbol labels and condition their parity to equal a prescribed sign. The complement of any four sites still contains a fair sign, so conditioning leaves that four-site distribution unchanged. Constructing a coherent pure state with all the required off-diagonal identities is a further requirement.

## Quantitative version for a common minority rank

If $m$ of the factors have minority probability $p$ and the others are scalar, the probability of odd minority count is bounded by a small exact linear program. Let $q_k$ be the probability of count $k$. It obeys $q_k\ge0$ and
$$
\sum_{k=0}^m \binom{k}{j}q_k=\binom mjp^j\qquad(0\le j\le\min(4,m)).
$$
Optimize $\sum_{k\text{ odd}}q_k$. A vertex has at most $1+\min(4,m)$ nonzero entries. The corresponding square submatrices on distinct counts are invertible by polynomial interpolation (a smaller support can be extended with zeros). The [exact rational verifier](parity_probability.py) enumerates them. These bounds are attainable as **classical sign distributions** by uniformly permuting the positions conditional on the count; the factorial moments give the required joint moments by exchangeability.

For $p=1/3$ the odd-count intervals are as follows. In particular **both parity classes carry at least $1/81$ probability** for every $1\le m\le8$.

| $m$ | Minimum | Maximum |
|---:|---:|---:|
|1|1/3|1/3|
|2|4/9|4/9|
|3|13/27|13/27|
|4|40/81|40/81|
|5|35/81|17/27|
|6|4/27|76/81|
|7|7/81|79/81|
|8|16/405|80/81|

## Invertible local changes of a symmetry

The symmetry obstruction survives invertible local filtering when the input has a product of biased involutions as a symmetry. Indeed if the filtered state $\psi$ were AME, it would be stabilized up to sign by the product $T=\bigotimes_i T_i$ of the locally conjugated involutions. Write $T_i=V_i e^{H_i}$ by polar decomposition. Each Hermitian $H_i$ has trace zero because $|\det T_i|=1$. Set $H=\sum_i H_i^{(i)}$ with each term acting on its indicated site. The function $f(t)=\|e^{tH}\psi\|^2$ satisfies $f(0)=f(1)=1$ and $f'(0)=0$ by one-site uniformity. Since $f''(t)=4\|H e^{tH}\psi\|^2\ge0$, it follows that $H\psi=0$. Two-site uniformity now gives $0=\|H\psi\|^2=\sum_i\operatorname{Tr}(H_i^2)/6$, so each $T_i$ was unitary. A unitary involution is Hermitian and has the original eigenvalue multiplicities. The preceding obstruction applies.

## At most two independent diagonal sign constraints

In **any** product basis, the support of an AME(8,6) satisfies at most two independent additive binary parity checks of the form $\sum_i f_i(x_i)=\text{constant}$, with arbitrary functions $f_i$ of the six local labels. Independence is modulo constant functions on each site. Equivalently, after encoding each site's six symbols by $0,e_1,\ldots,e_5\in\mathbb F_2^5$, the affine span of the support in $\mathbb F_2^{40}$ has dimension at least 38.

Indeed the sign symmetries form a binary linear space $V$ modulo the scalar local signs. Map each symmetry to the eight bits indicating the signs of its local determinants. This is linear because determinants multiply; changing a local sign representative leaves the determinant unchanged in even dimension. Every nontrivial element has at least five balanced factors by the involution theorem. Each such factor has three negative eigenvalues and thus determinant $-1$. So the map is injective and its image is a binary linear code of minimum distance at least five.

If the image contained a three-dimensional subcode, its seven nonzero words would have total weight at least 35. At each of the eight coordinates at most four of these seven words can have a one, giving total weight at most 32, a contradiction. When the image has dimension two, the three nonzero words must have respective weights $5,5,6$: their total is even, at least 15 and at most 16, and no individual weight is below five. All eight coordinate maps are nonzero in that case.

The rank-two bound is attained at the level of classical four-site marginals. Use a balanced local sign at each of the eight sites. On three sites let its exponent in a check be the first message bit, on three the second bit, and on two their sum. The three nonzero parity checks have weights $5,5,6$. Conditioning the uniform six-symbol distribution on the two generating checks taking value zero in additive notation leaves every four-site distribution uniform: on any four complementary sites the two-bit syndrome map is surjective, since each nonzero check acts there on at least one fair sign. This example certifies compatibility of the diagonal data only.
