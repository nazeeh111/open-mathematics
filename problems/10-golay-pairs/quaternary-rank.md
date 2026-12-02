# Short modular dependencies of orthogonal quaternary columns

Let the entries of a matrix be fourth roots of unity and its (nonempty) columns be pairwise orthogonal over the complex numbers. For an odd prime $p$ and a choice $i\mapsto\lambda\in\mathbb F_p$ with $\lambda^2=-1$, a nonzero modular column dependency supported on at most five columns forces **$p=5$** and support size **four or five**. Both sizes occur among such matrices. Consequently any binary Golay filter at an odd prime other than five has **at least six occupied terms**, independently of its degree. The known four-term descent still applies at five. These necessary conditions leave the unrestricted length problem open.

## The finite rank calculation

Restrict to the $t$ occupied columns. A nonzero complex $t$-row minor $D$ exists by orthogonality. Hadamard's inequality bounds $|D|^2\le t^t$. The entries are all one modulo $1+i$. Subtracting the first column from each other column proves $(1+i)^{t-1}\mid D$. The reduction at $i=\lambda$ sends $D$ to zero, so $p\mid D\bar D$. The odd prime therefore satisfies $p\le\lfloor t^t/2^{t-1}\rfloor$. A single nonzero column cannot support a dependency.

For fixed $p$ reduce the nonzero dependency coefficients modulo fourth-root changes of phase on individual columns, permutation of columns and multiplication by a common nonzero field scalar. The quotient $\mathbb F_p^*/\{1,-1,\lambda,-\lambda\}$ is cyclic of size $q=(p-1)/4$. The coefficient classes are multisets of $t$ points on this cycle up to translation. Begin at one occupied point, record the nonnegative successive gaps in increasing cyclic order, and keep the lexicographically least rotation. Its last gap is positive: if there are zero gaps the least sequence begins at the start of a longest run of zeros, and otherwise all gaps are positive. This convention includes repeated points, even if they all coincide. Equivalently, by Burnside's lemma the number of classes is
$$
\frac1q\sum_{e\mid\gcd(q,t)}\varphi(e)\binom{q/e+t/e-1}{t/e}.
$$
A rotation of order $e$ fixes exactly the multisets with multiplicities constant on its cycles.

Normalize each matrix row by its first entry. For a proposed coefficient tuple, enumerate all $4^{t-1}$ normalized rows or use the equivalent two partial sums in [the verifier](quaternary_rank.py). Keep the rows satisfying the modular dependency. At least $t$ distinct directions must remain if the complex Gram is nonsingular. For each pair of columns the total of the fourth-root quotients in the rows is zero. Occurrences of a phase must therefore balance those of its negative. Repeatedly delete a row for which some pair has no remaining row with the opposite phase. The set only shrinks and no row of the assumed matrix is lost.

For each remaining row form its integer moment vector, a leading one followed by real and imaginary parts of its pairwise column quotients. Orthogonality requires $(1,0,\ldots,0)$ to lie in their rational span: the weights are the row multiplicities divided by the number of rows. The verifier uses fraction-free elimination and checks this exact target. The table sums over every split prime within the minor bound.

| Support | Prime bound | Coefficient classes | Classes left by the span test |
| ---: | ---: | ---: | --- |
| 2 | 2 | 0 | none |
| 3 | 6 | 1 | none |
| 4 | 32 | 46 | all ones at 5 |
| 5 | 195 | 220,361 | all ones at 5 |

For five columns take the 30 distinct permutations of $(1,1,-1,i,i)$ as rows. Every row sums to $1+2i$, which reduces to zero at $i=2$ modulo five. All diagonal Gram entries are 30. Permutation invariance makes every off-diagonal entry the same real number, and the squared norm of every row sum is five. Thus every off-diagonal entry vanishes. For four columns use the four permutations of $(1,1,1,i)$ and the six permutations of $(1,1,-1,-1)$. Their row sums reduce to zero and their mean squared row sum is four. The same Gram argument applies.

## An independent proof by short Gaussian lifts

For every common scalar $a\ne0$ choose Gaussian integers $h_j$ reducing to $aw_j$. If $\sum_j (\Re h_j+\Im h_j)$ is odd, then
$$
\sum_j |h_j|^2\ \ge\ p.
$$
Indeed each matrix row gives a Gaussian sum of the $h_j$ weighted by units. This sum belongs to the kernel of the reduction at $\lambda$, and its parity modulo $1+i$ is odd. It is nonzero and its squared norm is a positive multiple of $p$. Averaging over rows gives the displayed left side by orthogonality. Equality forces every row sum to have squared norm exactly $p$.

The [independent verifier](quaternary_lifts.py) enumerates coefficients by integer representatives of their phase orbits and directly compares every rescaling that sends a coordinate to one. For each field residue it separately computes the minimum even- and odd-parity lift costs, truncating at $p$. The square $|\Re h|,|\Im h|\le\lfloor\sqrt p\rfloor$ includes every lift of cost below $p$. Dynamic programming maintains the cheapest even and odd sums as the coordinates are added. One scalar with odd cost below $p$ excludes the whole class. On its own this test gives precisely the four rows of the table above. Both checks use Python integer arithmetic and require no solver. At the first unsettled length, $164=4\cdot41$, the same short-lift test excludes **all 504** six-term coefficient classes modulo 41. Thus both modular factors at any length divisible by 41 require at least seven occupied terms. [Six-term receipt](certificates/41-six-term-lifts.json). Run `python3 quaternary_lifts.py 6 --prime 41` to reproduce it.

## From a Golay filter to orthogonal columns

Suppose binary row polynomials $A,B$ of length $n$ are aperiodically complementary and $AW^*=\lambda BW$ in $\mathbb F_p[z]$, where $d=\deg W$, $W^*=z^dW(z^{-1})$. Denote the support of $W$ by $I$. For each position $0\le k<n$ extend the two words over the finitely many blocks touched by the shifts $k-r$ with $0\le r\le d$. In block $b$ use the same independently chosen sign $\epsilon_b$ on both rows, writing $\tilde X_{bn+u}=\epsilon_b X_u$ for $0\le u<n$. Use every sign assignment as a separate set of rows. Multiplication by the common signed block polynomial (with an index translation if necessary) preserves the filter equation. Consequently the columns
$$
C_{k,j}=\tilde A_{k-d+j}-i\tilde B_{k-j},\qquad j\in I,
$$
satisfy the modular dependency with coefficient vector $W$ for every assignment. Division of the matrix by $1+i$ gives fourth roots of unity and preserves the dependency at the odd split prime.

For fixed $r,s$ the uniform mean over block signs satisfies
$$
\sum_{k=0}^{n-1}\mathbb E[\tilde X_{k-r}\tilde Y_{k-s}]
=\sum_{u=0}^{n-1} X_uY_{u+r-s}
$$
with $Y$ zero-padded on the right. Products from distinct blocks average to zero. When the blocks coincide, the residue $u$ of $k-r$ occurs exactly once and the other index has residue $u+r-s$. The real part of the averaged Gram entry for $j,l$ is therefore the sum of the two ordinary autocorrelations at $j-l$ (ordinary autocorrelation is even). The two mixed terms in its imaginary part have the same cross-correlation lag $j+l-d$ and cancel. The resulting Gram is $2nI$ before division by $1+i$ and multiplication by the number of assignments. The argument includes shifts exceeding $n$.

## Reproduction

Run each verifier from this folder for widths 2 through 5. The [receipt](certificates/quaternary-rank.json) lists the number of coefficient classes, the elimination counts, and surviving tuples separately for each prime. The two verifiers independently reproduce the class counts and surviving tuples. For example:

~~~sh
python3 quaternary_rank.py 5
python3 quaternary_lifts.py 5
~~~

The arbitrary-degree quaternary argument uses the signed row identities above. The finite coefficient enumeration and Gaussian lift search are external to Lean. Lean verifies the ordinary shift identities, the normalized fourth-root entries, and the actual diagonal Gram matrix under finite common block assignments. [Shift Gram identities](lean/QuaternaryShiftGram.lean) · [Signed-block construction](lean/QuaternaryBlockSigns.lean) · [Five-column witness](lean/QuaternaryFiveExample.lean)

## Equality at five occupied terms

At $p=5$ every nonzero field coefficient has a unique lift to a Gaussian unit. Write $H$ for the resulting five-term filter, with the same support as $W$, and choose the Gaussian prime $\pi$ above five that vanishes under the selected reduction. Then
$$
V=(AH^*-iBH)/\pi
$$
has Gaussian integer coefficients. In each residue class of the exponents modulo $n$, **exactly one coefficient of $\Re V$ is a sign** and all others are zero. The same assertion holds for $\Im V$ independently. In particular each coordinate row has exactly $n$ nonzero entries.

Indeed the five lifted coefficients have squared norm sum five and odd parity. The short-lift inequality is an equality for the full signed-block matrix divided by $1+i$. Each row sum before division by $1+i$ consequently has squared norm ten. At output phase $k$, dividing this sum by $\pi$ gives $\sum_b\epsilon_b V_{k-bn}$. Its squared norm is two for **every** choice of common block signs. Its two integer coordinates must each be a sign. Averaging the square of either coordinate separately over the signs shows that the sum of the squared integer coefficients of that coordinate in the residue class equals one. This proves the assertion even for $d\ge n$.

Five terms occur for a binary Golay pair at length ten. At $i\mapsto2$, take $W=1+z^3-z^5+z^6+2z^9$. The sign rows in [the direct check](five_tap_example.py) give combined autocorrelations $(20,0,0,0,0,0,0,0,0,0)$. The verifier checks all output coefficients and both support statements using integer arithmetic. This filter has a reciprocal factor of degree five, leaving the known quartic. Whether an outside-family pair exists remains open.
