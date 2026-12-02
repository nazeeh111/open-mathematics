# Interior ranks in growing transitive blocks

Use the hypotheses and critical point of [the chain growth theorem](chain-rays.md). For a chain i of size \(ka_i\), measure a vertex's rank from its source, with the first rank equal to one. If the rank divided by the chain size tends to \(\alpha\), associate the score
\[
 U_i(\alpha)=\sigma_i\exp((1-2\alpha)z_i^*),\qquad
 \sigma_i=r_i(e^{z_i^*}-1)/l_i .
\]
Here r and l are the Perron vectors in the chain growth theorem. For a quotient edge \(i\to j\), and endpoints whose relative ranks tend to \(\alpha,\beta\) in the open unit interval, the ratio of gained cycles to lost cycles tends to \(U_i(\alpha)/U_j(\beta)\). In particular distinct limiting scores determine the sign of the reversal.

## Splitting the endpoint variables

First choose rational interior ranks and take integer multiples k for which \(k a_i\alpha\) and \(k a_j\beta\) are integers. Split the variable at each endpoint into two variables, for the vertices before and after that endpoint. An unrestricted run in block i now has weight \(y_i=\exp(z_i^-+z_i^+)-1\). A run immediately after the selected source in its own block can use only its successors, with weight \(\exp(z_i^+)-1\). A final run immediately before the target in its own block uses only predecessors, with weight \(\exp(z_j^-)-1\). All interior runs have unrestricted weights. The product of exponential factors for unused vertices is common. A factor \(z_i^-z_j^-\) handles the single missing vertex in each lower part when extracting at the split direction.

To compute the numerator at the pole, write f and g for columns of permitted first and last run weights. For a forward path, f contains \(y_h\) on out-neighbors h of i and \(\exp(z_i^+)-1\) at i. The vector g contains \(y_h\) on in-neighbors of j and \(\exp(z_j^-)-1\) at j. All other entries vanish. Words with at least two runs have series \(f^T A(I-DA)^{-1}g\), with \(D=\operatorname{diag}(y_h)\). Single-run words contribute an entire function and hence zero to the pole numerator. The Perron vectors for DA are \(Dr,l^TD^{-1}\). Using \(ADr=r\), the numerator is proportional to
\[
   (f^Tr)(l^TD^{-1}g)
    =r_i e^{z_i^+}\,(l_j/y_j)e^{z_j^-}.
\]
Reversing the path endpoints exchanges i and j in this expression.

At the split critical point the lower and upper variables sum to the original critical coordinate and are in the proportions \(\alpha,1-\alpha\) (and \(\beta,1-\beta\) at j). Indeed the denominator depends on the two variables through their sum, so their logarithmic normal coordinates divide in these proportions as well. The strict-minimality and curvature arguments in the [unsplit proof](chain-rays.md) continue to apply. In logarithmic coordinates the Hessian of \(\log(\exp(z^-+z^+)-1)\) is a covariance matrix on nonempty two-color multisets. The support contains \((1,0),(2,0),(0,1),(0,2)\), so every nonconstant linear direction has strictly positive variance. The Perron derivative with respect to this log-weight is positive. Equality in the complex radius bound requires each split variable to be positive real. The pole is consequently strictly minimal, smooth, and nondegenerate. Applying the same smooth-point coefficient estimate and dividing the two numerators gives the claimed ratio.

For fixed rational fractions the same limit holds along all k: on each residue class of k modulo a common denominator, the rank and complementary capacities obtained by rounding differ from a multiple of the split integer direction by fixed integers. A fixed shift of the coefficient index multiplies both leading terms by the same critical-coordinate monomial (equivalently apply the smooth-point integral with the common monomial factor near the pole). There are only finitely many residue classes. Finally the [endpoint swap injection](transitive-substitution.md) makes the gain count weakly decrease and the loss count weakly increase as the source moves later or the target earlier. Bounding arbitrary convergent ranks on both sides by rational fractions and taking limits proves the formula by continuity. The positive leading loss count at rational comparison ranks ensures the ratio is defined for all sufficiently large k at the interior ranks considered here.

## Consequences for cycle-reducing edges

For a quotient edge \(i\to j\), the limiting fraction of its \(k^2a_i a_j\) individual reversals that decrease the total is the area of the region
\[
 \{(\alpha,\beta)\in[0,1]^2: U_i(\alpha)<U_j(\beta)\}.
\]
In log scores the equality set is a straight line and has area zero. To justify counting, use a rational grid inside the square. In each closed grid rectangle disjoint from the equality line and the boundary, its two extremal corner comparisons determine the same strict sign for all sufficiently large k, by monotonicity. The discarded strips have arbitrarily small area. Taking successively finer grids proves the limit.

Ordering all vertices by decreasing score at their actual relative rank makes all but \(o(k^2)\) nondecreasing arcs point forward: chain-internal arcs follow this order, and an incorrectly ordered cross-edge lies in one of the discarded regions for every sufficiently fine fixed grid. This does not decide edges whose scores approach equality. For a regular quotient on n vertices with equally sized chains, the score is the same strictly decreasing function of rank in every block. Exactly one half of the cross-edges decrease the total in the limit. Since internal edges never decrease it, the limiting fraction among *all* edges is \((n-1)/(2n)\).

For a concrete control take Q to be a directed triangle with three equal chains. Its critical coordinate is log 2. At ranks 3m/4 and m/4 the predicted ratio is 1/2. The [exact calculation](chain_ranks.py) uses inclusion-exclusion to count ordered disjoint increasing runs with one pinned endpoint. It checks all ranks at block sizes one through three against direct cycle recounts, and obtains 0.487567903 and 0.493676822 at sizes 64 and 128. [Transcript](chain-ranks.txt)
