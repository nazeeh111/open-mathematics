# An exact separation oracle for the finite-horizon ratio

Fix $1\le k\le n$, with $n$ measured as an integer horizon. The value can be enclosed to additive accuracy $2^{-b}$ using a number of bit operations polynomial in $n$ and $b$. Thus a search for either strict adjacent sign at a specified pair with nonzero gap $\Delta$ has bit complexity polynomial in $n$ and $\log(2+1/|\Delta|)$. The argument gives no lower bound on the gap as $n$ varies.

## Exact separation in polynomial dimension

After at most $n-k$ rejections take all remaining draws. This modification can only improve an online policy's layer coverage: if the boundary is reached, all remaining observations fit. Equivalently, forcing selections from that boundary onward can be done on every sample path, augmenting its set of selections. Use the [word-flow coordinates](../ordered-cuts/rectangle.md) $u_{a,b}$, the probability that selection $a$ precedes rejection $b$, for $1\le a\le k,1\le b\le m=n-k$. Their feasible set is exactly the rectangular order polytope: entries lie in $[0,1]$, weakly decreasing down columns and increasing across rows. A common uniform random variable compared with the entries samples a word with those marginals.

At the vertex after $a$ selections and $b$ rejections, the outgoing selection and rejection masses are
$$
 S_{a,b}=u_{a+1,b+1}-u_{a+1,b},\qquad
 Z_{a,b}=u_{a,b+1}-u_{a+1,b+1}.
$$
Use $u_{i,0}=0$, $u_{i,m+1}=1$ for actual selection ranks, and $u_{0,j}=1$, $u_{k+1,j}=0$ for actual rejection ranks. Set $S_{k,b}=0$, $Z_{a,m}=0$. For example, selection $a+1$ at $b$ previous rejections is counted by subtracting its two cumulative probabilities. Rejections obey the analogous formula. Conditional on a visit with $S+Z>0$, implement the quantile cutoff $S/(S+Z)$. Induction on the draw index reproduces the prescribed edge masses.

For $q\in[0,1]$ define
$$
 A_u(q)=\sum_{a,b}\min(S_{a,b},q(S_{a,b}+Z_{a,b})),\qquad
 B(q)=\mathbb E\min(k,\operatorname{Bin}(n,q)).
$$
By the [full quantile characterization](../characterization.md), the optimum of $r$ subject to $A_u(q)\ge rB(q)$ at every $q$ equals the original infimum. At fixed $q$ each summand is a minimum of two affine functions of $u$. Consequently the feasible set in $(u,r)$ is convex.

For a rational candidate, check the finite order inequalities and $-1\le r\le1$ first. For $r\le0$ every feasible matrix passes. Otherwise sort the positive-visit cutoffs. Between consecutive cutoffs $A_u$ is a single affine function $L$. Check $L-rB$ on the closed interval. There are at most $(k+1)(m+1)+1$ intervals, each with rational endpoints; $L-rB$ is a rational polynomial of degree at most $n$. A negative value has a rational witness, including when the failure occurs arbitrarily close to zero. For a violating $q$, freeze the branch attaining each minimum at the query matrix. The **sum of those affine branches** at any other matrix dominates its actual coverage. Requiring that sum to be at least $rB(q)$ gives a valid rational linear separator strictly excluding the query. This sign of the separation is essential.

For bit complexity one may use any polynomial-bit-time univariate real-root isolation algorithm, testing rational points between successive roots and the interval endpoints. Polynomials identically zero pass. Clearing denominators uses polynomially many bits: the edge masses are affine in rational inputs, the cutoffs are their quotients, and monomial coefficients of $B$ have $O(n+\log n)$ bits by binomial expansion. The affine slope and intercept are sums of at most $O(n^2)$ terms. Roots and the two rational endpoints can be separated together by isolating the square-free part of their product polynomial. Rational samples in the resulting sign intervals have polynomial bit length. [Sagraloff and Mehlhorn, *Computing real roots of real polynomials*](https://arxiv.org/abs/1308.4088)

For completeness, apply the rational ellipsoid feasibility algorithm in $d=km+1$ dimensions with exact separators. It either finds a feasible point or excludes a Euclidean ball of a specified radius in the trial body in time polynomial in the dimension, oracle bit cost, and the log ratio of outer to trial radii. Here the capped hypograph is inside a ball of radius $2(d+1)$ and contains a ball of radius $1/(4n)$ centered at $u_{a,b}=(k-a+b)/n$, $r=-1/2$, for $n>k$. At this point every adjacent order gap is $1/n$, every coordinate is at least $1/n$ from its nearer endpoint or further, and negative $r$ costs no coverage. An optimizer exists by compactness. For $0<\eta<1$, mix weight $\eta/2$ of the inner ball with that optimizer. The resulting ball has radius $\eta/(8n)$ and all its points have objective at least $\operatorname{val}(k,n)-\eta$. Thus a feasibility query with the added constraint $r\ge t$ either exhibits $v\ge t$ or certifies $v<t+\eta$ when the trial ball is excluded. Bisection with $\eta$ a fixed small fraction of the target accuracy yields the stated complexity (interval widths contract by one half plus at most $\eta$). The boundary $k=n$ has value one. This argument uses a standard bit-model ellipsoid algorithm; the supplied code implements the exact policy test. [Grötschel, Lovász and Schrijver, *Geometric Algorithms and Combinatorial Optimization*, Chapters 3–4](https://www.zib.de/userpage/groetschel/pubnew/paper/groetschellovaszschrijver1988.pdf)

## Short rational certificates for strict signs

There is also a direct reason near-optimal policies need few bits. Take any optimal cutoff policy and round every conditional cutoff **up** on a dyadic grid of spacing $h$. Couple both policies with the same uniform quantiles. Before their first different decision, the conditional chance of disagreement at a step is at most $h$. Thus at step $i$ the pasts have already diverged with probability at most $(i-1)h$. On the common past rounding up can only increase coverage of the current layer. On divergent pasts the old policy's contribution is at most $q$ conditionally, since the current quantile is fresh. Hence the rounded policy's coverage is at least
$$
 A(q)-\tbinom n2 hq .
$$
Since $B(q)\ge q$, its guarantee is at least $v-\binom n2 h$, simultaneously down to $q=0$. This gives $nk$ dyadic cutoffs with $O(b+\log n)$ bits each at accuracy $2^{-b}$. Unoccupied states may use arbitrary original cutoffs; agreement up to first disagreement only invokes occupied states.

For the opposite bound, round the maximizing root-one array of the [unrestricted beta program](../extremal/beta-potentials/README.md) to the nearest dyadic grid, retaining its fixed root. All its coordinates start in $[0,1]$. Each affine row has the form $V_{j,s}-(1-p)V_{j,s-1}-pV_{j-1,s}$, or is the mean row. Its change is bounded in absolute value by $2(k+1)h$, including a forced coordinate $j\mu$. The pointwise minimum and its beta average therefore change by at most $2(k+1)h$; the reciprocal objective adds a factor $n$. The unrestricted representation permits the rounded array regardless of the signs of its new row increments. Its exact rational objective $F$ gives $v\le1/F$ whenever $F>0$. Since $1/v\ge1$, choosing $2n(k+1)h\le 2^{-b-2}$ gives an upper error at most $2^{-b}$ for $b\ge1$. Rational interval beta integrals reduce to binomial sums at the rational line intersections. Together the policy and array give polynomial-length, independently checkable rational witnesses for whichever adjacent value is strictly larger.

## An exact test for equality as well

With real variables the comparison has a polynomial-size **existential** description even for equality. For a lower witness at a trial $0\le r\le1$, introduce the visiting probabilities and cutoffs of a policy and impose their polynomial flow equations. Guess the order of its $nk$ cutoffs, including zero-visit cutoffs if convenient. This uses a permutation of polynomial length, or equivalently a permutation matrix of Boolean real variables with unit row and column sums. On each consecutive interval $[l,h]$ let $H=L-rB$ with the selected affine coverage piece. The convexity of $H$ follows from concavity of $B$. Its nonnegativity on that interval is equivalent to the existence of $w\in[l,h]$ with
$$
 H(w)\ge0,\qquad H'(w)(l-w)\ge0,\qquad H'(w)(h-w)\ge0.
$$
These are the two endpoint tests for a minimizer of a differentiable convex function. Repeated endpoints and constant polynomials are allowed.

For an upper witness choose the [attained compact adversary](../compact.md) with at most $k(n-1)+2$ sorted body locations, probabilities, and escaped mean $c$. The finite Bellman recurrence uses polynomially many maxima, each expressible by $z\ge x,y$ and $(z-x)(z-y)=0$. The prophet reward is $nc+\sum_i (a_i-a_{i-1})B(\sum_{j\ge i}p_j)$ for locations $a_i$ with $a_0=0$. It is positive under mean-one normalization. All operations, including binomial powers, have polynomial-size arithmetic circuits, which can be expanded by adding one variable per gate. Enforcing both witness inequalities at the same $r$ pins down the exact value by weak duality and attainment. Doing this twice and comparing the two $r$ variables gives existential real feasibility tests for each of the three signs and their complements. This fixes the finite pair in advance; the horizon remains unbounded in the conjecture.

## Replay

Run `python3 coverage.py` for exact tangency, interior violation and near-zero violation tests. A policy file may be supplied with integer fields `n,k`, a rational `ratio`, and `cutoffs` in chronological order with columns for one through $k$ remaining slots. Give rational data as integers or fraction strings. The verifier prints a violating layer together with its coverage and benchmark on failure.

The [archive replay](archive-replay.py) uses the exact coverage test for capacities two through thirteen from 17 to 18 draws. The [Lean 4 project](lean/README.md) verifies the supporting-tangent endpoint certificate and finite rounding-error sum. The flow model, polynomial bit complexity and full conjecture have no end-to-end Lean proof here.
