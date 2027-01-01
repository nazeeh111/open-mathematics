# What Lean proves

The project pins Lean 4.33.1, [mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) and all dependency revisions. These modules declare no additional axiom or proof placeholder.

## Independent replay

From the unpacked project on a machine with Git, Python 3.10 or newer and a Lean toolchain manager, run

~~~sh
cd formal
lake exe cache get
python3 -B replay.py --keep-build ../lean-checked
~~~

Lake obtains the manifest's packages and the standard mathlib cache. Do not update the manifest. The replay uses the Lean binary selected by the local toolchain file and checks the version and every package's Git revision. It runs Lean serially with warnings as errors and builds every project module into a fresh output directory. Use a new directory name for each run, or omit the last two arguments for an automatically cleaned temporary build. With an existing matching package tree, use

~~~sh
python3 -B replay.py --packages /path/to/.lake/packages --keep-build ../fresh-checked
~~~

The supplied [Mac replay log](../evidence/lean.txt) was produced by the second route with pre-existing pinned dependencies. It records the compiler, nine dependency revisions, source SHA-256 hashes, axiom reports and a negative control. This checks project modules against an existing mathlib build. It does not rebuild the compiler or each mathlib dependency from first principles. A normal Lake build is also configured. The replay script is the tested verification path.

The 118 exported reports mention only propositional extensionality, classical choice and quotient soundness. The script checks report names as well as their axiom lists. A deliberately invalid theorem sent through standard input tries to reuse the normalization $1/72$ as $1/73$. Acceptance requires a type mismatch mentioning both numbers. No false theorem is stored in a Lean source module.

## Read the statements first

[FinalCheck.lean](FinalCheck.lean) gives four public statements in ordinary coordinates. Start with the imports [TrapCheck.lean](TrapCheck.lean) and [Acceptance.lean](Acceptance.lean) to see the concrete laws.

| Declaration | What is established |
| --- | --- |
| `FinalCheck.hit_probability` | The event that both extra points belong to the symmetric hull has probability $1/(3^d d!)$ in positive dimension. |
| `FinalCheck.hit_correlation` | Joint probability divided by the product of the two probabilities equals the exponential of minus twice the normalized entropy gap on the intersection with the cube. |
| `FinalCheck.amplification_statement` | Existence of a sublinear upper bound on all log trapping ratios is equivalent to the sharp geometric sign in every positive dimension. Both are propositions inside the equivalence. |
| `FinalCheck.violation_amplifies` | A strictly negative gap for one body gives a trap with an exponentially growing ratio in each multiple dimension. The initial negative gap is a hypothesis. |
| `TrapCheck.integral_statement` | The second moment identity and integrability for arbitrary finite measures with all mixed coordinate moments absolutely integrable. |
| `TrapCheck.comparison_statement` and `equality_statement` | The body statement and the trapping statement in the same dimension imply one another. The conjectured equality classification has the same equivalence. |
| `TrapCheck.parallelepiped_statement` | Every invertible linear image of the centered unit cube has gap zero, with no conjecture assumed. |
| `Acceptance.conditioning_statement` and `all_points_statement` | The conditional distribution of the ordered first $d$ points is the prescribed law for every measurable event. On the conditioning event trapping the first $d$ in a symmetric convex body is equivalent to trapping all $d+2$. |
| `Acceptance.powers_statement` | The entropy inequality follows from a sublinear bound along actual powers of a density with mass, integrability and centering hypotheses. |

### Definitions and edge cases

* A point is a tuple indexed by `Fin d`. `Q` has sides $[-1/2,1/2]$ and `U` is Lebesgue measure restricted to it. Its mass is one. The ordered sample matrix has the points as **columns**. The tilted law is defined using a density relative to the product measure. Its normalization and the first two moments of the cube coordinates are proved.
* `body` means compact, convex, invariant under negation, with nonempty interior. In the implementation positive volume replaces nonempty interior by a proved equivalence. Such a body intersects the cube in positive volume. Smaller-dimensional traps are outside this class. `null_trap` treats measure-zero events in positive dimension.
* The entropy gap in `TrapCheck.gap` uses an indicator density, actual Lebesgue integration of $f\log f$, the conditional probability and its centered covariance matrix. A symmetric trap need not lie inside the cube. For bodies the covariance determinant is positive, so the totalized real logarithm is used on its intended domain.
* The extra witnesses in `Acceptance.hull` are signed linear combinations with sum of absolute coefficients at most one. This is the symmetric hull. The event is measurable and has positive probability. The closed form uses mathlib's volume of a real $\ell_1$ ball. The three-dimensional test gives $1/162$.
* `Slicing.Trap.flat` reshapes $k$ blocks using a finite index equivalence and preserves the reference measure. `Body.cart_ratio` treats **one** determinant in $dk$ dimensions. `Body.powers_subsequence` permits the log bound to hold on an unbounded subsequence of powers of a fixed input. The padding argument for arbitrary unbounded dimensions in the article is on paper.
* The abstract operations in `Amplify` also work for general observables and totalized integrals. Those identities alone do not guarantee a nonsingular probability distribution. `Acceptance.powers_statement` specializes to real densities with explicit assumptions. The moment is raw and the coordinate means are zero. Positive definiteness follows mathematically from absolute continuity in this specialization. Positive definiteness for the uniform body is separately checked in Lean.
* `Endpoint.cap_sign` checks the conflicting signs of the two second variations after the integral and differentiation identities have been supplied as equations. `support_variance` checks the moment rearrangement. This module is the Shannon specialization for variance.
* [Profile.lean](Profile.lean) treats the cutoff for an arbitrary positive moment order and Rényi order greater than one. Its theorem `barrier` proves the strict differential inequality on the positive half-line from the radius-ratio differential equations, positivity, the slope bound and eventual positivity on an unbounded set. The symbols `c` and `r` in the theorem represent the functions $H/d$ and $dP/H$ in the article. The term $(2-\beta)Y$ is essential at moment orders other than two. The declarations `ratio_identity` and `derivative_sign` verify the corrected expression for the logarithmic derivative and its lower bound after clearing denominators. The integral identities, differential inputs, endpoint asymptotics, compactness, integrating factor and full radial theorem are proved on paper.

* [Surplus.lean](Surplus.lean) checks the central scalar inequalities for projections of cubes. The theorem `positive_curvature` excludes the interval $0\le t\le2/5$ given the chord identities and variance estimate. The theorem `dimension_bound` deduces $d<24j$ for the residual dimension $d$ and surplus $j$ given the count and compressed trace bounds. The geometric extraction of these hypotheses and the strict quotient estimate use the paper.

* [Mixture.lean](Mixture.lean) proves the integral of the exponential times the positive part of the interval width, including the change of endpoint at $z=1$. The theorem `preserves_mass` divides by a proved positive normalizer. The theorem `averaged` integrates the actual polynomial coefficient in the manuscript. The real number `m` in this declaration stands for the squared Frobenius norm of the information covariance matrix, distinct from the mean potential in the paper. The strict inequality in `strict_gain` uses $v>0$ and $m\le5.49v$ as explicit hypotheses. The external variance theorem, log-concavity of the lifted densities, uniform remainder estimate and final transfer in dimension $d+1$ use the written proofs.

* [Tilt.lean](Tilt.lean) treats an arbitrary Borel probability measure on the real line, including measures with atoms. The theorem `comparison` compares two differently weighted expectations. The derivative in `slope` differentiates the actual integral and the proof uses domination on the positive half-line. The theorem `gain_sum` gives the centered exponential integral inequality of Section 22 for a finite collection of nonnegative nondecreasing, integrable functions on that line and **positive** individual and total rates. It uses the pointwise order between scaled increments, explicit nonnegative coefficients and their sum identity. A function on a half-line can be extended constantly to the left. On $[0,A)$ one may send the axis modulus $S$ to $S/(A-S)$, take its probability law and extend the transformed profiles constantly to negative arguments. Apply the positive-rate theorem at $p=1+r$ and use monotonicity for smaller orders. The rate zero case, the reduction from widths and the remaining geometric inequalities use the written argument.

* [Quantile.lean](Quantile.lean) checks the deterministic inequalities used in the [short paper](../same-dimension.pdf#page=10) and Section 27 of the full study. `finite_displacement` takes two differentiable quantile maps with positive derivatives on the open unit interval. At their midpoint it assumes a differentiable function with values in $[0,1]$, a nonnegative derivative $g$ and the geometric mean bound $r\le g\sqrt{Q'R'}$, where $r>0$. If both quantile derivatives are at most $M$ on $[a,b]$, it bounds the squared change of their difference between those two probabilities by $8M^2(1-r)(b-a)/r$. It uses a completed square, equivalent to the integration argument on paper. `endpoint_log_bound` integrates $(x+t)F'(x)\le cF(x)$ with $F$ and $x+t$ positive, after the error has been absorbed. `surviving_coefficient` checks a polynomial identity. The probabilistic inputs, passage to quantile velocity, gamma law, comparison across scales, asymptotic expansions and entropy theorem are on paper.

* [Flat.lean](Flat.lean) proves a fact used in Section 6 of the entropy paper. Suppose an even convex function on an entire finite-dimensional real normed space has bounded increases of its mean between concentric dilates of ratio two. Integration uses a finite measure whose dilated support meets every point. `sees_of_ball` checks this support condition given positive mass on open sets meeting a ball about zero. `bounded_increments` proves constancy. In the application use the uniform law on a sufficiently large copy of the limiting body as reference, so the estimates apply at every scale $t\ge1$. In `constant_profiles` the function is the integral of even convex profiles over another measure. For each fixed center the profiles agree almost everywhere in the parameter with their values at zero. The exceptional set may depend on that center. This suffices to identify the one-dimensional laws.

* [Ray.lean](Ray.lean) proves `matched_moment` for arbitrary measures with the displayed integrability assumptions. With $R$ the boundary radius of the covariance-matched body on the chosen ray, $c$ its uniform density, and $r$ the running radius, take $w=(r/R)^2$, $u=f/c$ and measure $c r^{d-1}dr$. Ordering across the boundary and a zero integral of $w(u-\mathbf1_{w\le1})$ give an upper bound on the integral of the positive excess by $2\int u|\log u|$. The paper proves the matched moment and performs polar integration. At density zero the cost is zero.

### From second moments to a determinant

[Flag.lean](Flag.lean) takes a positive definite real matrix $A$ and sequences of cumulative energies $p,q$ starting at the same value. It verifies summation by parts and the exact [deficit identity](../cells.pdf#page=3) using the eigenvalue expressions for the trace and determinant. In the notation of the paper the matrix is $12D\operatorname{Cov}(X)D$. The formal statement takes the trace and dimension identities as hypotheses. If $p$ stays below $q$ and the weights decrease to zero, it proves $\det A\le1$. At determinant one, every cumulative inequality with strictly decreasing weights must be sharp. Constructing the geometric flag, comparing projections and proving the cited moment premise are separate analytic steps.

[Variation.lean](Variation.lean) differentiates the normalized log score for the real profile $a+t(f+rt)/(1+rt)$ and rules out a common local maximum for a finite list of such profiles when the weighted mean of $f$ is below $2d/(d+1)$. It does not assume that $d$ is an integer, only that $d>1$. The proof includes the stationary case $df=ra$. In the application the profile comes from facet endpoint symmetry, and the mean bound comes from counting circuits. Both inputs are proved in [Section 3](../cells.pdf#page=4) on paper.

### Scope limits

The project proves no universal sign in the open case and no converse equality classification in arbitrary dimension. The unconditional result for all bodies on the line uses the fact that they are intervals. The containment estimate in `TrapScale` gives forward continuity. The general entropy comparisons, random matrix limits, section asymptotics, capacity, group theorem and transport stability are analytic arguments in the manuscript. Neither numerical output nor an axiom report turns those arguments into Lean proofs.
