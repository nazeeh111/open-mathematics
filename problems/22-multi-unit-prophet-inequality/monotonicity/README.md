# Strict horizon monotonicity for the multi-unit i.i.d. prophet inequality

**Correction, 31 December 2026.** The historical second rectangle program read part of its left extension before filling it. Use the [corrected archive](../horizon-comparison/arxiv.tar.gz) for a new replay. The [exact counterexample to the old local calculation](../horizon-comparison/correction.md) explains the error. Recomputing the stronger proof changed 323 upper bounds and preserved its conclusion. The first program is unaffected. The earlier files and records below are retained for comparison.

[Paper](monotonicity.pdf) · [LaTeX](monotonicity.tex) · [arXiv source package](arxiv.tar.gz) · [Verification record](review.md) · [Lean 4](lean/)

**Theorem 1.1.** Let $v_{k,T}$ be the infimum of the ratio of optimal expected online reward to expected top-$k$ sum, over all known nonnegative i.i.d. laws of finite positive mean. For all integers $1\le k\le T$,

$$
v_{k,T}-v_{k,T+1}\ \ge\ \frac{1}{1000T}\sqrt{\frac{k}{(T+1)(T+1-k)}}>0.
$$

This gives an affirmative answer to [ORdős Problem 58](https://github.com/ordos-problems/ordos-problems.github.io/blob/main/api/problems/kunit-prophet-iid-monotonicity-in-T.json). In particular, the infimum over all horizons equals the limit $\beta_k$, and $v_{k,T}\ge\beta_k+\sqrt{k}/(1000T)$.

[Finite laws](../bounded-witnesses/) can witness the strict comparisons against the unrestricted shorter infimum. The [formal application](../bounded-witnesses/anc/Check.lean) gives an additive error bound under any cap relative to the mean, with an explicit quadratic cap for two selections.

The [optimal-flow comparison](../adjacent-optimizers/) shows that a deletion which improves the longer guarantee can still fall short of the shorter optimum. The first such two-choice obstruction occurs at 42 draws. The [formal application](../adjacent-optimizers/anc/Check.lean) proves a strict probability separation at that pair for every calibrated tree.

The [rejection-rank paper](../rejection-rank/) constructs a distribution on single rejections of a longer decision word. Removing the marked rejection preserves all $k$ selections. The [formal application](../rejection-rank/anc/Check.lean) gives the simultaneous price inequalities for the shorter words and bounds the mean distance of the conditional rank distribution from uniform.

The [signed Gaussian comparison](../skew-correction/) cancels a cubic error at a fixed probability. Its [Lean application](../skew-correction/anc/Check.lean) verifies the bound $Mn(v_{k,n}-v_{k,N})>0.0059D-0.144$ for $D\ge25$, a positive bound for every capacity when $N\ge24{,}245$ or $M\ge23{,}603$, and a finite reduction to 12,743,538 pairs.

[Rescaling the deletion bound](../rescaling/) transfers a spline to shorter rejection budgets by changing its time and space scales. The [Lean application](../rescaling/anc/Check.lean) proves a normalized gap above $1/10{,}000$ for every capacity when the longer horizon is at least 58,616. It also gives a smaller finite reduction of the universal comparison and a lower bound on the distance to the limiting ratio.

The [cutoff paper](../cutoff-transitions/) proves sharp thresholds for the two-choice test. In the model with an estimated cutoff and no selection limit, four exceptional pairs occur for $k\ge4$ and $4\le M\le17$. A single charge on interior actions gives the comparison at $(5,17)$. The [application](../cutoff-transitions/anc/Check.lean) verifies the bound for the original infima for every $M\le17$.

The [formal supplement to the uniform lower bound](lean/MARGINS.md) counts the finite set left by the previous analytic estimates and proves strict decrease on its complement. Lean verifies coverage by the recorded rectangles and regions. The validity of the cost bounds throughout those regions uses external calculations.

The [affine comparison](../cutoff-envelope/) keeps the finite selection budget and charges at interior visits. It gives an exact recursion and a sufficient test on its root lines. Two finite examples test restrictions on possible uniform upper bounds for the uncharged cost. [Formal scope](../cutoff-envelope/review.md)

The [multiplier paper](../independent-multipliers/split.pdf) varies the split at a common binary history. It charges the shortfall at each layer to the mean and determines the best leading coefficient within the class of independent multipliers. [Scope and verification](../independent-multipliers/review.md)

The [cutoff analysis](../cutoff-constraints/gate.pdf) describes what the distributional constraints add to the comparison. It identifies the limiting cost of the calibrated tree and gives an exact obstruction with two selections. [Scope and verification](../cutoff-constraints/review.md)

The [uniform estimate](../uniform-lower-bound/reach.pdf) strengthens the lower coefficient to $1/400$ for every horizon, with strict inequality. The [verification record](../uniform-lower-bound/review.md) separates the formal estimates, the two cost computations and an obstruction to the uncharged calculation.

The [subsequent stopped-moment estimate](../stopped-moment/moment.pdf) improves $1/1000$ to $23/20000$ with a strict inequality. This improvement uses the separate deletion-cost bounds in Sections 4–6 of the present paper. The [proof and checks](../stopped-moment/) include a direct dual argument for every shorter law.

For $1\le M\le12$ the [affine method](../affine-bounds/) gives a [complete Lean proof](lean/Prophet58/AffineComplete.lean) with constant $1/400$ at every capacity. It applies directly to upper samples of the cost and avoids constructing an exact solution of the implicit recursion in Section 5.

A [Gaussian comparison](../gaussian-comparison/) supplies a [complete Lean proof](lean/Prophet58/HeatComplete.lean) for $D\ge50$. It uses the pooled fourth moment and a joint cubic estimate for the two child transitions. It also gives a lower bound on the gap above the limiting infimum.

A [four-choice comparison](../four-choice-kernel/) proves $T(T-3)(v_{4,T}-v_{4,T+1})>1/50$ by assigning a separate credit for every remaining slot at the forced boundary. Its [formal proof](lean/Prophet58/QuartComplete.lean) includes the corrected lower bound above the limiting value.

The [uniform upper bound](../uniform-differences/) matches the dependence on $k$ and $T$ in the lower bound. The [Lean proof](lean/Prophet58/ScoreComplete.lean) of the upper bound is unconditional.

The [two-choice difference theorem](../adjacent-differences/) identifies the coefficient of a single adjacent drop and locates strict local extrema after normalization.

The [large-capacity limit](../gaussian-limit/) identifies the leading constant of the loss. It estimates weighted averages of the normalized horizon drops. Its [finite reduction](../gaussian-limit/anc/Check.lean) uses the same calibrated policy as the adjacent proof.

For $N=n+1\ge130000$ the [long-horizon comparison](../long-horizons/) gives a [kernel proof](lean/Prophet58/ChannelComplete.lean) of strict decrease at every capacity, with constant $1/500$. Corollary 7.1 describes the remaining finite verification problem for Lean. The separate arithmetic proof here includes those pairs.

The [bounded additive comparison](../additive-comparison/) gives a further [formal characterization](lean/Prophet58/RegretComplete.lean) of every ratio $v_{k,N}$ with $k<N$. It is the largest weight for which the corresponding minimum excess equals zero.

The [deletion cost paper](../deletion-polynomials/) removes the charges in the large selection budget regime and obtains a sharp expansion for the unrestricted control. Its [finite argument](lean/Prophet58/CoinComplete.lean) proves the sign in Lean for $M=N-k\ge13$ and $k\ge8M$ when either $M\ge57$ or $k\ge8M+640$.

The [sharp asymptotic](../sharp-differences/) gives the limit $\kappa/2$ for a single normalized drop as both budgets grow. The [Lean proof](lean/Prophet58/CrossComplete.lean) covers the finite interpolation comparisons used in this result.

The [comparison of individual laws](../individual-laws/) shows why the beta identity for the shorter prophet alone gives no pointwise comparison for every input. It also gives an asymptotic sign test and ten exact finite examples for the transformation preserving normalized prophet excess.

The laws can vary between the two infima. For example, for the uniform law on $\{0,1,2\}$ with two selections the ratio **increases** from $117/125$ to $16/17$ between horizons four and five.

For one choice a [second-order expansion](../one-choice-kernel/one.pdf) gives $\lim_{T\to\infty}T^2(v_{1,T}-v_{1,T+1})\in(0.243548,0.243549)$. A [complete Lean proof](lean/Prophet58/MeshComplete.lean) gives the finite bound $v_{1,T}-v_{1,T+1}>1/(100T^2)$ at every $T\ge1$.

The [two-choice proof](../two-choice-kernel/) strengthens the bound at $k=2$ to a strict drop greater than $1/(500T(T-1))$. [Lean checks](lean/Prophet58/PairComplete.lean) include the finite computations needed for that result and the entire long-horizon comparison.

For three choices, the [bilinear comparison](../three-choice-kernel/) gives a strict drop greater than $1/(100T(T-2))$ for all $T\ge3$. The [Lean proof](lean/Prophet58/TrioComplete.lean) includes the stronger bound $1/(8T(T-2))$ for $3\le T\le214$.

The [large-budget comparison](../large-budgets/) gives a stronger adjacent bound and a correction above the limit when $k(T+1-k)\ge10^8(T+1)$. The [Lean proof](lean/Prophet58/BulkComplete.lean) includes two constructions of the concave function controlling the deletion cost.

For $T=k,k+1,k+2$, a [separate paper](../early-steps/) gives stronger explicit bounds with an [end-to-end Lean proof](lean/Prophet58/Early.lean) for each step. The general proof below includes those steps as well.

## Proof

Write $N=T+1$, $M=N-k$, $D=\sqrt{kM/N}$ and $C=k(1-v_{k,N})$. One rejection is treated directly by a three-point distribution. For $M\ge2$ the key is to simulate the longer policy on one fewer observation.

1. Assign upper-quantile labels to visits of a policy that covers every reward layer. Their pooled distribution is beta. At an interior visit their conditional mean equals the acceptance probability. At the boundary with no rejections left their total expected deficit from one is $C$. The [threshold dual](../threshold-duality/) gives a separate proof of this step.
2. Split the labels with an independent beta variable. The probability that a deletion is still needed depends on the full binary history. The remaining deletion cost $Z$ at the forced boundary satisfies $M(N-1)(v_{k,N-1}-v_{k,N})\ge C-Z$ once $Z\le C$. Section 2 also derives this by adding both contributions at a shared cell before propagating the correction.
3. Compare the stopped decisions with Bernoulli trials of parameter $k/N$. Tilting by both boundary lengths bounds $C$ below. Charge the cutoff probabilities against their common label distribution to bound $Z$ above.
4. Verify $C-Z\ge D/1000$ by a discrete convex recursion for bounded rejection budgets and by a time-dependent spline for the remaining region. The latter comparison includes unbounded ranges of both parameters.

## Reproduction

The proof is computer-assisted. The paper and the 18 files under [anc](anc/) suffice for a complete replay. Run these commands from this directory using a C++17 compiler supporting signed 128-bit integers, a POSIX shell and Python 3 with assertions enabled.

```sh
(cd anc && sh replay.sh)
```

The script prints the directory containing the fresh outputs and finishes with `All comparisons passed`. It first checks the stopped-moment bounds. It then regenerates and checks 17,835 rectangle rows and 58 continuous regions. The finite rectangles cover 288,137,937 required integer pairs. Another 196 rows within the 17,835 cover the unbounded capacity ranges at $2\le M\le3000$. Floating-point proposals are tested by integer inequalities. The manuscript gives the rounding directions, truncation estimates and integer size bounds.

For a quick check of the archived outputs alone, run

```sh
(cd anc && python3 -I -B cover.py ../verified/rows.txt)
(cd anc && python3 -I -B check_bands.py ../verified/regions.txt)
python3 -I -B audit/coverage.py anc verified/rows.txt verified/regions.txt
```

These commands verify the parameter cover and scalar comparisons. Regenerating the local estimates requires the full replay. The [second calculation](audit/) uses separate arithmetic for the cost, moment and curvature tests. See [Lean scope](lean/) for the kernel-checked results.

## Typesetting

Unpack [arxiv.tar.gz](arxiv.tar.gz) in an empty directory. It includes the manuscript with its bibliography and all the ancillary files. Build with pdfLaTeX three times, with shell escape disabled.

```sh
for pass in 1 2 3; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error monotonicity.tex || exit 1
done
```

The package requires no remote data, generated figures or bibliography processor. These are submission materials. An arXiv posting or external review is not implied.
