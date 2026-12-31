# Verification of the all-horizon comparison

**Correction, 31 December 2026.** The historical second rectangle program read part of its left extension before filling it. Use the [corrected archive](../horizon-comparison/arxiv.tar.gz) for a new replay. The [exact counterexample to the old local calculation](../horizon-comparison/correction.md) explains the error. Recomputing the stronger proof changed 323 upper bounds and preserved its conclusion. The first program is unaffected. The earlier files and records below are retained for comparison.

## Statement and quantifiers

The target is [ORdős Problem 58](https://github.com/ordos-problems/ordos-problems.github.io/blob/main/api/problems/kunit-prophet-iid-monotonicity-in-T.json). In the [preprint](monotonicity.pdf) the longer horizon is $N=T+1$, the number of rejections is $M=N-k$ and $D=\sqrt{kM/N}$. The claimed gap is $D/(1000M(N-1))$. Both sides are infima of ratios of **expected** rewards. Every law has finite, strictly positive mean. The online policy knows the law and has at most $k$ irrevocable selections.

The comparison works simultaneously at every height of a shorter-horizon reward law. For that law it bounds the online expectation below by the longer infimum times the shorter prophet expectation, plus a multiple of the mean. The upper bound $(N-1)\mathbb E X$ on the shorter prophet justifies the uniform positive improvement before taking the infimum. No minimizing ordinary distribution is required. Summation of the adjacent estimates proves Corollary 1.2.

## Mathematical review

Two rounds of internal review used eight separate readings with fixed inputs. The readers checked the policy construction, the stopped moment, the cost estimates in both parameter regimes, the alternative dual transfer and the assembly with the original quantifiers. The following points were checked or clarified.

* A compact optimizer may put some mean at infinity. Approximation by ordinary laws and the positive escape argument give expected live time $Nr$. The [companion paper](../threshold-duality/duality.pdf) obtains the labels by a separate finite-dimensional separation. A third derivation in [Lean](lean/) uses a positive functional on threshold tests and recovers the sharp upper bound by equal-weight probability laws.
* An outstanding deletion skips before observing the next real offer. Its conditional probability of skipping is $\eta/y$ on the unclipped row. After clipping the cutoff on the remaining row is $\alpha/(1-y/M)$. The case $y=\eta$ uses no real offer on the pending row. At the initial rejection budget the missing column of the shorter dual has coefficient zero.
* The dual combines the two continuations before passing on the correction. It retains the binary history, since histories reaching one cell can have different conditional deletion probabilities. [The rational test](audit/cell.py) checks 80 trees, including two such histories at $k=M=2$.
* The entropy comparison stops at the first boundary. The cost of the forced labels enters through their aggregate deficit. The moment test counts the two kinds of terminal suffix separately. The integer shape parameter used to subsample exponentials is explicitly quantified.
* The common jump bound in the discrete comparison belongs to $[0,1]$. Allowing an arbitrarily large upper bound could put the evaluation outside its domain. Both the formula in Section 5 and the verifier respect the restriction. The cost of clipping is zero.
* The spline calculation retains the signed contributions of the two spatial slopes. The last appendix bounds each stencil ceiling by $2^{55}$ in absolute value and their sum by $2^{56}$. It also bounds the rounded small-budget accumulator, including the doubled last term.

## Replays

The [primary programs](anc/) were run from a fresh extraction of the exact [submission archive](arxiv.tar.gz). Repeated runs matched all [rectangle](verified/rows.txt) and [region](verified/regions.txt) outputs byte for byte on this platform, including runs instrumented for signed integer overflow and shifts. The [moment output](verified/tilt.txt) records 1,390 small-quota intervals and 389,897 boxes for the two-dimensional verification. Empty regions were excluded separately.

The [second calculation](audit/) uses a different subdivision and scale for the moment test, an independent implementation of the finite recursion, and a cumulative-distribution calculation of triangular averages. It uses the same mathematical inequalities and parameters. The two spline implementations share the generator for numerical proposals. The second large-quota calculation accepted 729,425 rectangles and excluded 315,585 empty regions. See its [rectangle outputs](verified/alternate-rows.txt) and [region outputs](verified/alternate-regions.txt).

Each entry below is a lower bound on the minimum certified margin in units of $10^{-9}$. All entries must be at least 1,000,000. A row number identifies where the reported minimum occurs within the applicable output file.

| Comparison | Rows | Primary minimum | Row | Second minimum | Row |
| --- | ---: | ---: | ---: | ---: | ---: |
| Finite capacity intervals | 17,639 | 1,001,080 | 15,160 | 1,001,939 | 10,021 |
| $k\ge64M$ | 196 | 1,504,583 | 16,614 | 1,504,976 | 16,614 |
| Splines for $k\le720$ | 41 | 1,807,995 | 5 | 1,611,427 | 6 |
| Splines for $24\le D\le90$ | 16 | 2,165,845 | 42 | 1,441,786 | 43 |
| Splines for $D\ge90$ | 1 | 1,138,378 | 58 | 1,138,398 | 58 |

The finite rectangle test covers every $M$ from 2 through 3,000 and all $k$, as well as $k\le15$ through $M=6000$. The continuous comparison covers the rest. For $M=1$ Section 7 uses an explicit three-point law for all $k$. The [independent domain check](audit/coverage.py) reproduces these arithmetic checks for the two sets of outputs. The [negative tests](audit/challenge.py) rejected all nine deliberately invalid runs.

The [original-law replay](audit/laws.py) passed 162 adjacent tests using earlier witnesses. The [pilot and obstruction tests](audit/prior.sh) were also replayed. The failure of uniform rejection deletion appears already with two choices at longer horizons 8 through 11. At three choices and 100 draws the gap in the joint test is $2561220539/2^{61}$. Those are counterexamples to a proposed transfer rule. They do not compare the unrestricted infima in the direction needed to disprove monotonicity.

## Verification scope and publication

Two further readings checked the formal statements against the original stochastic model and the scope of the numerical verification. The [Lean project](lean/) states exactly which results are checked by the kernel. The [recorded signatures and 2,328 axiom reports](verified/lean.txt) include the product-measure model, the exact calibrated schedule, the transfer, the beta-tail identity and the scalar checks. Several computations use no axioms, including the two-choice spacing and slope tests and the three-choice grid certificate. All other reported dependencies are among propositional extensionality, classical choice and quotient soundness. The full proof uses the separate local numerical estimates in the mathematical paper and integer programs. The release is a computer-assisted proof. No external peer review or acceptance by the problem catalogue is claimed. The [prior-work audit](../status.md) records the evidence on the public status and competing statements.

The [first three increments](../early-steps/) have separate complete Lean proofs at all capacities. These establish stronger bounds for $T=k,k+1,k+2$. The [decision-event formulation](lean/Prophet58/Adapted.lean) and [seeded model](lean/Prophet58/Seed.lean) also identify the online optimum with the supremum over measurable acceptance events on the product space with independent private randomness. The [supplement's checks](../early-steps/review.md) record the verification of the analytic inequalities.

At capacity one the [separate proof](../one-choice-kernel/review.md) strengthens both estimates for every horizon, using the scalar recurrence and [finite integer comparisons](lean/Prophet58/MeshData.lean). The [second-order expansion](../one-choice-kernel/one.pdf) in the same paper lies outside the Lean result.

At capacity three, the [bilinear proof](../three-choice-kernel/review.md) covers the original infima at every horizon. Lean checks the two-sided finite enclosures, the stopped moment, the entire comparison surface, the payment bound and the transition between the two ranges. The separate direct evaluation of all the raw lines is an additional check.

At capacity two, the [standalone verification](../two-choice-kernel/review.md) proves a stronger inequality at every horizon. It uses [checked interval data](../two-choice-kernel/anc/inputs.txt) and a [shifted quadratic argument](lean/Prophet58/PairCost.lean). This proof is independent of the outputs of the general numerical programs.

For $k(T+1-k)\ge10^8(T+1)$, the [large-budget proof](../large-budgets/review.md) gives the explicit improvement in Theorem 1.1 and the gap above the limit. The Gaussian and rational constructions both pass the kernel checks. The separate asymptotic calculation in Theorem 1.2 is outside Lean.

The [layer-matching supplement](../layer-matching/formal/) verifies the classification over pairs of matched laws and a single-law example with a strictly increasing ratio at every horizon above capacity. These results concern comparisons of prescribed laws.

The [sharper bound](../stopped-moment/review.md) proves the new stopped-moment and loss estimate in Lean and provides a second proof of the transfer with one tree for every shorter law. The $23/20000$ result at arbitrary budgets still uses the two cost computations.

The [affine comparison](../affine-bounds/review.md) covers all capacities at the first twelve steps in the kernel. It verifies the new grids, their interpretation and their coverage independently of the general rectangle computation.

The [Gaussian proof](../gaussian-comparison/review.md) verifies a strict gap with a harmonic correction at $D\ge50$. The [four-choice proof](../four-choice-kernel/review.md) adds a strict drop and a summed lower bound for every horizon at capacity four. Including the deletion calculation below, the remaining region for a complete Lean proof of strict decrease lies in $k\ge5$, $M\ge13$ and $D<50$, with $\bigl(k<8M\bigr)$ or $\bigl(M<57\ \text{and}\ k<8M+640\bigr)$. The general computer-assisted theorem covers that region.

The [simultaneous reversal](../individual-laws/review.md) uses the formal policy and prophet definitions to test transformations of individual laws. Its [application](../individual-laws/anc/Check.lean) includes a nonempty output class at each pair $1\le k<n<N$. This result is separate from the comparison of the infima.

The [virtual policy](../gaussian-limit/review.md) uses the exact calibration to bound the original loss by a finite optimization involving a pooled convex-order constraint. Its [direct statements](../gaussian-limit/anc/Check.lean) use both ordinary and independently seeded policies. The stochastic limit and the two numerical bounds on its constant have separate mathematical proofs.

The [local extrema](../adjacent-differences/review.md) are verified in Lean using the two-sided estimates at six horizons of the two-choice calculation. The proof of the normalized limit uses a separate analytic argument and integer arithmetic.

The [uniform upper bound](../uniform-differences/review.md) is a separate formal result for all capacities and horizons. It gives a bound on the size of a decrease. The sign of the change requires the lower bound in the main paper or one of the independent comparisons.

The [pointwise asymptotic](../sharp-differences/review.md) has a formal finite comparison at two neighboring optimizers, including the Jensen gaps and the energy estimate. Its limit theorem uses separate analysis.

The [deletion calculation](../deletion-polynomials/review.md) proves a finite cost bound in Lean by factoring a sequence of polynomials. Its [direct application](../deletion-polynomials/anc/Check.lean) gives strict adjacent monotonicity in an additional region without cost tables. The sharper leading constant and second-order expansion have analytical proofs.

For $k<N$ the [finite additive dual](../additive-comparison/review.md) gives the sharp bounded gap as an attained minimum under convex order. The Lean application proves the zero criterion for the unrestricted ratio, including the independent-seed formulation.

The [long-horizon application](../long-horizons/review.md) gives a strict comparison for every selection budget once the longer horizon reaches 130,000. Its formal finite reduction leaves 383,369,970 pairs in the general question. The all-horizon proof covers these separately.

A [further uniform improvement](../uniform-lower-bound/review.md) gives coefficient $1/400$. This coefficient is proved in Lean for $k\le4$, $M\le12$, $k\ge44M$ or $D\ge73$. The remaining bounds use the separate rectangular and spline computations. The supplied counterexample at $k=5$, $M=17$ concerns the cutoff relaxation.

The [cutoff comparison](../cutoff-constraints/) gives the limiting distribution of the deletion payoff under the full calibration. Its formal verification concerns the finite Poisson bound for trees with both budgets, including an upper bound for the supremum in the cutoff relaxation.

The [multiplier comparison](../independent-multipliers/) varies the two real rows of the transfer. The [formal statement](lean/Prophet58/TiltComplete.lean) uses the original infima for arbitrary continuous splitting profiles and an explicit debit. It also covers independently randomized policies. The limit and optimization results use separate mathematical arguments.

The [affine recursion](../cutoff-envelope/lines.pdf) applies at a common incoming deletion probability. The [two-choice example](lean/Prophet58/PolarCalibrated.lean) verifies both a strict decrease and the failure of a sufficient test at 160 draws. The [root test](lean/Prophet58/PolarComplete.lean) gives a signed comparison of the separate infima. The [direct application](../cutoff-envelope/anc/Check.lean) includes two cutoff examples. The uniform limit and its unique maximum use probability estimates and rational arithmetic [outside Lean](../cutoff-envelope/review.md).

The [finite reduction](lean/MARGINS.md) adds 133 library reports. The [standalone application](lean/CheckMargins.lean) combines them with five direct assertions about the two original values, including an independent seed. Its [transcript](verified/margins.txt) and [negative controls](verified/margin-controls.txt) check the scope of the formal consequences. The two cost computations are separate from the Lean proof.

The [cutoff thresholds](../cutoff-transitions/cutoffs.pdf) include formal proofs at the first two-choice failures and a [classification](lean/Prophet58/BoundaryComplete.lean) using the stopped loss up to 17 rejections. The [geometric comparison](lean/Prophet58/BoundaryUnique.lean) uses the unique binomial separator and both signs of the gain. The [verification record](../cutoff-transitions/review.md) separates these from the full two-choice classification and the asymptotic analysis.

The [rescaling proof](../rescaling/rescale.pdf) changes the time, space and cost estimates of the long-horizon argument. The [new comparisons](lean/Prophet58/DilationComplete.lean) hold at all capacities for a longer horizon of at least 58,616. The [verification record](../rescaling/review.md) explains how the 970 interval proofs enter and which computations remain outside Lean.

The [signed correction](../skew-correction/skew.pdf) gives a new cost bound at $D\ge25$. The [combined result](lean/Prophet58/SkewFinal.lean) proves strict decrease for every capacity from a longer horizon of 24,245. Its [verification record](../skew-correction/review.md) distinguishes the verified finite reduction from the separate all-horizon cost computations.

The [bounded-law comparison](../bounded-witnesses/height.pdf) proves the order of the least reward cap that permits a witness, for every fixed capacity. Two exact programs evaluate the original online and hindsight rewards for explicit ordinary laws. The [formal application](../bounded-witnesses/anc/Check.lean) verifies the finite height estimates and the two-choice result at all horizons. The [verification record](../bounded-witnesses/review.md) lists the ranges and dependencies.

The [sharp deletion test](../adjacent-optimizers/turn.pdf) includes two independent implementations of the separate ratio brackets and the least joint loss. The [formal result](lean/Prophet58/TurnComplete.lean) proves a terminal-event obstruction in the calibrated model and strict decrease of the original ratio. See the [verification scope](../adjacent-optimizers/review.md).

The [conditional rank law](../rejection-rank/rank.pdf) gives an explicit deletion kernel on words. The proof in [RankComplete](lean/Prophet58/RankComplete.lean) includes all finite budgets $M\ge2$, with strict gain in the formal application for $D\ge25$. The [scope record](../rejection-rank/review.md) distinguishes the general cost estimate, the limiting random measure and the numerical optimization over kernels.

Three pdfLaTeX passes from a clean package extraction with shell escape disabled produced a byte-identical [30-page PDF](monotonicity.pdf), with no final warnings or box diagnostics. All rendered pages were inspected. Unchanged pages of revised builds were compared byte for byte with the inspected renderings. The SHA-256 of the PDF is `166caa2db8bcf5875da0777aeb0043e19e55e3fac96f0f186738046252a4de95`.

## Contributions

Nazeeh Abdul-Hadi selected ORdős 58 and specified the model, the two-choice priority, the shared-separator and uniform-transfer objectives, and the need for separate bounds at the two horizons. He directed the investigation, verification standards and preparation for publication. OpenAI Codex developed the proofs, programs and formalizations, drafted the manuscripts and conducted the internal checks in separate contexts.
