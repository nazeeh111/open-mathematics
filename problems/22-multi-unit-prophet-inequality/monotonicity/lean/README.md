# Lean 4 verification of the horizon comparison

The [current reduction](../../adaptive-mesh/anc/Check.lean) proves strict decrease for every horizon at $k\le4$ or $k\ge1500$, and for every capacity at $T+1\ge24245$. For the remaining [11,321,285 pairs](../../adaptive-mesh/review.md) the general proof uses two integer computations outside Lean. The [proof lookup](../../adaptive-mesh/#find-the-proof-for-a-particular-pair) distinguishes the two cases. The stronger quantitative estimate with coefficient $1/400$ has a [separate scope](../../uniform-lower-bound/review.md).

For **one choice and every horizon** the project proves a strict drop greater than $1/(100T^2)$ and a gap greater than $1/(100T)$ above the limit. See [MeshComplete](Prophet58/MeshComplete.lean) and the [standalone source archive](../../one-choice-kernel/arxiv.tar.gz).

For **two choices and every horizon** the project proves the strict adjacent comparison and the gap above the limit directly for the infima over laws. [PairComplete](Prophet58/PairComplete.lean) and the [standalone source archive](../../two-choice-kernel/arxiv.tar.gz) include the proof of the finite inequalities needed at this capacity. The [kernel replay](../../two-choice-kernel/kernel/) also checks the direct statement with observable acceptance events and separate seed spaces.

For **three choices and every horizon**, [TrioComplete](Prophet58/TrioComplete.lean) gives the strict gap $1/(100T(T-2))$, the stronger finite estimate and a correction above the limit. The [source archive](../../three-choice-kernel/arxiv.tar.gz) includes a self-contained local project with generators and a direct check against the original problem.

For **large selection and rejection budgets**, [BulkComplete](Prophet58/BulkComplete.lean) proves a stronger quantitative comparison and a correction above the limiting value when $k(T+1-k)\ge10^8(T+1)$. The [standalone archive](../../large-budgets/arxiv.tar.gz) contains the full proof of Theorem 1.1 of the [preprint](../../large-budgets/bulk.pdf).

For arbitrary capacity the kernel verifies the reduction to local estimates, all parameter coverage and the arithmetic comparisons of the output tables. The general theorem uses the analytic and numerical justifications of those estimates in the [paper](../monotonicity.pdf) and [integer programs](../anc/).

The [first three steps](../../early-steps/) are proved end to end at every capacity. Their proofs are independent of the numerical estimates and output tables used for later steps.

## Run

Use Lean 4.19.0 and the committed [Lake manifest](lake-manifest.json). Mathlib is pinned at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The ordinary Mathlib cache can be used. Run from this directory.

```sh
sh verify.sh
```

The script compares the two general data modules with the archived scalar outputs. It also regenerates the one-choice knot data, the 19 two-choice data modules, the 51 three-choice data modules, the 400 coefficients in the large-budget comparison, 39 subdivision modules in the stopped-moment estimate, 28 affine data modules and 27 four-choice data modules. It compares each file byte for byte. It builds the library, checks [the acceptance file](Acceptance.lean), and rejects axiom reports containing anything outside `propext`, `Classical.choice` and `Quot.sound`. No problem-specific postulates, proof holes or native decision axioms are used. The table proofs use `decide +kernel`. The input integers are definitions. The script does not run the C++ computations that generated them.

The [joint check](verify_joint.py) runs the same examples and signature checks and computes the union of axiom dependencies using Lean's built-in traversal of the checked environment. It visits shared proofs once. After `lake build`, run `python3 -I -B verify_joint.py`. The [dependency record](../verified/lean.txt) includes individual `#print axioms` results for the declarations in the acceptance file. When extending the library, the individual reports from the preceding revision apply to unchanged imports. New reports come from direct checks of the standalone application against the same sources. The joint traversal covers the entire combined list, and `sh verify.sh` reprints the individual reports from scratch.

## Statements

[Law](Prophet58/Law.lean) defines an actual probability measure on the reals with almost-sure nonnegativity, finite first moment and strictly positive mean. [Payoff](Prophet58/Payoff.lean) defines the prophet by integrating the expected capped binomial count. The online recurrence integrates the larger of the two conditional continuation rewards against the same law at each step. `val k n` is the infimum over those laws. The order of the arguments of `online L n k` and `prophet L n k` is horizon then capacity.

[IID](Prophet58/IID.lean) uses the product probability measure on words of real observations. [Online](Prophet58/Online.lean) maximizes over measurable online decisions with arbitrary continuations after each observed value. It proves that the optimum is attained. It bounds every jointly measurable reward with an independent private random seed and almost surely admissible policy sections by that same optimum. [Hindsight](Prophet58/Hindsight.lean) and [HindsightPay](Prophet58/HindsightPay.lean) prove the pathwise height identity and integrate it under the product measure. [Selections](Prophet58/Selections.lean) identifies the prophet with the maximum over subsets of exactly $k$ coordinates when $k\le n$, allowing ties. The theorem `IID.original` proves equality of the two definitions of the infimum. [Statement](Prophet58/Statement.lean) gives the transfer directly in this product model.

[Adapted](Prophet58/Adapted.lean) defines decisions as Borel subsets of the space of words. Membership is invariant under changes to the unobserved suffix. [Recover](Prophet58/Recover.lean) proves `IID.adapted_iff`, the equivalence with the recursive payoff model. Evaluating a payoff on the observed prefix with a zero suffix gives the accumulated reward, so a change detects selection of a nonzero offer. [Seed](Prophet58/Seed.lean) allows jointly measurable events on the space of a private seed and the word. For any independent probability seed, `IID.seeded_optimal` proves that the maximum equals the online Bellman value. `IID.seeded_original` identifies the infima and `IID.seeded_early` proves the first three inequalities in this formulation.

* [Single](Prophet58/Single.lean) and [Assembly](Prophet58/Assembly.lean) prove the requested quantitative comparison from $k$ to $k+1$ draws for every positive capacity. [ThreeLower](Prophet58/ThreeLower.lean), [FourPoint](Prophet58/FourPoint.lean) and [ThreeUpper](Prophet58/ThreeUpper.lean) prove a strict interval of width $10^{-26}$ for $v_{2,3}$ and the three-to-four comparison. [Fixed](Prophet58/Fixed.lean) and [Finite](Prophet58/Finite.lean) exhibit a rising individual-law ratio.
* [Sharp](Prophet58/Sharp.lean) proves `Threshold.Maximizer.sharp` and `Threshold.calibrated` for every $1\le k<N$. The latter supplies a labelled policy at the exact longer infimum. The two natural parameters of `calibrated k m` encode $k+1$ choices and $m+1$ rejections.
* [Calibrated](Prophet58/Calibrated.lean) proves `simultaneous_transfer` without a policy or optimizer hypothesis. Here, as in the rest of the transfer argument, the parameters encode $k+1$ choices and $m+2$ rejections. It constructs one tree with a bound for every shorter law, a stopped-entropy inequality for all tilts and an inequality between the infima. [Tail](Prophet58/Tail.lean) identifies its forced deficit with the weighted beta tail at the support cut.
* [Dual](Prophet58/Dual.lean) checks the alternative local supporting-line comparison and its telescope, given the indicated support functions and table data. [Limit](Prophet58/Limit.lean) proves the limit and quantitative summation consequence of the adjacent estimates.

## First three horizon increments

[Early](Prophet58/Early.lean) proves `IID.early` for every positive $K$. It compares the separate product-law infima. For the shorter horizons $K,K+1,K+2$ the drops are respectively at least $3/(512(K+1))$, strictly greater than $3/(2800(K+1))$ and strictly greater than $1/(1500(K+2))$. Its theorem `IID.adjacent_early` gives the bound from the general paper when $K\le T\le K+2$. These theorems can be imported with `import Prophet58.Early` alone.

* [FirstDrop](Prophet58/FirstDrop.lean) uses the ternary witness. [BetaLog](Prophet58/BetaLog.lean), [Harmonic](Prophet58/Harmonic.lean) and [EntropyCeiling](Prophet58/EntropyCeiling.lean) compute the entropy and prove its uniform ceilings.
* [Cubic](Prophet58/Cubic.lean), [TwoMoment](Prophet58/TwoMoment.lean), [LogSandwich](Prophet58/LogSandwich.lean), [TwoPolynomial](Prophet58/TwoPolynomial.lean), [PriceTwo](Prophet58/PriceTwo.lean) and [SecondDrop](Prophet58/SecondDrop.lean) prove the second bound by a cubic cost comparison and an explicit tilt.
* [ThirdForms](Prophet58/ThirdForms.lean), [ThirdCost](Prophet58/ThirdCost.lean) and [ThirdSingle](Prophet58/ThirdSingle.lean) verify the two convex polynomials and a separate last payment with one slot. [ThirdMoment](Prophet58/ThirdMoment.lean), [ThirdLog](Prophet58/ThirdLog.lean), [ThirdBase](Prophet58/ThirdBase.lean), [ThirdPolynomial](Prophet58/ThirdPolynomial.lean), [ThirdPrice](Prophet58/ThirdPrice.lean) and [ThirdDrop](Prophet58/ThirdDrop.lean) give the stopped-moment and deficit bounds and prove the third comparison.

## Every one-choice horizon

With `import Prophet58.MeshComplete` the theorem `Prophet58.IID.one_choice` compares the original product-law infima. `IID.one_seeded_gap` allows an independent private seed. `IID.one_limit` gives strict decrease, convergence and the quantitative comparison to the infimum over all horizons. The [standalone application](../../one-choice-kernel/anc/Check.lean) also compares suprema over Borel acceptance events directly.

* [OneChange](Prophet58/OneChange.lean), [OneDP](Prophet58/OneDP.lean) and [OneComplete](Prophet58/OneComplete.lean) prove strict decrease by a change of quantile and weighted arithmetic–geometric means.
* [MeshOrbit](Prophet58/MeshOrbit.lean), [MeshCuts](Prophet58/MeshCuts.lean), [MeshLedger](Prophet58/MeshLedger.lean) and [MeshIdentity](Prophet58/MeshIdentity.lean) identify the boundary value of the Hill–Kertz recursion with the infimum.
* [MeshSlope](Prophet58/MeshSlope.lean) gives the two-step derivative inequality. [MeshProduct](Prophet58/MeshProduct.lean), [MeshAdvance](Prophet58/MeshAdvance.lean), [MeshMin](Prophet58/MeshMin.lean) and [MeshGain](Prophet58/MeshGain.lean) prove the quantitative mesh comparison. [MeshScale](Prophet58/MeshScale.lean) converts it to the desired bound.
* [MeshCheck](Prophet58/MeshCheck.lean) supplies a sound integer test, and [MeshData](Prophet58/MeshData.lean) proves all nine short comparisons by kernel reduction.

The [one-choice paper](../../one-choice-kernel/one.pdf) also gives a second-order expansion and the limiting scaled difference. These are separate analytic results outside the formal proof.

## Every two-choice horizon

With `import Prophet58.PairComplete`, the theorem `Prophet58.IID.two_choice` gives
$$
\frac{1}{500T(T-1)} < v_{2,T}-v_{2,T+1}\qquad(T\ge2).
$$
The theorem `IID.two_seeded` gives the identical estimate for arbitrary independent private randomness. The theorem `IID.two_limit` proves strict decrease, convergence to the all-horizon infimum and the strict correction $1/(500(T-1))$. The [application file](../../two-choice-kernel/anc/Check.lean) also states the result using the supremum over Borel acceptance sets.

* For $2\le T\le4$ the proof uses `IID.early`.
* For $5\le T\le254$, [BandTest](Prophet58/BandTest.lean) checks a partition, the balance equations with error bounds and comparisons of corrected affine functions. [BandData](Prophet58/BandData.lean) covers the 251 longer and shorter horizons from 5 to 255. [BandBound](Prophet58/BandBound.lean) gives two-sided error bounds for the reciprocal infima. [BandStep](Prophet58/BandStep.lean) compares them. The inequalities on all data are verified by `decide +kernel`.
* For $T\ge255$, [PairMoment](Prophet58/PairMoment.lean) bounds the stopped moment, [PairCurves](Prophet58/PairCurves.lean) constructs the comparison functions from [verified slopes](Prophet58/PairPieces.lean), and [PairCost](Prophet58/PairCost.lean) proves the shifted square estimate. [PairTariff](Prophet58/PairTariff.lean) and [PairTail](Prophet58/PairTail.lean) bound the expected payments and combine the estimates.
* [PairFinish](Prophet58/PairFinish.lean) proves the comparison given coverage of the finite range. [PairComplete](Prophet58/PairComplete.lean) supplies the proof of coverage, instantiates the product model and exposes unconditional statements with only the horizon condition.

The separate [two-choice archive](../../two-choice-kernel/) uses the same proof modules and excludes both general tables.

The [twelve-ticket proof](../../nearby-law/anc/Tickets.lean) compares one fixed law at every horizon with the separate infimum at four draws. It gives a strict crossing exactly at five through nine draws, with a unique minimum at seven. [Window.lean](../../nearby-law/anc/Window.lean) proves discrete consequences of analytic hypotheses for the [ten-horizon theorem](../../nearby-law/review.md).

## Every three-choice horizon

With `import Prophet58.TrioComplete` the theorem `Prophet58.IID.three_choice` compares the infima in the original probability model. Its seeded version is `IID.three_seeded`. The strict decrease, convergence to the infimum and correction $1/(200(T-2))+1/(200(T-1))$ appear in `IID.three_limit`. See also the [direct formulation](../../three-choice-kernel/anc/Check.lean) using measurable acceptance events.

* At $T=3$ the shorter value is one. [TrioTest](Prophet58/TrioTest.lean) describes one certificate for a horizon with at least one rejection. [TrioTable](Prophet58/TrioTable.lean) and [TrioUpper](Prophet58/TrioUpper.lean) use the same partition and combine the three contributions to the common forced line. [TrioBound](Prophet58/TrioBound.lean) proves enclosures. [TrioData](Prophet58/TrioData.lean) covers horizons 4 through 215. [TrioSmall](Prophet58/TrioSmall.lean) gives a tighter error test through 19. [TrioFineTest](Prophet58/TrioFineTest.lean) and [TrioStep](Prophet58/TrioStep.lean) give the scaled lower bound of $1/8$ for all 212 comparisons and the upper bound of $127/1000$ at the first one.
* For $T\ge215$, [TripleMoment](Prophet58/TripleMoment.lean) proves the deficit estimate. [StripTest](Prophet58/StripTest.lean) specifies the integer comparisons. [StripData](Prophet58/StripData.lean) supplies every time interval. [StripSpace](Prophet58/StripSpace.lean), [StripTime](Prophet58/StripTime.lean) and [StripMove](Prophet58/StripMove.lean) cover arbitrary real positions and time steps. [StripCost](Prophet58/StripCost.lean) performs backward induction. [StripPool](Prophet58/StripPool.lean) uses the exact beta integral. [StripTail](Prophet58/StripTail.lean) combines the estimates.
* [TrioFinish](Prophet58/TrioFinish.lean) proves the implications from the two certificates. [TrioComplete](Prophet58/TrioComplete.lean) supplies both proofs by kernel reduction and gives unconditional statements. The general computation and its output tables are independent of this proof.

## Large selection and rejection budgets

With `import Prophet58.BulkComplete` let $M=T+1-k$ and $D=\sqrt{kM/(T+1)}$. The condition `Bulk.large k T` is the polynomial inequality $kM\ge10^8(T+1)$. Theorem `IID.bulk_explicit` proves that $MT(v_{k,T}-v_{k,T+1})>0.0071D-14.6$. Theorems `IID.bulk_gap` and `IID.bulk_rational` prove the bound with $D/200$ in two ways. Theorems `IID.bulk_seeded`, `IID.bulk_decreasing` and `IID.bulk_limit` cover private seeds, strict decrease and the quantitative gap above the limit.

* [BulkPeak](Prophet58/BulkPeak.lean), [BulkMills](Prophet58/BulkMills.lean), [BulkEdge](Prophet58/BulkEdge.lean) and [BulkMoment](Prophet58/BulkMoment.lean) bound the central mass, telescope the reference sums and give a strict loss bound.
* [BulkGaussian](Prophet58/BulkGaussian.lean) supplies an analytic function satisfying [BulkProfile](Prophet58/BulkProfile.lean). [BulkRational](Prophet58/BulkRational.lean) supplies a second one with a kernel proof using [BulkData](Prophet58/BulkData.lean). [BulkClock](Prophet58/BulkClock.lean), [BulkWalk](Prophet58/BulkWalk.lean) and [BulkPool](Prophet58/BulkPool.lean) bound the expected cost.
* [BulkMargin](Prophet58/BulkMargin.lean) and [BulkLimit](Prophet58/BulkLimit.lean) prove the adjacent and cumulative statements. The [application](../../large-budgets/anc/Check.lean) states them for decision events and the expected top-$k$ sum. The asymptotic lower limit in Theorem 1.2 of the paper is outside these formal checks.

## Matched laws and fixed-law ratios

With `import Prophet58.MatchFixed` the theorem `Match.ratio_classification` proves that matching the expected capped count at every nonnegative height compares all optimal ratios for $1\le k\le n<N$ precisely when $n=k$ or $k=1$ and $n\mid N$. Theorem `Match.strict_increase` produces witnesses on three common values otherwise. Theorem `Match.fixed` proves the uniform contraction of the regret for one law held fixed through all horizons above capacity. See the [direct statements and the verification scope](../../layer-matching/formal/) for this [article](../../layer-matching/layers.pdf).

## The first twelve steps

Import `Prophet58.AffineComplete` for `IID.affine_gap`, `IID.affine_seeded` and `IID.affine_finite`. They give the strict comparison with coefficient $1/400$ and its sum on any subinterval of the first twelve steps.

* [AffineStep](Prophet58/AffineStep.lean), [AffineMenu](Prophet58/AffineMenu.lean) and [AffineProgram](Prophet58/AffineProgram.lean) propagate affine functions bounded above at all samples.
* [AffineTable](Prophet58/AffineTable.lean), [AffineRule](Prophet58/AffineRule.lean) and [AffineVerified](Prophet58/AffineVerified.lean) give the meaning of the integer tests. [AffineData](Prophet58/AffineData.lean) joins all 93 grids. [AffineSpan](Prophet58/AffineSpan.lean) covers the unbounded intervals.
* [AffineFinish](Prophet58/AffineFinish.lean) joins the grids to the remaining edge cases. The [application](../../affine-bounds/anc/Check.lean) includes both bounds in the seeded and deterministic models. [Paper](../../affine-bounds/affine.pdf) · [Reproduction](../../affine-bounds/)

## A Gaussian comparison for $D\ge50$

Import `Prophet58.HeatComplete`. Under $k(T+1-k)\ge2500(T+1)$, `IID.heat_bound` and `IID.heat_seeded` prove the lower bound with numerator $0.0069D-0.32$, while `IID.heat_limit` sums it. [Direct statements](../../gaussian-comparison/anc/Check.lean) · [Paper](../../gaussian-comparison/heat.pdf) · [Reproduction](../../gaussian-comparison/)

* [HeatBeta](Prophet58/HeatBeta.lean) and [HeatMoments](Prophet58/HeatMoments.lean) calculate the pooled fourth moment. [HeatPay](Prophet58/HeatPay.lean) and [HeatBill](Prophet58/HeatBill.lean) bound the cumulative charge.
* [HeatTaylor](Prophet58/HeatTaylor.lean) gives the local estimate for the Gaussian potential. [HeatSkew](Prophet58/HeatSkew.lean) keeps the sign of the mixed cubic. [HeatWalk](Prophet58/HeatWalk.lean) proves the comparison up to clipping or a boundary.
* [HeatMargin](Prophet58/HeatMargin.lean) compares this cost with the stopped-moment bound, and [HeatLimit](Prophet58/HeatLimit.lean) gives the harmonic correction. The proof uses the checked subdivision for the loss and no general numerical cost table.

For strict monotonicity, the remaining cases without a general kernel argument are contained in $k\ge5$, $M\ge13$ and $D<50$, with $\bigl(k<8M\bigr)$ or $\bigl(M<57\ \text{and}\ k<8M+640\bigr)$. At least one of $k,M$ is then below $5000$. The unrestricted mathematical comparison uses the separate integer calculations.

## Four selections

Import `Prophet58.QuartComplete`. The [direct statements](../../four-choice-kernel/anc/Check.lean) compare the two law infima from the definition, including any independent private seed. The coefficient $1/50$ holds for every $T\ge4$, and $1/16$ holds for $4\le T\le118$. [Preprint](../../four-choice-kernel/four.pdf) · [Reproduction](../../four-choice-kernel/)

* [QuartTable](Prophet58/QuartTable.lean) and [QuartCosts](Prophet58/QuartCosts.lean) give the two-sided bounds for the finite data. [QuartStep](Prophet58/QuartStep.lean) compares the reciprocal intervals.
* [RebateSpace](Prophet58/RebateSpace.lean) and [RebateTime](Prophet58/RebateTime.lean) control interpolation. [RebateMove](Prophet58/RebateMove.lean) handles transitions, [RebateCost](Prophet58/RebateCost.lean) bounds the terminal cost and [RebatePool](Prophet58/RebatePool.lean) charges the forced visits.
* [RebateFinish](Prophet58/RebateFinish.lean) gives the long-horizon comparison. [QuartData](Prophet58/QuartData.lean) and [RebateData](Prophet58/RebateData.lean) check the finite and interpolation data in the kernel.

## Bounded witnesses

[HeightLaw](Prophet58/HeightLaw.lean) measures height relative to the actual mean. [HeightInf](Prophet58/HeightInf.lean) proves the multiplicative and additive estimates using finite empirical laws. [HeightExplicit](Prophet58/HeightExplicit.lean) verifies a quadratic sufficient cap for every two-choice comparison and bounds in other formal ranges. See the [application](../../bounded-witnesses/anc/Check.lean), its [65 reports](../../bounded-witnesses/verified/lean.txt) and the [verification scope](../../bounded-witnesses/review.md). The common script also replays the 41 finite comparisons with Python. The [standalone archive](../../bounded-witnesses/arxiv.tar.gz) uses Node.js for its second arithmetic implementation.

## Saving both selections

[TurnRoot](Prophet58/TurnRoot.lean) bounds a signed terminal payment for all calibrated policies. [TurnTilt](Prophet58/TurnTilt.lean) applies the two integer tables. [TurnEvent](Prophet58/TurnEvent.lean) proves persistence of the event when any rejection is removed. [TurnComplete](Prophet58/TurnComplete.lean) proves strict decrease of the original ratio and rules out matching the two terminal probabilities. See the [standalone application](../../adjacent-optimizers/anc/Check.lean), its [41 reports](../../adjacent-optimizers/verified/lean.txt) and the [verification scope](../../adjacent-optimizers/review.md).

## Conditional deletion of a rejection

[RankTrace](Prophet58/RankTrace.lean) defines a word, deletion by reverse rank, the posterior mass vector and the expectation on paths. [RankMass](Prophet58/RankMass.lean) proves normalization. [RankLower](Prophet58/RankLower.lean) proves a common lower bound for every price test. [RankFloor](Prophet58/RankFloor.lean) and [RankRate](Prophet58/RankRate.lean) prove lower and upper bounds for total variation.

[RankComplete](Prophet58/RankComplete.lean) gives the coupled comparison at the original longer infimum with independent private randomization allowed. The [standalone application](../../rejection-rank/anc/Check.lean) states the bounds in terms of normalized probabilities. See the [114 reports](../../rejection-rank/verified/lean.txt) and [scope](../../rejection-rank/review.md).

## Signed Gaussian correction

[SkewClocks](Prophet58/SkewClocks.lean) controls the two signs of the cumulative correction on each branch. [SkewStep](Prophet58/SkewStep.lean) gives the Taylor estimate. [SkewWalk](Prophet58/SkewWalk.lean) bounds the cost on a calibrated tree. [SkewComplete](Prophet58/SkewComplete.lean) proves a strict quantitative bound for $kM\ge625N$ and the corresponding estimate above the limit.

[SkewCount](Prophet58/SkewCount.lean) proves that 12,743,538 pairs remain in the stated reduction. [SkewFinal](Prophet58/SkewFinal.lean) proves strict decrease outside this set, the equivalence to the universal weak comparison and the quantitative comparison at all capacities from 24,245 draws. See the [direct application](../../skew-correction/anc/Check.lean), [180 reports](../../skew-correction/verified/lean.txt) and [verification record](../../skew-correction/review.md).

## Rescaling the long-horizon splines

[DilationMove](Prophet58/DilationMove.lean) proves the contraction inequality. [DilationClock](Prophet58/DilationClock.lean) and [DilationRise](Prophet58/DilationRise.lean) control the time change. [DilationSource](Prophet58/DilationSource.lean) and [DilationBook](Prophet58/DilationBook.lean) reuse the individual spline intervals with the earlier price fields cleared. [DilationMargin](Prophet58/DilationMargin.lean) proves the new estimate.

[DilationComplete](Prophet58/DilationComplete.lean) combines these results with the outer estimates. [DilationLimit](Prophet58/DilationLimit.lean) proves the bound above the limiting ratio. The [direct application](../../rescaling/anc/Check.lean) includes both infima, independent randomization, a finite reduction and a test of the new comparison after clearing the earlier prices. See the [198 reports](../../rescaling/verified/lean.txt) and the [verification record](../../rescaling/review.md).

## Cutoff tests and geometric approximation

[BoundaryPair](Prophet58/BoundaryPair.lean) verifies failures of a sufficient test at 34 and 39 draws, together with the positive adjacent gaps for two selections. [BoundaryComplete](Prophet58/BoundaryComplete.lean) classifies the free test at the estimated cutoff for $k\ge4$ and $4\le M\le17$. It also proves the quantitative bound on the original infima for $1\le M\le17$ and all capacities. The [single charge](Prophet58/MarginOfferSound.lean) handles the exceptional pair with five selections.

[BoundaryGeomBinomial](Prophet58/BoundaryGeomBinomial.lean) gives the finite comparison with the exact binomial term for exhaustion. [BoundaryUnique](Prophet58/BoundaryUnique.lean) verifies the comparison at the unique calibrated cutoff. See the [219 reports](../../cutoff-transitions/verified/lean.txt) and the [scope of the proofs](../../cutoff-transitions/review.md).

## A finite set and local tests for the uniform lower bound

[MarginWindow](Prophet58/MarginWindow.lean) proves a finite equivalence and the strict comparison on the complement. [MarginComplete](Prophet58/MarginComplete.lean) gives explicit alternatives at each pair, with [138 dependency reports](../verified/margins.txt). The [verification guide](MARGINS.md) gives the exact conditions, coverage and replay commands. The local cost estimates use external arithmetic.

## An affine recursion with both budgets

[PolarComplete](Prophet58/PolarComplete.lean) gives a sufficient comparison at the root of the calibrated tree. [PolarOriginal](Prophet58/PolarOriginal.lean) applies it to the original infima for deterministic and independently randomized policies. A single choice of the tree works for all charges and every shorter law.

* [PolarDual](Prophet58/PolarDual.lean) identifies the supremum of the affine values with the uncharged optimum. [PolarTree](Prophet58/PolarTree.lean) realizes the cost on a marked tree.
* [PolarCharge](Prophet58/PolarCharge.lean), [PolarBid](Prophet58/PolarBid.lean) and [PolarValue](Prophet58/PolarValue.lean) handle prices, both directions of the representation and the shape of the charged optimum. [PolarCompact](Prophet58/PolarCompact.lean) and [PolarAttain](Prophet58/PolarAttain.lean) give compactness and simultaneous attainment by an affine function and a policy.
* [PolarFinite](Prophet58/PolarFinite.lean) uses [3,899 integer steps](Prophet58/PolarTable.lean) to verify two examples at cutoff $1/20$. [PolarGaussian](Prophet58/PolarGaussian.lean) compares them with $\sqrt{7/(108\pi)}$.

* [PolarCalibrated](Prophet58/PolarCalibrated.lean) combines [560 more steps](Prophet58/Polar158.lean), an exact [separator test](Prophet58/PolarSeparator.lean) and the original two-choice certificates at 159 and 160 draws. Keeping the budgets and the cutoff without the rest of the calibration gives too large a cost bound.

The [standalone application](../../cutoff-envelope/anc/Check.lean) has [76 dependency reports](../../cutoff-envelope/verified/lean.txt). See the [paper](../../cutoff-envelope/lines.pdf) and [verification record](../../cutoff-envelope/review.md) for the asymptotic results.

## Continuous splitting profiles

[TiltComplete](Prophet58/TiltComplete.lean) fixes a labeled plan before any profile or shorter law is given. Both statements start with the true longer infimum, including the version with independent randomization. The [direct application](../../independent-multipliers/anc/Check.lean) has [42 dependency reports](../../independent-multipliers/verified/lean.txt).

* [TiltLayer](Prophet58/TiltLayer.lean) and [TiltMark](Prophet58/TiltMark.lean) prove the lower envelope comparison, feasibility, masses and prices, including clipped visits.
* [TiltLoss](Prophet58/TiltLoss.lean) gives the least nonnegative debit for the envelope. [TiltReward](Prophet58/TiltReward.lean) integrates the bound for the shorter law.
* [TiltOrder](Prophet58/TiltOrder.lean) gives a sufficient condition for zero debit. [TiltCounter](Prophet58/TiltCounter.lean) proves an exact failure of a moment test at two choices and five draws.

See the [paper](../../independent-multipliers/split.pdf) for the order test on products and the asymptotic optimization [outside Lean](../../independent-multipliers/review.md).

## Deletion with an upper cutoff

[GateComplete](Prophet58/GateComplete.lean) proves nonemptiness and an upper bound for the supremum over admissible expected payoffs, with the action zero allowed. At $k$ selections, the bound is $k^{k+1}e^{-k}/k!$. The [standalone application](../../cutoff-constraints/anc/Check.lean) and [28 reports](../../cutoff-constraints/verified/lean.txt) include that statement and the comparison for marked trees.

* [GateMean](Prophet58/GateMean.lean) differentiates the finite exponential sum. [GateSlope](Prophet58/GateSlope.lean) gives the supporting lines across successive budgets.
* [GateCost](Prophet58/GateCost.lean) applies the local inequality to the original marked tree and treats both stopping boundaries and clipping.

The [preprint](../../cutoff-constraints/gate.pdf) also gives a strict refinement and asymptotic comparisons [outside Lean](../../cutoff-constraints/review.md).

## Uniform lower coefficient

[ReachComplete](Prophet58/ReachComplete.lean) proves the coefficient $1/400$ from [Theorem 1.1](../../uniform-lower-bound/reach.pdf) whenever at least one of $k\le4$, $M\le12$, $k\ge44M$, $D\ge73$ holds, for $N=n+1$, $M=N-k$, $D^2=kM/N$. The original-law statements are `IID.outer_gap`, `IID.outer_seeded` and `IID.two_scaled`. The [application](../../uniform-lower-bound/anc/Check.lean) gives [49 individual reports](../../uniform-lower-bound/verified/lean.txt).

* [ReachPair](Prophet58/ReachPair.lean) pays for both types of visits from one pooled charge. [ReachFew](Prophet58/ReachFew.lean) includes the comparison for the two-choice middle range.
* [ReachWide](Prophet58/ReachWide.lean) combines seven affine grids and [ReachRay](Prophet58/ReachRay.lean) compares the unrestricted cost and the fourth-moment estimate with the required margin. The [encoder](../../uniform-lower-bound/anc/encode.py) checks the seven grids.
* [ReachMono](Prophet58/ReachMono.lean) proves the monotonicity of the amount allowed for the cost in both variables.

The general coefficient also depends on [two computations](../../uniform-lower-bound/verified/) outside Lean. The direct statements need no such computations.

## Long horizons

[Theorem 1.1](../../long-horizons/time.pdf) holds for all capacities whenever the longer horizon is at least 130,000. [ChannelComplete](Prophet58/ChannelComplete.lean) gives the original and seeded estimates, a limit correction and the finite equivalence. The [application](../../long-horizons/anc/Check.lean) has 329 [axiom reports](../../long-horizons/verified/lean.txt).

* [ChannelPower](Prophet58/ChannelPower.lean), [ChannelBill](Prophet58/ChannelBill.lean) and [ChannelCost](Prophet58/ChannelCost.lean) relate the odds prices and potential to the deletion process.
* [ChannelPanel](Prophet58/ChannelPanel.lean) and [ChannelDigits](Prophet58/ChannelDigits.lean) handle interpolation and the packed integer operations. [ChannelData](Prophet58/ChannelData.lean) assembles the thirty certified bands. [ChannelOpposite](Prophet58/ChannelOpposite.lean) demonstrates the defect in a common endpoint shortcut.
* [ChannelLong](Prophet58/ChannelLong.lean) assembles the interior and edge cases. [ChannelLimit](Prophet58/ChannelLimit.lean) gives the passage to the tail infimum.

The [encoder](../../long-horizons/anc/encode.py) compares the data files with the packed input declarations before the project build. The Lean kernel checks the interval tests. The earlier general bounds for the finite remainder are separate.

## Additive comparison and the zero criterion

For $1\le k<n$ and $0\le s\le1$, let $A(s)$ be the largest value of $sP-V$ for known laws on $[0,1]$. Here $P$ is the expected top-$k$ sum and $V$ the optimal online reward. In [RegretComplete](Prophet58/RegretComplete.lean), `IID.difference_minimum` proves an attained virtual minimum equal to $A(s)$ and the equivalence $A(s)=0$ if and only if $s\le v_{k,n}$. The second value uses all nonnegative laws of finite positive mean. `IID.difference_seeded` covers independent private randomness. For $n\ge k+2$, `IID.additive_exact` identifies $A(1)$ with the previous `Virtual.excess`. See the [paper](../../additive-comparison/additive.pdf), [direct applications](../../additive-comparison/anc/Check.lean) and [scope](../../additive-comparison/review.md).

* [RegretLaw](Prophet58/RegretLaw.lean), [RegretSamples](Prophet58/RegretSamples.lean) and [RegretApprox](Prophet58/RegretApprox.lean) handle bounded laws and approximation by admissible finite laws.
* [RegretDual](Prophet58/RegretDual.lean) compares a virtual plan with the sharp objective and proves the supporting inequality.
* [RegretBalance](Prophet58/RegretBalance.lean) and [RegretTree](Prophet58/RegretTree.lean) allocate the combined supply, retain the component after exhaustion and recover a feasible tree satisfying the full family of convex tests.

## Large selection budgets

Write $N=T+1$ and $M=N-k$. For $M\ge13$, `Coin.deletion_cost` proves the unrestricted upper bound $(399/1000)\sqrt{7M/54}$ using finite polynomials. If $k\ge8M$ and either $M\ge57$ or $k\ge8M+640$ in this range, `IID.coin_bound` in [CoinComplete](Prophet58/CoinComplete.lean) proves that $v_{k,T}-v_{k,T+1}>D/(4000MT)$. Use `IID.coin_seeded` for private randomization. See the [direct applications](../../deletion-polynomials/anc/Check.lean), [paper](../../deletion-polynomials/coins.pdf) and [verification record](../../deletion-polynomials/review.md).

* [CoinSector](Prophet58/CoinSector.lean), [CoinLaw](Prophet58/CoinLaw.lean) and [CoinFactor](Prophet58/CoinFactor.lean) give the real zeros and the Bernoulli representation.
* [CoinExtremal](Prophet58/CoinExtremal.lean) and [CoinPremium](Prophet58/CoinPremium.lean) reduce the test to binomial laws and apply the corrected peak estimate.
* [CoinWalk](Prophet58/CoinWalk.lean), [CoinVariance](Prophet58/CoinVariance.lean) and [CoinCost](Prophet58/CoinCost.lean) bound every finite tree by taking arbitrarily fine grids.
* [CoinRegion](Prophet58/CoinRegion.lean) and [CoinTransfer](Prophet58/CoinTransfer.lean) compare with the stopped-moment lower bound and apply the policy transfer.

## Interpolation at two adjacent optimizers

For $1\le k<T$, `IID.crossing` and `IID.crossing_seeded` in [CrossComplete](Prophet58/CrossComplete.lean) give the two finite comparisons for the original infima. Each has a calibrated visit functional, an exact identity and a lower bound on the defect. The reverse inequality includes the weighted energy bound. The [paper](../../sharp-differences/point.pdf) uses these estimates to obtain an asymptotic for individual steps when both budgets grow. That limit is outside the formal proof. See the [application](../../sharp-differences/anc/Check.lean) and [verification record](../../sharp-differences/review.md).

* [CrossVisits](Prophet58/CrossVisits.lean) and [CrossCalibrate](Prophet58/CrossCalibrate.lean) construct the state-dependent sums and their calibration.
* [CrossCall](Prophet58/CrossCall.lean) and [CrossInterp](Prophet58/CrossInterp.lean) retain the Jensen gaps under interpolation in both directions.
* [CrossEnergy](Prophet58/CrossEnergy.lean) and [CrossTransfer](Prophet58/CrossTransfer.lean) give the weighted variance bound and assemble the two comparisons.

## Upper bound for every capacity and horizon

Import `Prophet58.ScoreComplete`. For all integers $1\le k\le T$, `IID.score_upper` gives

$$
v_{k,T}-v_{k,T+1}\le\frac{2}{T}\sqrt{\frac{k}{(T+1)(T+1-k)}} .
$$

The theorem `IID.score_seeded` permits an arbitrary independent random seed. Both statements are unconditional. The inequality gives an upper bound on the drop. See the [direct application](../../uniform-differences/anc/Check.lean), [paper](../../uniform-differences/bounds.pdf) and [verification record](../../uniform-differences/review.md).

* [Score](Prophet58/Score.lean), [ScoreBeta](Prophet58/ScoreBeta.lean) and [ScoreBound](Prophet58/ScoreBound.lean) prove the Bellman and dilation comparisons at the actual optima.
* [ScoreTails](Prophet58/ScoreTails.lean) uses a second perturbation to control the tail of the optimizing integrated quantile. [ScoreWeight](Prophet58/ScoreWeight.lean) converts this into a bound on the prophet reward.
* [ScoreMoment](Prophet58/ScoreMoment.lean), [ScoreInitial](Prophet58/ScoreInitial.lean) and [ScoreSize](Prophet58/ScoreSize.lean) give and combine the scalar estimates. [ScoreComplete](Prophet58/ScoreComplete.lean) covers the single-rejection case and returns to the infima over laws.

## Local extrema at two choices

Import `Prophet58.DifferencePeak`. With $b_n=n(n+1)(v_{2,n}-v_{2,n+1})$, `IID.normalized_extrema` proves $b_5<b_6>b_7>b_8<b_9$ and `IID.normalized_seed` permits any independent private seed. The bounds `IID.low8` and `IID.high6` place $b_8$ below $0.269$ and $b_6$ above $0.276$.

* [DifferenceWitness](Prophet58/DifferenceWitness.lean) certifies the intervals at six horizons. [DifferencePeak](Prophet58/DifferencePeak.lean) compares opposite endpoints and [Check](../../adjacent-differences/anc/Check.lean) expands the original law optimization.
* The limit of these normalized differences and the improved bounds on $\beta_2$ are proved in the [paper](../../adjacent-differences/differences.pdf) outside Lean. [Scope](../../adjacent-differences/review.md)

## A finite comparison for large capacities

Import `Prophet58.VirtualComplete`. Write $D=\sqrt{k(N-k)/N}$ and $E$ for the least expected number of successes after the first $k$ in a binary tree whose pooled cutoffs are dominated by the beta law in convex order. For $1\le k\le N-2$, `IID.virtual_loss` proves $0\le E\le k(1-v_{k,N})\le\min(D/2,E+\sqrt D)$. The statement `IID.virtual_seeded` includes private randomness. The theorem `IID.virtual_change` compares two arbitrary horizons in this range.

* [VirtualTree](Prophet58/VirtualTree.lean), [VirtualTest](Prophet58/VirtualTest.lean) and [VirtualEmbed](Prophet58/VirtualEmbed.lean) define the finite problem and embed the calibrated tree.
* [VirtualPay](Prophet58/VirtualPay.lean), [VirtualSpread](Prophet58/VirtualSpread.lean) and [VirtualBound](Prophet58/VirtualBound.lean) control lost reward at every height.
* [Direct checks](../../gaussian-limit/anc/Check.lean) · [Paper](../../gaussian-limit/limit.pdf) · [Scope](../../gaussian-limit/review.md). The passage to the Brownian problem and the numerical certificates are outside this formalization.

## Comparing individual laws with a common prophet expectation

Import `Prophet58.EnvelopeComplete`. For every $1\le k<n<N$ and every positive radius, `CurveTransfer.simultaneous` constructs a three-point input with perturbation smaller than the radius and a matching output. Every output with the stated mean, expected top-$k$ sum and integrated quantile bound has larger online reward. `CurveTransfer.actual` gives the strict ratio inequality with private randomness. `CurveTransfer.no_map` rules out a universal comparison subject to these constraints.

* [EnvelopeRun](Prophet58/EnvelopeRun.lean) and [EnvelopeSeparation](Prophet58/EnvelopeSeparation.lean) give the longer policy and the reward bound.
* [EnvelopeRoot](Prophet58/EnvelopeRoot.lean), [EnvelopeOutput](Prophet58/EnvelopeOutput.lean) and [EnvelopeWitness](Prophet58/EnvelopeWitness.lean) supply the intermediate value argument and the law.
* [Application](../../individual-laws/anc/Check.lean) · [Paper](../../individual-laws/transport.pdf) · [Scope and checks](../../individual-laws/review.md). The asymptotic analysis and the beta transformations are outside this formalization.

## Stopped moment and a uniform dual transfer

Import `Prophet58.MomentComplete`. For $k,M\ge4$ and $N=k+M$, let $D=\sqrt{kM/N}$, $d=D/M$ and $e=D/k$. Then `IID.moment_loss` and `IID.moment_seeded` prove

$$
k(1-v_{k,N})>D(0.15265+0.1175e-0.015e^2-0.1de-0.103d^2).
$$

* [MomentPoly](Prophet58/MomentPoly.lean) and [MomentEdge](Prophet58/MomentEdge.lean) use the signed remainder of a fourth-degree polynomial. [MomentJet](Prophet58/MomentJet.lean), [MomentInverse](Prophet58/MomentInverse.lean) and [MomentSound](Prophet58/MomentSound.lean) justify the two-variable estimates. [MomentData](Prophet58/MomentData.lean) proves the subdivision test. [MomentDomain](Prophet58/MomentDomain.lean) covers the entire closed parameter region. [MomentLoss](Prophet58/MomentLoss.lean) applies the estimate to the longer infimum.
* [DualOriginal](Prophet58/DualOriginal.lean) supplies the supporting lines from the Bellman table. [DualLayers](Prophet58/DualLayers.lean), [DualIntegrate](Prophet58/DualIntegrate.lean) and [DualExact](Prophet58/DualExact.lean) bound the same intermediate quantity from below and above. [DualProduct](Prophet58/DualProduct.lean) proves `IID.dual_every_law`. Each history has one incoming correction, and the same tree is used for all laws and independent seeds.
* [MomentComplete](Prophet58/MomentComplete.lean) also gives the strict law-by-law deletion estimate. The [standalone application](../../stopped-moment/anc/Check.lean) uses the suprema over adapted decisions directly. The $23/20000$ bound on the adjacent infima in the [paper](../../stopped-moment/moment.pdf) combines this analysis with the separate general cost computations.

## Construction of the calibrated schedule

The Lean proof groups all visits in a forced suffix into one constant line, dividing the remaining value by the length of the suffix. This avoids indexing individual forced transitions.

1. [Threshold](Prophet58/Threshold.lean), [Strict](Prophet58/Strict.lean), [Cells](Prophet58/Cells.lean), [Supply](Prophet58/Supply.lean) and [Optimum](Prophet58/Optimum.lean) replace a separator by a monotone Bellman table. Maximization over bounded tables gives the inequality for arbitrary signed tables. [Trial](Prophet58/Trial.lean) and [Locus](Prophet58/Locus.lean) rule out a constant integrated quantile.
2. [PositiveExtension](Prophet58/PositiveExtension.lean) and [Balance](Prophet58/Balance.lean) extend a positive linear functional on arrays of continuous functions. Its value on the array of Bellman lines is fixed by the root. [Represent](Prophet58/Represent.lean) applies the Riesz–Markov–Kakutani theorem on $[0,1]$ to obtain probability measures on the label space.
3. [Contacts](Prophet58/Contacts.lean) and [Support](Prophet58/Support.lean) prove complementary slackness and separate interior labels from forced labels. [Origination](Prophet58/Origination.lean) evaluates the pooled measure on arbitrary continuous tests by applying the balance identity to the table of future test rewards.
4. [LayerPay](Prophet58/LayerPay.lean) proves the lower bound for every law. [Empirical](Prophet58/Empirical.lean), [Staircase](Prophet58/Staircase.lean) and [Sharp](Prophet58/Sharp.lean) give matching upper bounds in the limit by ordinary finite laws. Resetting the first grid value to zero allows the first atom to carry a positive intercept.

This establishes the calibrated input used for the comparison. The separate interval partition bound and the one-rejection polynomial in the [companion manuscript](../../threshold-duality/) are outside these formal statements.

## Transfer and numerical scope

[Beta](Prophet58/Beta.lean), [Capped](Prophet58/Capped.lean), [Density](Prophet58/Density.lean), [Slice](Prophet58/Slice.lean) and [Labels](Prophet58/Labels.lean) verify the integrated split and label identities. [Tree](Prophet58/Tree.lean), [Feedback](Prophet58/Feedback.lean), [Simulation](Prophet58/Simulation.lean) and [Transfer](Prophet58/Transfer.lean) implement the history-dependent comparison. [Entropy](Prophet58/Entropy.lean), [Information](Prophet58/Information.lean), [Reference](Prophet58/Reference.lean) and [Pricing](Prophet58/Pricing.lean) supply the entropy, finite reference sum and payment arguments.

[Grid](Prophet58/Grid.lean), [Knots](Prophet58/Knots.lean), [Triangle](Prophet58/Triangle.lean), [Bernstein](Prophet58/Bernstein.lean) and [Spline](Prophet58/Spline.lean) verify local mathematical lemmas. [Coverage](Prophet58/Coverage.lean) proves `Ledger.tables` for every actual $k\ge1,M\ge2$ from [17,835 rectangle rows](Prophet58/LedgerData.lean) and [58 region rows](Prophet58/RegionData.lean), including unbounded ranges. [LedgerMath](Prophet58/LedgerMath.lean) relates the integer tests to real inequalities involving square roots.

The kernel verifies the cover and the required normalized margin of $0.001$ for the supplied rows. The five stronger rounded minima are reported separately by the arithmetic checks in the [verification record](../review.md). Validating their meaning as bounds on the stopped moment, the payment, the Bellman envelope and the spline errors requires the [preprint](../monotonicity.pdf) and [ancillary programs](../anc/). In particular, `priced_transfer` is an implication from local estimates. The table coverage theorem on its own does not instantiate those estimates.
