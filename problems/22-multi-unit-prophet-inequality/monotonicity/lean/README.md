# Lean 4 verification of the horizon comparison

The project verifies the reduction to local numerical estimates over the actual infimum of reward ratios. It also verifies all parameter coverage and the arithmetic comparisons of the output tables. **The full adjacent inequality still uses the analytic and numerical arguments in the paper.** This directory contains no claim of an end-to-end kernel proof of that inequality.

The [first three steps](../../early-steps/) are proved end to end at every capacity. Their proofs are independent of the numerical estimates and output tables used for later steps.

## Run

Use Lean 4.19.0 and the committed [Lake manifest](lake-manifest.json). Mathlib is pinned at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The ordinary Mathlib cache can be used. Run from this directory.

```sh
sh verify.sh
```

The script regenerates both Lean data files from the archived scalar outputs and compares them byte for byte with the committed files. It builds the library, checks [the acceptance file](Acceptance.lean), and rejects axiom reports containing anything outside `propext`, `Classical.choice` and `Quot.sound`. No problem-specific postulates, proof holes or native decision axioms are used. The table proofs use `decide +kernel`. The input integers are definitions. The script does not run the C++ computations that generated them.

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
