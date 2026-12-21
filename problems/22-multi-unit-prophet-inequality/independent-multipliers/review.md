# Verification of the multiplier comparison

## Model and previous results

The [paper](split.pdf) uses the known-law model of [ORdős Problem 58](https://github.com/ordos-problems/ordos-problems.github.io/blob/main/api/problems/kunit-prophet-iid-monotonicity-in-T.json). For each horizon the supremum over online policies is taken for the given law before the infimum over eligible laws. The denominator is the expectation of the sum of the top $k$ observations. The [dual](../threshold-duality/) supplies the longer tree. The [deletion comparison](../monotonicity/) and [cutoff analysis](../cutoff-constraints/) use a beta multiplier. The new paper allows a different law, kept independent of the label and common to all visits.

The comparison gives a sufficient bound on the difference of the infima. The exact two-choice failure is a failure of a proposed layer test. The infima themselves satisfy the [strict two-choice comparison](../two-choice-kernel/). The [sharp one-step asymptotic](../sharp-differences/) is used to measure the gap left by the optimized comparison.

The earlier [odds calculation](../extremal/beta-potentials/odds-transport/) uses a multiplier on survival odds weighted by the mean of a physical reward layer. The new transform concerns inverse label odds under size bias by the label. [Pomatto, Strack and Tamuz](https://arxiv.org/abs/1807.06927) treat addition of independent noise. [Yu](https://arxiv.org/abs/0909.4570) studies mixture orders including gamma scale mixtures. Those papers have different order problems. The literature check found no prior result with the same finite test, recovery classes and optimized cost for this prophet transfer. A search cannot establish priority.

## Mathematical checks

The initial checks were independent Codex readings of fixed inputs, without the prior conversation. They are internal reviews.

1. The finite comparison reader checked the common binary history, both clipping cases, the forced surplus, size bias and the transform. The reader tested 558 interior histories and 7,812 layer comparisons and recovered the two-choice shortfall by rational integration. The second-moment bound now includes $k=1$ by first cancelling a moment of order strictly below two.
2. The recovery reader checked the compact support argument at bounded $k/M$, the correction to the stop-loss function for unbounded $k/M$ and the tail condition. The calculation for an atom of size $M$ at probability proportional to $D/M^2$ is included after Theorem 9.1.
3. The probability reader checked the signed count, projection to the Brownian optimizer, quadratic expenditure and the exhaustion event. A transient calculation tested 504,743 positive-probability paths, and a separate example at $(k,M)=(2,4094)$ exercised the zero decision with nonunique first-row mass. The revised monotonicity proof uses a deterministic shift of Wiener paths and avoids an indirect dependence on a density estimate.
4. The optimization reader checked the variational inequalities, the third moment of the minimizing law, the sign of the perturbation and both programs. The revised proof bounds the quadratic remainder and gives an explicit range of perturbation sizes.

Two further readings checked the Wiener shift, the random last zero, the endpoint moment argument, the boundary atom and the explicit remainder. The confirmed improvement is for $\sigma$ and **twice** $\zeta$. No threshold for improvement at finite budgets is claimed.

The [first calculation](anc/check.py) sums capped binomial counts. The [second](anc/alternate.py) integrates the two beta densities and separately integrates the stop-loss difference against the curvature kernel. The two evaluations in the latter calculation agree on 39 rational layers. The programs use different series and rational bounds to enclose the root of the energy equation, the cost and the gain from the perturbation. Their [first](verified/check.txt) and [second](verified/alternate.txt) outputs include the checks of the constant-removal law on 735 layers.

## Lean verification

The [original and seeded applications](../monotonicity/lean/Prophet58/TiltComplete.lean) use the product measure, the supremum over policy rewards and the exact top-$k$ statistic. In both models the library first supplies a calibrated plan. The [plan and matching relation](../monotonicity/lean/Prophet58/TiltMark.lean) preserve all conditional selection rates, both continuations, the unused count and the deficit on a forced suffix. The suffix uses a pooled label measure. The posterior masses and costs may depend on the profile. The lower envelope is the infimum over row fractions $u\in[0,1]$. The debit is the least nonnegative number that covers the shortfall in that envelope per unit of tail probability. The proof allows a negative net gain and keeps both signs when dividing by the shorter benchmark.

The [standalone check](anc/Check.lean) proves existence and also the universal comparison for every calibrated plan and every continuous profile with the specified range and endpoints. This is verified for both the ordinary and the independently seeded infima. A marked tree is obtained before quantifying over shorter laws. The [42 reports](verified/lean.txt) include those two results, the failed moment test and 39 library theorems. Only propositional extensionality, classical choice and quotient soundness are allowed. The [application checks](verified/pin.txt) reject removal or substitution of each direct result and a change preserving all names. The [source checks](verified/sources.txt) reject an omitted module and a one-byte change. A separate archive build rebuilt the 77 local proof modules with the pinned dependencies. The final revision added the universal seeded application. We compared all 86 files against the earlier extraction. Only the standalone application and its verifier changed. The final extracted package passed with the rebuilt library, and its application transcript matched the project transcript byte for byte. Its SHA-256 digest is `40981eb316aac48c1c091e69ace6ff139183bb5b789705684193a01c98f2c46c`.

The connection between sorted multiplier laws and the continuous lower envelope, the exact convex order criterion, the Brownian and variational arguments and the asymptotic results use mathematical proofs outside Lean.

## Publication files

Two independent extractions with three pdfLaTeX passes on each gave identical 24-page PDFs. Every rendered page was inspected, using byte comparisons for unchanged renderings. The final logs contain no warnings or box diagnostics. The 86-file archive contains the amsart manuscript, two arithmetic programs, the verification script and application, and the project with 77 local Lean modules.

| File | SHA-256 |
| --- | --- |
| `split.tex` | `705247c27b3f1b9e4133843e2568ecce7b0cd95966caffe1bf2ed42244a9c5f6` |
| `split.pdf` | `e621b30df9ba0c5c9d57e85e605b283b130795b9750a01e000d283ac28d7c993` |
| `arxiv.tar.gz` | `e1b44c79ebe25f7608804716e03ef743047ae347f6216bd8bb97bc18e7a21963` |

## Contributions

Nazeeh Abdul-Hadi selected the problem, specified the known-law model, directed the two-choice investigation and required a uniform transfer, the shared dual correction, exact tests, independent review, formalization and a reproducible publication package. OpenAI Codex developed the arguments and implementations, wrote the manuscript, carried out the computations and conducted internal reviews in separate contexts. The article has not been submitted to arXiv or externally refereed.
