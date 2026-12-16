# Verification of the large-budget comparison

## Claims and hypotheses

[Theorem 1.1](bulk.pdf) applies to $1\le k\le T$ with $k(T+1-k)\ge10^8(T+1)$. There is no restriction on the relative sizes of the selection and rejection budgets. The comparison uses a different infimum at each horizon. The law is known to the policy, nonnegative and i.i.d., and has finite positive mean. All rewards are expectations. The unrestricted comparison has its own [paper](../monotonicity/monotonicity.pdf) and [verification record](../monotonicity/review.md).

[Theorem 1.2](bulk.pdf) applies along any sequence where $k$ and $T+1-k$ both diverge. It is a lower bound on a limit inferior. The argument uses the asymptotic loss estimate from the [earlier paper](../growing-budgets/transfer.pdf). The stronger asymptotic coefficient is outside the formal proof. The best finite and asymptotic constants remain undetermined.

## Review and changes

Two internal Codex readers independently examined the same frozen source packet in fresh contexts. The mathematical reader checked the transfer, the boundary sums, the concavity argument, the conditional probabilities and the asymptotic estimates. The formal reader traced the hypotheses through the product experiment, the deletion cost, the parameter conversions and the summation. Both checked the two Python calculations. Their readings identified no error affecting the bounds. Neither reading constituted external peer review or a kernel build.

The readers identified two changes for the release. The preprint now specifies that the subset maximum in the formal definition uses exactly $k$ indices. This equals the maximum over at most $k$ indices because the observations are nonnegative. The [package builder](audit/package.py) now checks the [complete Lean inventory](audit/lean.sha256) when run in either the review tree or the published repository. This prevents the default invocation from substituting a different set of project sources.

## Formal statements

The [pinned project](../monotonicity/lean/) uses Lean 4.19.0 and Mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Its [acceptance record at the large-budget revision](https://github.com/nazeeh111/open-mathematics/blob/e47d0f0d9423c17c1acdc84029e6d9897de493c9/problems/22-multi-unit-prophet-inequality/monotonicity/verified/lean.txt) includes 256 axiom reports. The [archive application](anc/Check.lean) has [42 reports](verified/lean.txt). The permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`. There are no problem-specific postulates or proof holes.

* [BulkComplete](../monotonicity/lean/Prophet58/BulkComplete.lean) uses the exact integer condition on the budgets, cast to real numbers. Theorems `IID.bulk_explicit` and `IID.bulk_gap` prove both estimates for an adjacent pair. Theorems `IID.bulk_seeded` and `IID.bulk_decreasing` cover private randomness and strict decrease. Theorem `IID.bulk_limit` gives strict decrease of the whole tail, convergence and the strict correction with the rejection factor. The [application](anc/Check.lean) uses the supremum over measurable acceptance events and the expected maximum of subset sums in the product experiment.
* The Gaussian proof uses a finite Taylor lower bound at the endpoint and an analytic curvature inequality in [BulkNormal](../monotonicity/lean/Prophet58/BulkNormal.lean) and [BulkGaussian](../monotonicity/lean/Prophet58/BulkGaussian.lean). Its derivation does not use the 400 coefficients. The alternative theorem `IID.bulk_rational` uses [BulkData](../monotonicity/lean/Prophet58/BulkData.lean) and a kernel proof of the integer tests. The [generator](anc/spline.py) reconstructs the declaration and checks the curvature inequalities by direct sums. The [endpoint](verified/spline.txt) is exactly $208692503391217/80000000000000000$. The smallest integer slack is $411781118597456$.
* The [telescoping bound](../monotonicity/lean/Prophet58/BulkEdge.lean) covers both stopped tails. The [probability estimate](../monotonicity/lean/Prophet58/BulkWalk.lean) and [integrated price](../monotonicity/lean/Prophet58/BulkPool.lean) apply to the same tree. The [finite comparison](../monotonicity/lean/Prophet58/BulkMargin.lean) uses neither the asymptotic distributional limits nor the earlier rectangle and spline certificates.

## Asymptotic calculation

The [original computation](../growing-budgets/lower.py) gives a [lower bound](verified/previous.txt) of $0.155158080510$. The [new computation](anc/limit.py) uses a uniform subdivision, positive series for the two Gaussian functions and a separate threshold at each midpoint. The [241 intervals](verified/limit.txt), including the infinite tail, give $0.333419128707$ as a lower bound on the first moment term and $0.178242014927$ as an upper bound on the coupling term. The difference is at least $0.155177113780$. Both methods justify using $0.15515$. The other term $\sqrt{7/(108\pi)}$ is less than $0.143636$. The two exact calculations give the strict lower bound $0.0115$ in the preprint.

## Publication files

The [archive](arxiv.tar.gz) contains the [amsart manuscript](bulk.tex) and 109 ancillary files. Two clean extractions with three pdfLaTeX passes each and shell escape disabled produced byte-identical copies of the [16-page paper](bulk.pdf). Every rendered page was visually inspected, including after layout changes. The final builds have no warnings or box diagnostics.

| File | SHA-256 |
| --- | --- |
| `bulk.tex` | `71e52905962ec1d2dfedbd38a2d06fceabf892f8b3ae29324158aab10757ae27` |
| `bulk.pdf` | `722f96957454818391efd10a054af2443bda2defd13e6261dac6aba6f85901a4` |
| `arxiv.tar.gz` | `93a60f85a0ae7ffa624e687b89719842ec0469b08465eacefd3d8e6cde21cc51` |

## Contributions

Nazeeh Abdul-Hadi selected ORdős 58, specified the known-law model, set the order of the investigation and required the shared-separator argument, a uniform transfer, exact comparisons and independent verification. He directed the formalization and publication work. OpenAI Codex developed the proofs and implementations, prepared the manuscript and conducted the internal reviews in separate contexts. This preprint has not been submitted to arXiv or externally refereed.
