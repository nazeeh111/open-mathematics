# Verification of the additive comparison

## Model and prior results

In the [original problem](../) the law is known and may be chosen independently for each horizon. The ratio uses the infimum over all nonnegative i.i.d. laws with finite strictly positive mean. For the additive gap the rewards lie in $[0,1]$ and the zero law is allowed. The sharp support function for the latter model detects the unrestricted ratio as the last weight where the support function vanishes. Section 2 gives a quantitative compression of an ordinary law into the unit interval.

* [Hill and Kertz](https://www.jstor.org/stable/2243434) and [Kertz](https://www.sciencedirect.com/science/article/pii/0047259X86900953) study the one-selection comparison, including the bounded difference and the prophet region. The [authors' archive](https://digitalcommons.calpoly.edu/rgp_rsr/62/) confirms the first publication. [Jiang, Ma and Zhang](https://doi.org/10.1287/moor.2023.0221) give a simultaneous coverage formulation for several slots. [Brustle, Perez-Salazar and Verdugo](https://doi.org/10.1287/moor.2024.0413) use threshold distributions.
* The [earlier threshold dual](../threshold-duality/) uses all live visits. Here the virtual count continues at exhausted visits. At weight one the new identity identifies the [virtual minimum](../gaussian-limit/limit.pdf) with the sharp bounded additive gap, including attainment. The earlier comparison gave an error at most $\sqrt D$ against the worst relative loss multiplied by $k$.
* The new finite estimate and its limiting coefficient use the [Brownian constant](../gaussian-limit/) and [limiting quantile](../reward-profiles/). The estimate for a single additive step needs an additional proof. It applies the [price crossing analysis](../sharp-differences/) after estimating the mean of a bounded additive optimizer and accounting for the contribution after exhaustion.
* The [fixed-rejection limit](../near-capacity/fixed-rejections.md) and the finite [complement argument](../near-capacity/three-rejections/diagonal.pdf) predate this paper. Section 7 proves the limiting comparison and uses the all-horizon [lower](../stopped-moment/) and [upper](../uniform-differences/) estimates to compare all successive additive Poisson constants. Their leading difference also follows from the ratio limit for two growing budgets by a diagonal choice.

The search included bounded difference inequalities, multi-choice additive loss, prophet regions and stopping-value comparisons. I found no previous identification of the multi-unit virtual excess with the exact additive gap, or the stated discrepancy and individual additive step asymptotics. This is a search result with limited coverage. See the [status record](../status.md) for the distinct original question.

## Independent verification

Four Codex readers in separate fresh contexts examined fixed copies of the paper and proof inputs. The readings covered the finite comparison, the two-endpoint estimates, the comparison of neighboring horizons and the Poisson and arithmetic arguments. These were bounded internal AI reviews. No material mathematical discrepancy was reported. There has been no external review of this paper in this investigation.

* The first reading prompted explicit support restrictions on two uses of the bound $P\le k$. In the two-draw illustration, taking $s=9/10$ gives cutoff endpoints $7/72,47/72$ and the reward $h=7/32$. The elementary gap is $49/5760$.
* For the estimate close to exhaustion I checked the conditional thinning with the original uniforms. Conditional on the subsequent hits at cutoff $a$, the successful ranks are independent uniforms on $[0,a]$. The probability of losing all hits is at most $e$ on the stated event for large $D$. The twelfth moment and truncation at $e^{-5/12}$ give the integrable estimate even for strongly unequal budgets.
* The third reader flagged the start of the forward process. The local price limit now explicitly continues to time one and beyond by the same Bellman recursion. The two neighboring comparisons have an extra nonnegative term on exhausted visits. Both directions are needed for equality of the limiting bounds.

## Finite checks

The [primary calculation](anc/check.py) uses exact rational cutoff policies and finite laws. Its [ratio calculation](anc/ratios.py) extends the [previous trials](../sharp-differences/anc/laws.py) to three draws. An upper tangent to the concave expected capped count on each interval certifies the policy bound. For the opposite inequality the two recursions use the proposed law's exact atoms and binomial layer probabilities. The [outputs](verified/check.txt) enclose each original ratio in an interval of length $10^{-8}$ and each additive optimum in an interval of length $10^{-10}$.

The [second implementation](audit/independent.py) enumerates reward words and maximizes integer sums over prefix choices at each Bellman update. The rare atom in this check has probability $10^{-12}$, compared with $10^{-14}$ in the primary check. To certify a whole interval of coverage, the Bernstein coefficient of order $j$ on $[l,r]$ uses $j$ Bernoulli trials of probability $r$ and the remaining trials of probability $l$. Randomizing each trial's endpoint independently gives the binomial law at the interpolated probability. The check subdivides until all coefficients have the required sign. It tests margins strictly inside the printed ratio and additive endpoints by $10^{-12}$ and $10^{-13}$ respectively. The [independent record](verified/independent.txt) covers 131 intervals for the ratio and 197 for the additive gap.

For two selections, the scaled discrepancy $(C-A)n/(n-2)$ lies between $0.165249$ and $0.165250$ at three draws, between $0.154909$ and $0.154910$ at four, and between $0.155669$ and $0.155670$ at five. Its strict local minimum concerns this additional statistic. The ratio itself decreases at both steps.

## Lean scope

[RegretComplete](../monotonicity/lean/Prophet58/RegretComplete.lean) and the [direct applications](anc/Check.lean) give an attained minimum under convex order for every $1\le k<n$ and $0\le s\le1$. They expand the admissible laws, top-$k$ sum and optimal online rewards in the product model and include an independent private seed. The criterion tests the unrestricted infimum even though the additive functional uses unit-interval laws. For $n\ge k+2$ the unweighted minimum coincides with the [previously defined excess](../monotonicity/lean/Prophet58/VirtualComplete.lean).

The [64 individual reports](verified/lean.txt) cover 58 new declarations in seven modules, four earlier declarations and both direct applications. They use only propositional extensionality, classical choice and quotient soundness. The [integrity tests](verified/pin.txt) check omission, substitution and alteration of the applications. The pinned real project and the archive agree on all 87 imported local source modules.

The exact pooled probability measure version, asymptotics, Poisson limit and rational tests are separate mathematical and computational arguments. There is no effective threshold here for the sign of all bounded additive steps.

A fifth Codex reader traced both direct applications through the product model, checked the support restriction for bounded laws and examined the distinct case $n=k+1$. The formal statement for the binary plans covers the zero law and independent randomization. The reader observed that the output of the direct application alone could not identify the build. A separate build from the source archive used the pinned external dependencies and rebuilt every local module. The transcript from the Lean version through the verification of all 64 reports matched the project application byte for byte. The SHA-256 digest of this common transcript is `49136be71d6ed72d3f2c20f03324a2b3b65a461f17cf3288bf0f7ecded006ba2`.

## Publication files

Two fresh extractions of the 96-file package were each compiled by three passes of pdfLaTeX with shell escape disabled. The resulting 21-page PDFs were byte-identical. Every page was inspected in rendered form, with byte comparisons for pages previously inspected. The final logs contain no warnings or box diagnostics.

| File | SHA-256 |
| --- | --- |
| `additive.tex` | `1afd59ee37ddfa1989938f10e9874d24e3064b89017289ae43a8b2b522fe4288` |
| `additive.pdf` | `191f8132528f31c4972563958e1b358b103caedae37c871285918fa7dc962fcd` |
| `arxiv.tar.gz` | `e0b193dd55850cfbbad46cf995d14a2f0ab801e7939312d9475276406dbbd9ae` |

## Contributions

Nazeeh Abdul-Hadi selected the problem, specified the known-law model, directed the two-choice investigation and required a uniform transfer, the shared dual correction, exact tests, independent review, formalization and a reproducible publication package. OpenAI Codex developed the arguments and implementations, wrote the manuscript, carried out the computations and conducted internal reviews in separate contexts. The article has not been submitted to arXiv or externally refereed.
