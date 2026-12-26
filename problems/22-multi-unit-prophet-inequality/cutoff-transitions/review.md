# Verification of the cutoff thresholds

## Interpretation

[ORdős 58](https://ordos-problems.github.io/problems/kunit-prophet-iid-monotonicity-in-T.html) concerns two separately minimized ratios. In the [paper](cutoffs.pdf) the true calibrated cutoff is determined at the longer infimum by a binomial tail equation. The two-choice test bounds the cost for **every** strategy with the given budgets and cutoff. That larger class may admit an expensive strategy even when a calibrated policy has small cost. The [two-choice comparison](../two-choice-kernel/) and the [general quantitative result](../uniform-lower-bound/) address the original infima.

The second test replaces the loss by the [stopped-moment bound](../stopped-moment/) and allows all finite selection budgets in the auxiliary problem. There is no claim that success of either test is necessary. In particular the test with an estimated cutoff has a different domain and different thresholds.

[Jiang, Ma and Zhang](https://doi.org/10.1287/moor.2023.0221) characterize finite ratios by simultaneous coverage. [Fang](https://hexagonmath.org/pdf/2612.00548v1) compares the two-choice values to their limit. The earlier [cutoff constraint](../cutoff-constraints/) gives eventual failure for fixed capacity, and the [affine recursion](../cutoff-envelope/) gives a two-choice obstruction at 160 draws and the uniform limiting profile for unrestricted cutoffs. The present calculation finds the two exact thresholds, compares geometric controls at finite budgets and localizes the failures of the estimated-cutoff test. A literature search cannot establish priority.

## Numerical evidence

The [replay](anc/replay.sh) runs without downloading data. Its [summary](verified/combine.txt) requires the full ranges and the direction of each comparison. The independent implementations of the upper comparison use the same trial arrays and analytic interpolation lemma. The algorithms for prices, powers and evaluation of a quadratic differ.

* The [ordinary-law calculation](anc/ordinary.py) checks the bounds for the two original infima using 36 finite laws and 89 policies. The [price calculation](anc/prices.py) and [C++ test](anc/upper_pair.cpp) give upper comparisons at 35 horizons. The [alternative calculation](anc/alternate.py) checks the same horizons and its own cutoffs with integer arithmetic. The [lower policies](anc/two.py) give the opposite comparisons. The infinite tail follows from the pivotal-decision bound in the paper.
* The [grid calculation](anc/upper.py) checks 79 intervals covering 3,276 finite pairs in 328,837 steps. The [lower lines and policies](anc/lower.py) give 992 opposite comparisons using 49 groups of lines and a separate pivotal estimate. All four exceptional pairs are included. An additional calculation in the paper covers unbounded capacities and rejection budgets.
* The [scalar program](anc/scalars.py) checks rational enclosures for the constants used in the proof. The [negative controls](audit/negative.py) challenge the actual sign, range, price and coverage checks, including a missing final witness. [All eighteen](verified/negative.txt) were rejected.

The arithmetic was rerun after changes to the cutoff checks and constants. A further run from the extracted final source archive reproduced the [nine numerical outputs](verified/). The C++ replay enabled the signed-overflow and shift checks. The bounds on intermediate products are in the verification section of the paper.

## Independent review

Ten internal Codex readings used pinned inputs and fresh contexts. The first readings examined the price inversion, the upper panels, the pivotal decisions and the interval coverage. The reviews prompted explicit tests of the last cutoff tick and additional checks of the two implementations. Further readings examined the finite geometric budget, coupling, asymptotic transition, explicit constant and formal statements. The proof now distinguishes exhaustion in a process continued after clipping from exhaustion before clipping. In particular the binomial probability is exact for the continued process and gives an upper bound for the process stopped at clipping. The final reader independently counted 3,276 pairs and 328,837 grid positions, verified the 79 binomial inequalities, and checked the payoffs at both transition horizons. The direct application used the compiled project after comparing every imported proof source with its archived copy. It reported 93 declarations without axioms and 126 with only standard axioms.

## Lean scope

The [application](anc/Check.lean) checks nine direct statements and 210 library theorems. The [record](verified/lean.txt) allows only propositional extensionality, classical choice and quotient soundness. [Application controls](verified/pin.txt) check each direct name and a change preserving every name. [Input controls](verified/sources.txt) check a missing module and a one-byte alteration. The [encoder](anc/encode.py) reconstructs [27 modules](verified/encode.txt).

1. [BoundaryPair](../monotonicity/lean/Prophet58/BoundaryPair.lean) verifies the true-cutoff failures for the quantitative test at 34 draws and the strict test at 39, together with strict gaps at the original infima.
2. [BoundaryComplete](../monotonicity/lean/Prophet58/BoundaryComplete.lean) classifies the estimated-cutoff test for $k\ge4$ and $4\le M\le17$. The formal criterion quantifies over all cutoffs satisfying the one-sided binomial inequality and over every finite selection budget. It also verifies the $1/400$ comparison for the original deterministic and independently seeded infima when $1\le M\le17$. This uses the [charged grid](../monotonicity/lean/Prophet58/BoundaryDebit.lean) for $(5,17)$.
3. [BoundaryGeomBinomial](../monotonicity/lean/Prophet58/BoundaryGeomBinomial.lean) gives the upper and lower bounds with the binomial exhaustion term. [BoundaryGeomBound](../monotonicity/lean/Prophet58/BoundaryGeomBound.lean) also takes the supremum over selection budgets. [BoundaryUnique](../monotonicity/lean/Prophet58/BoundaryUnique.lean) proves uniqueness of the calibrated separator and uses the geometric upper estimate for both signs of the comparison.

The entire two-choice classification, persistence beyond 17 rejections, the compound Poisson bound with constant three and the transition asymptotics use mathematical arguments outside Lean. The latter localize the first failure and last success. They leave open the number of changes of sign in the resulting interval.

## Publication checks

Two separate archive extractions and three pdfLaTeX passes on each gave identical 29-page PDFs. Every page was inspected, using byte comparisons for unchanged renderings. The final logs have no warnings or box diagnostics. The 576-file archive includes 555 local Lean proof modules. The [archive generator](audit/package.py) checks the source inventory.

| File | SHA-256 |
| --- | --- |
| `cutoffs.tex` | `892c3e1681ceb4ab9267ed5aa8cea0784f9bc47d6919f733e324c9b2458e6719` |
| `cutoffs.pdf` | `7543f75fa37534ce0ed01b059d088880ea4bde60d173a172d3c733d6b76c8a46` |
| `arxiv.tar.gz` | `a8af2a0b2bba1284b0a530b1190f37bba10bedbe47a05a9995cf3b3a9e96b829` |

## Contributions

Nazeeh Abdul-Hadi selected the problem, specified the known-law model, directed the two-choice investigation and required a uniform transfer, the shared dual correction, exact tests, independent review, formalization and a reproducible publication package. OpenAI Codex developed the arguments and implementations, wrote the manuscript, carried out the computations and conducted internal reviews in separate contexts. The article has not been submitted to arXiv or externally refereed.
