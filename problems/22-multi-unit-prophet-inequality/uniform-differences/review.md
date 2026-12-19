# Verification of the uniform upper estimate

## Question and scope

[Problem 58](https://github.com/ordos-problems/ordos-problems.github.io/blob/3725a069dd8646288b92a6d29604a254f77c74fc/api/problems/kunit-prophet-iid-monotonicity-in-T.json) asks about the two separate infima over known nonnegative i.i.d. laws of finite positive mean. Both payoffs are expectations. The [preprint](bounds.pdf) bounds a single decrement from above at every capacity and horizon. It uses the [exact threshold dual](../threshold-duality/) and a lower estimate on $k(1-v_{k,N})$ from the [stopped-moment analysis](../stopped-moment/).

[Jiang, Ma and Zhang](https://doi.org/10.1287/moor.2023.0221) give a finite coverage optimization. [Brustle, Perez-Salazar and Verdugo](https://doi.org/10.1287/moor.2024.0413) give a threshold program. [Fang](https://hexagonmath.org/pdf/2612.00548v1) studies two choices and the infinite-horizon limit. The previous [fixed-capacity comparison](../thinning-variation/) allows its constant to depend on capacity. The [large-capacity asymptotic](../gaussian-limit/) controls averages of adjacent differences. Its remainder alone does not bound a single step on the scale of Theorem 1.1. I found no earlier uniform upper estimate of this order in the [sources searched](../status.md).

## Independent checks

Three internal Codex readings in separate contexts covered the threshold comparison, normalization and finite tests, and the stopped argument. They checked the direction at the shorter infimum, all boundary cases, the fourth-moment inequalities, and the contribution of unused slots at the stopping time. A fourth reading compared the direct Lean statements and reports with the problem and the proof sources. The abstract specifies the range explicitly. The arithmetic verifier labels its input intervals as bounds on scaled differences. The source describes the optimizer as a dual optimizer, which allows credit at zero even if the infimum over ordinary laws is unattained.

* [Rational arithmetic](anc/verify.py) checks the online recursion on the breakpoints of each trial function, the prophet using binomial sums, all four rows of bounds for the normalization, and the one-choice tail at $N=32$. The [output](verified/primary.txt) includes the zero second margin permitted in the second row.
* [An independent calculation](audit/ordinary.py) uses ordinary four-value laws. It optimizes after seeing each possible draw and sums over histograms for the prophet. The [results](verified/ordinary.txt) give the same four strict starting bounds.
* The comparison $G_{2,7}<G_{2,8}>G_{2,9}<G_{2,10}$ squares the endpoints of positive intervals for $10^5 b_n$ from the [two-choice calculation](../adjacent-differences/). Each comes from separate lower and upper bounds at two horizons. The [Lean proof of the intervals](../monotonicity/lean/Prophet58/DifferencePeak.lean) is available separately. A reader also recovered the intervals using fresh rational partitions.

## Formal coverage

[ScoreComplete](../monotonicity/lean/Prophet58/ScoreComplete.lean) proves the finite upper bound for all $1\le k\le T$. The [application](anc/Check.lean) expands both infima into suprema over causal rules and integrals of the realized maximum over subsets of size $k$. It includes the independent-seed formulation. The endpoint $T=k$ is covered separately. The proof has no hypothesis on the sign of the adjacent difference.

The [90 reports](verified/lean.txt) cover 82 theorems in nine modules, six previously established declarations, and the two direct applications. They use at most propositional extensionality, quotient soundness and classical choice. [Integrity tests](verified/pin.txt) detect omitted or replaced applications and a changed application with all report names retained. The direct check uses the built project after verifying all 284 local proof files against the archive, the toolchain and the pinned dependency revisions. A separate extraction rebuilt the local Lean project from source using the pinned external libraries. Of 291 ancillary files, 289 matched the final archive byte for byte. The final versions of `ScoreInitial.lean` and `ScoreSize.lean` omit a trailing blank line each. The project and application checks were repeated after that edit. The 90 axiom reports and application statements agreed exactly with the direct check.

The stopped martingale proof and the asymptotic constant are mathematical results outside this verification. The two-sided bound uses the strict lower estimate from the [earlier comparison](../monotonicity/) with its separate integer computation.

## Publication files

The submission archive contains 292 files. Two clean extractions, each with three passes of pdfLaTeX and shell escape disabled, gave identical copies of the 13-page PDF. Final logs had no warnings or box diagnostics. Every page was inspected, with byte comparisons for pages unchanged since an earlier inspection.

| File | SHA-256 |
| --- | --- |
| `bounds.tex` | `a9caa5e0254b9d24eb50bafff2e83deb9e1c3069fd98b41f1e95f795d0ebed44` |
| `bounds.pdf` | `cfcdabf813d6bc083e91f8cb46f40d67f4ad0f39afee9d1a4acfd7f4425a55aa` |
| `arxiv.tar.gz` | `5ba3ddc5ff9a3793e782fed155226b5e3fcc822c6a19d179df2cd0b5a98d2c1f` |

## Contributions

Nazeeh Abdul-Hadi selected the problem, specified the known-law model, directed the two-choice investigation and required a uniform transfer, the shared dual correction, exact tests, independent review, formalization and a reproducible publication package. OpenAI Codex developed the arguments and implementations, wrote the manuscript, carried out the computations and conducted internal reviews in separate contexts. The article has not been submitted to arXiv or externally refereed.
