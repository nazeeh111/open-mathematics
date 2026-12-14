# Verification of the beta splitting argument

The [paper](transfer.pdf) concerns the ratio of expectations for known i.i.d. draws from any nonnegative law with finite, strictly positive mean. The online policy knows the law and has at most $k$ selections. A different law can approach the infimum at each horizon. The argument uses one policy whose quantile coverage holds simultaneously at all levels and is converted back to rewards by integration. Escaped means are justified by approximation by ordinary laws.

## Mathematical checks

Four separate internal readings addressed the transfer and entropy, the normal and differential inequalities, the finite selection calculation, and the integer implementation. The revisions restricted the quantitative statement in the abstract to its precise region, explained the zero coefficients on the missing column of the shorter dual, identified both scripts used for the tilted moment and supplied product bounds for the integer calculations.

* The two posterior values follow by conditioning on the binary history. Equation (2.6) counts the deletion at a forced boundary only when still outstanding. In Section 3, the same splitting parameter is used in both branches at a shared cell. At $d=M$ every preceding decision was a selection. Consequently $y=M$, $v=1$ and all three signed corrections vanish.
* The virtual count used for the entropy estimate adds independent beta labels after exhaustion. Only the reference experiment has independent coins of a common parameter. The paired probability bound, its exponential tilt and the mixed third moment were rederived separately.
* The differential inequality uses monotonicity in the unscaled rejection budget. The two normal estimates bound $Z/D$ above by 0.151075142 and 0.151488330. The separate upper sum for the large rejection budget contributes at most 0.004508542 at $M=576$ in units of $\sqrt M$.
* The discrete interpolation in Lemma 7.1 retains the term involving the two spatial derivatives. Dropping that term would invalidate the cancellation. The error in expected positive parts uses half the root mean square because both stopped martingales have mean zero. The trial law comparison in Lemma 7.2 also covers step counts which do not divide the new horizon.
* The all-capacity corollary uses the [one-choice recurrence](../single-unit.md), the first theorems of the [two-choice](../two-choice/transfer.pdf), [three-choice](../three-choice/three.pdf) and [four-choice](../four-choice/four.pdf) papers, and a direct argument for one available rejection. The reduction alone does not decide every smaller horizon.

## Numerical checks

The main replay, including a clean extraction of the ancillary files, produced these SHA-256 digests with Apple Clang 21.0.0 on arm64. The [script](replay.sh) disables floating point contraction for the proposed coefficients.

| Table | Rows | SHA-256 |
| --- | ---: | --- |
| [Trial laws](bounds.txt) | 575 | `20be97fba8d4158c7de6c285413e7bf7ca4abb0dab509fb4885c5e865d6747ff` |
| [Rejection budgets](columns.txt) | 123 | `2b568ea3563f674e5d08fc6e496b50f18a9b5eb6cfe770863d3bf8c52511538c` |
| [Selection budgets](feedback.txt) | 52 | `969680c7fdf1424ee1d16803c126d1054f295e4eda1644b5b194646fe574d2b8` |

The trial table agrees with the one verified by the [independent online recursion and Poisson integrals](../horizon-expansion/review.md). The rejection calculation checks every $M$ from 2 through 575. The selection calculation checks every $k$ from 5 through 4,095. In the primary run the smallest lower bound on $(C-Z)/\sqrt{k}$ for these capacities exceeded 0.000468042 at $k=680$.

The [second implementation](audit/check.cpp) shares the numerical proposal generator. It builds the fee hull by minimizing successive slopes, bounds the gamma charge with another Poisson truncation, uses a different series for the logarithm and recovers Bernstein coefficients by evaluation at endpoints and midpoints. Its instrumented replay passed all 52 groups. The [alternate results](audit/independent.txt) give a smallest bound above 0.000468045. A separate [factorial calculation](audit/columns.py) verifies the moment comparison for all 574 rejection budgets against the column bounds, using weights relative to the mass at zero. The [exact beta and decision-tree checks](audit/split.py) cover 3,094 polynomial integrals and 24 small trees, including clips. These last examples test the formulas. Their general proofs are in Sections 2 and 3.

## Publication and scope

The [arXiv package](arxiv.tar.gz) contains one [source file](transfer.tex) with bibliography and a directory of ancillary programs and inputs. A fresh extraction and three pdfLaTeX passes with shell escape disabled produced the [21-page PDF](transfer.pdf) with no final warnings or box diagnostics. Every rendered page was inspected. The final changed pages were checked visually and the others matched their inspected images byte for byte.

The [Lean development](lean/) compiled against the pinned Mathlib revision. Four unrelated files under `LongestPole/` were absent from the local dependency checkout. The imported mathematical sources were unchanged. Sixteen axiom reports and a separate type check with a negative example use only standard Lean axioms. The formal scope covers finite tree and step calculations. It does not include a formal theorem about all i.i.d. laws.

Nazeeh Abdul-Hadi selected the problem and probability model, set the standard for proof and counterexamples, and directed the investigation, verification and publication. OpenAI Codex developed the arguments, wrote the manuscript and programs, and conducted internal checks in separate contexts. No external peer review or absolute priority is claimed.
