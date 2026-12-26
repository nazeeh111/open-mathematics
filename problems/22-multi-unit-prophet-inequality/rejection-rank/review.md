# Verification of the rejection-rank comparison

## The ratio and the guarantee

The [original question](https://ordos-problems.github.io/problems/kunit-prophet-iid-monotonicity-in-T.html) compares the infima over laws at two adjacent horizons. Each policy knows its own common law. The [paper](rank.pdf) uses the exact coverage characterization of [Jiang, Ma and Zhang](https://doi.org/10.1287/moor.2023.0221) and the [calibrated split](../monotonicity/monotonicity.pdf). The common input to the two continuation branches is the probability of a pending deletion. At a forced suffix the last rejection can be replaced by a selection without observing future values. Every projected word contains exactly the original number of selections.

At a fixed flow, the guarantee uses upper-quantile decisions with the specified visit and selection masses. Arbitrary word laws inducing that flow can have different conditional decision probabilities. The example distinguishes them while using the same edge-based guarantee. A failure of uniform deletion alone would give no violation of the comparison of infima.

[Adrián Vázquez Velasco](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/0935a94b09d2933f408bdc0b854e8acc02c5f527/partials/r389-adjacent-prophet/PROOF.md) gives an eventual comparison at each fixed capacity from two to ten. [Fang](https://hexagonmath.org/pdf/2612.00548v1) proves a comparison with the limit at two choices. The earlier [uniform bound](../uniform-lower-bound/) addresses all horizons by a computer-assisted mathematical proof.

## Lean 4

The [direct application](anc/Check.lean) imports the proof of [RankComplete](../monotonicity/lean/Prophet58/RankComplete.lean). Its seven statements and 107 library declarations give [114 dependency reports](verified/lean.txt). The only permitted axioms are propositional extensionality, classical choice and quotient soundness.

* [RankTrace](../monotonicity/lean/Prophet58/RankTrace.lean) uses true for selection and counts ranks back from the last rejection, indexed from zero. [RankMass](../monotonicity/lean/Prophet58/RankMass.lean) shows that the posterior vector is nonnegative with total mass $M$. [RankKernel](../monotonicity/lean/Prophet58/RankKernel.lean) divides by $M$ and proves that every admissible deletion preserves the number of selections.
* [RankPay](../monotonicity/lean/Prophet58/RankPay.lean) defines the test score on a shortened word. [RankLower](../monotonicity/lean/Prophet58/RankLower.lean) proves the domination by the expected score at each binary history. [RankCalibrated](../monotonicity/lean/Prophet58/RankCalibrated.lean) supplies the simultaneous longer and shorter inequalities for each calibration, including the full deficit minus cost term. The application uses the [product-law infimum](../monotonicity/lean/Prophet58/Selections.lean).
* [RankFloor](../monotonicity/lean/Prophet58/RankFloor.lean) and [RankRate](../monotonicity/lean/Prophet58/RankRate.lean) prove both sides of the finite variation bound. [RankComplete](../monotonicity/lean/Prophet58/RankComplete.lean) supplies a calibrated tree without a policy hypothesis, covers independent randomization, and gives a strict gain for $D\ge25$ by the [signed correction](../skew-correction/).

The kernel proof applies to the price tests on words. The passage to a new measurable online policy, the argument for every optimal Markov flow, the limit theorem, the numerical example and the two large cost bounds in the all-horizon result are outside this formalization. The single-rejection case in the paper is immediate and is separate from the new Lean statements for $M\ge2$.

## Numerical evidence

The [trial data](anc/flow.txt) use cell identifiers and three columns of integers. The header gives both budgets in the form $k,N$, the common scale and a coefficient on the initial slope. The [primary calculation](anc/flow.py) compares rational endpoints with tangents and maximizes a weighted sum of cuts by backward recursion. [Independent ranks](anc/repair.py) and [dependent ranks](anc/moves.py) test all three feasible constructions and their optimality. The [second calculation](anc/replay.py) uses a chronological path maximum and recursive chord bounds. The [word replay](anc/words.py) removes each rejection from explicit words and verifies the additional costs for the Markov realization.

The [integral calculation](anc/integral.py) uses nested midpoint and trapezoid inequalities. The [series calculation](anc/series.py) evaluates the inner integral by two expansions, computes the full integral at one separately and checks agreement of the expansions at one half. The [numerical controls](verified/controls.txt) test nine altered inputs. The [application tests](verified/pin.txt) reject omission or substitution of each direct theorem and a one-byte change preserving the report list. The [project tests](verified/sources.txt) check a missing module and a changed byte.

## Independent readings

Two internal Codex reviews used the same frozen sources without the preceding conversation. The probability review tested all 20 words of a three-choice tree, recomputed the mark law on the larger example and identified a distinction between clipping and exhaustion. The paper now specifies that at exhaustion the common mass $Y/b$ can exceed one. Its contribution is exactly $b|Y/b-1|=|Y-b|$. The [formal proof](../monotonicity/lean/Prophet58/RankTail.lean) already used this identity.

The independent finite review evaluated all 118,755 paths for the dual maximum, recovered the two special words, the 604 candidates and all 92 pairs with a strict gain above the marginal price. Its separate integer evaluation confirmed the tangent signs, the three brackets and the interval for the variation constant. These checks concern the cost of transferring the longer guarantee. They give no upper bound on the optimal shorter ratio.

The fresh formal reading checked the policy and law quantifiers, calibration, the two mark updates and the distinction between the formal and mathematical claims. A separate enumeration checked all 2,850,120 combinations of a word and a rejection rank in the five-choice example. The reader could not inspect the feedback definition directly through the review interface. We checked [the definition and the clipping rule](../monotonicity/lean/Prophet58/Feedback.lean) against the source inventory. Substitution of $m=M-2$ gives $w=Md^{M-1}$ and $z=(M-1)d^M$, as in the paper. The [application transcript](verified/lean.txt) comes from the pinned project objects. All 217 verification inputs in the final archive match the files of this run byte for byte.

## Source package

The [archive](arxiv.tar.gz) contains 218 files, including [202 Lean modules](audit/lean.sha256), the direct application, dependency pins, arithmetic programs and LaTeX source. Two fresh extractions produced byte-identical 19-page PDFs with three pdfLaTeX passes each. Every page was inspected, using byte comparisons for unchanged renderings. The final logs had no warnings or box diagnostics. The [archive generator](audit/package.py) rebuilds the package from the repository.

| File | SHA-256 |
| --- | --- |
| `rank.tex` | `72ccc829823cd95530f9d437b88502e5af0ae468ad01d8df721f58afa52e8d05` |
| `rank.pdf` | `d6732b116f4d8b4c882c37f24c557a944726a4190e25ff8b407fcf3c8ad23fe6` |
| `arxiv.tar.gz` | `0b1307bc01efe6d70bd401f06ab94b31826e329df9d0d8827855fc71b72e3553` |

## Contributions

Nazeeh Abdul-Hadi selected the problem, specified the known-law model, directed the two-choice investigation and required a uniform transfer, the shared dual correction, exact tests, independent review, formalization and a reproducible publication package. OpenAI Codex developed the arguments and implementations, wrote the manuscript, carried out the computations and conducted internal reviews in separate contexts. The article has not been submitted to arXiv or externally refereed.
