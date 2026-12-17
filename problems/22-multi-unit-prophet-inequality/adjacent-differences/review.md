# Verification of the two-choice adjacent asymptotic

## Statement and prior work

[Problem 58](https://github.com/ordos-problems/ordos-problems.github.io/blob/3725a069dd8646288b92a6d29604a254f77c74fc/api/problems/kunit-prophet-iid-monotonicity-in-T.json) compares infima over known nonnegative i.i.d. laws of finite positive mean. The [all-capacity comparison](../monotonicity/) and [two-choice Lean proof](../two-choice-kernel/) settle the sign in this project. The present [preprint](differences.pdf) studies the size of a single decrement. It permits a new optimizing law at each horizon.

* [Jiang, Ma and Zhang](https://doi.org/10.1287/moor.2023.0221) give the finite optimization. [Fang](https://hexagonmath.org/pdf/2612.00548v1#page=2) proves strict separation from the limit for two choices and identifies its first-order coefficient. [Theorem 4](https://hexagonmath.org/pdf/2612.00548v1#page=10) of that version gives $0.83707\le\beta_2<0.8371482$. The narrower interval here uses a trial control, a trial law and independent one-sided checks.
* The earlier [fixed-capacity expansion](../horizon-expansion/comparison.pdf) is an input. An error $o(1/n)$ in that expansion could dominate an adjacent difference. The new comparison tracks interpolation, moves probability between neighboring price knots and tests the two infima in opposite directions.
* [Evidence Press](https://evidencepress.org/releases/iid-multiunit-prophet-limits/) and [EDGE](https://github.com/LUOLINGc325/EDGE-Public/blob/c436fcbc3bd14225617ca25ab60b2950278678da/papers/iid-multiselection-prophet-minimax/paper.md) discuss limiting problems. The [public aiXiv entry](https://aixiv.online/problems/jiang-ma-zhang-horizon-question-for-k-choice-i-i-d-prophet-inequality) links the two-choice horizon identity. I found no earlier proof of the pointwise limit for two adjacent deterministic horizons in the searches recorded [here](../status.md). This assessment is limited to the sources checked.

## Internal mathematical and arithmetic checks

Four separate Codex readings reviewed the limiting identities, the comparison of the price intervals, the speed criterion and the certificate arithmetic. They identified the need to distinguish unreachable prices from visited states, the upper bound of one on the variation of the second live probability and the benefit of asserting both numerical margins in code. The manuscript and verifier include these corrections. A fifth reader independently integrated the expanded beta density, checked the upper functional on basis arrays and matched all 66 Lean tiles and the 28 application reports. These were internal reviews.

* The [primary check](anc/verify.py) uses integer enclosures in units of $10^{-30}$. Its [output](verified/primary.txt) checks the coverage inequalities, the upper estimate, 3,500 one-sided rate tests and the sign margins. Floating point only proposes tangencies. The proof uses inequalities on the resulting rationals.
* The [second check](audit/integrals.py) uses the exact triangular evolution and independently computed exponential enclosures. It checks the [lower and upper estimates](verified/integrals.txt) of the limiting ratio, including the integration over 92,323 active intervals. The turning-point and coefficient bounds use Sections 5–7 of the paper.
* The [chord calculation](anc/finite.py) checks lower and upper bounds on the reciprocal, inverts them and uses opposite endpoints. The [short test](verified/six.txt) uses six rows copied from the [earlier table](../two-choice-kernel/anc/inputs.txt). The [long test](verified/all.txt) checks each adjacent pair from $5\to6$ through $254\to255$. Its log prints selected rows with outward bounds in units of $10^{-8}$ on the normalized drops.
* The [interpolation check](audit/fractional.py) uses an exact three-point law with an independently available last offer and a bound valid for every ordinary two-draw law. This [strict change of sign](verified/fractional.txt) concerns a different horizon model.

## Formal scope

The [Lean application](anc/Check.lean) expands the law, the online optimization and the top-two sum at each horizon. [DifferenceWitness](../monotonicity/lean/Prophet58/DifferenceWitness.lean) invokes the two-sided certificate of the earlier formal proof with a sharper error estimate on six rows. [DifferencePeak](../monotonicity/lean/Prophet58/DifferencePeak.lean) bounds the five normalized differences and proves the strict local extrema, including the independent-seed formulation. The [28 reports](verified/lean.txt) use at most propositional extensionality, quotient soundness and classical choice. [Nine integrity tests](verified/pin.txt) detect omitted or substituted applications and changes preserving the report names.

The source archive includes the 83 local proof modules used in the application. The direct check uses the exact matching imports of the built project, with toolchain, source files and package revisions checked. The limiting theorem, the numerical enclosure of $\beta_2$ and the comparison of the finite examples with the limit rely on mathematical and arithmetic proofs outside Lean.

## Publication files

The submission package has 94 members. Two clean extractions built the same 22-page PDF from the single `amsart` source with three passes of pdfLaTeX and shell escape disabled. The final logs contained no warnings or box diagnostics. Every page was inspected, with byte comparisons for pages unchanged since a previous inspection.

| File | SHA-256 |
| --- | --- |
| `differences.tex` | `e65797dd4f1acbbb14f695c4c76d7e339cc5f64b0d00b3058a4da74d42a48387` |
| `differences.pdf` | `1d7d42fb4566000cbaa04227cb3063936791a77e498fc90f89aafd060bae9101` |
| `arxiv.tar.gz` | `148b1dc67610fb80f7e59673e8003e29ede28b29fe0e28cffe2ebef3f96d4595` |

## Contributions

Nazeeh Abdul-Hadi selected the problem, specified the known-law model, directed the two-choice investigation and required a uniform transfer, the shared dual correction, exact tests, independent review, formalization and a reproducible publication package. OpenAI Codex developed the arguments and implementations, wrote the manuscript, carried out the computations and conducted internal reviews in separate contexts. The article has not been submitted to arXiv or externally refereed.
