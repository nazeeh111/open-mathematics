# Verification, attribution and scope

[Paper](matches.pdf) · [Source bundle](matches.tar.gz) · [Independent Lean statements](../barrier/lean/FirstAcceptance.lean) · [Reproducible Linux run](https://github.com/nazeeh111/open-mathematics/actions/runs/50605253325/job/156149019556)

## What is prior

* [Blanc, Lange, Qiao and Tan, Open Problem 1](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=2) require an explicit tree, allow polynomially many output leaves within the running time and allow membership queries.
* [Lovett, Wu and Zhang](https://arxiv.org/abs/1909.10658v2) established decision list compression at the correct order in the exponent. Section 3 includes a counting argument for the lower bounds. [Rossman](https://doi.org/10.4230/LIPIcs.ITCS.2021.70) gives a refined analysis of useful rules under restrictions.
* [Wang, Appendix U.2, equation (46)](https://github.com/Lixiaoyiao/learning-theory-lean/blob/cb1a551860214020d9894b7d89ecf31aeef668ca/papers/09_cost_of_returning_decision_tree.pdf#page=75) already has the sharp moment inequality, including variable widths, and the positive sets in lexicographic order. Optimizing that inequality also gives the leading exponential upper rate for adaptive calls on complete inputs. Proposition 4.4 gives a finite binomial profile and a matching lower exponential rate. The all-cap law and the arbitrary-field interpolation argument are the main distinctions from the moment bound.
* [Balogh, Bollobás, Morris and Riordan](https://doi.org/10.1016/j.jcta.2012.03.005) treat completion with one missing vertex. Corollary 2.4 treats every vacancy allowance. The proof of the coding bound uses positive association as in [Harris](https://doi.org/10.1017/S0305004100034241) and the literal-certificate version uses the permutation argument for [Bollobás set pairs](https://doi.org/10.1007/BF01904851).

## Check against the learning problem

Wang, Theorem 1.1 and Appendix B, is the source of the **conditional** hardness implication. See the [separate audit](../prior/). In that simulation the actual public target answers every adaptive membership query. The learner needs to work only on promised inputs, with probability at least two thirds. The clock also bounds explicit output length. A verified assignment is the only accepting outcome.

The new comparison fixes the construction parameters **before** choosing which unary constraint to test. It uses Appendix B.3 on the list bound, B.4 on local legality, B.5 on forbidden patterns and recovery, B.6 on the bits, and B.7–B.9 on the tree and its use. The joint system exists only to get a pin for each assignment. The inner map may identify distinct words. One must take the entire list induced by the marker set before consulting the original constraints.

Theorem 5.1 is unconditional under its two stated test conditions. Its threshold is the positive density seen on a pin. It does not bound the allowed error of all learning reductions. Wang's order of path length matches the bound for a subpolynomial list when the alphabet has at least as many values as rows. The singleton example in Section 5.4 establishes the scale for the abstract conditions only. No fixed-parameter algorithm, fixed-error hardness result from exact clique, or general impossibility of a different reduction is asserted.

## Kernel replay

[Verification commit](https://github.com/nazeeh111/open-mathematics/commit/5d9a5a4c8bb5a37cbe9eab5fda196d68ce648c7e) with Lean 4.19 and its pinned mathlib. The [workflow](https://github.com/nazeeh111/open-mathematics/blob/5d9a5a4c8bb5a37cbe9eab5fda196d68ce648c7e/.github/workflows/verify-23.yml) compiled the project, checked an independent formulation, and replayed **5,461 safe declarations in 261 project modules**. This is the cumulative total. There are **106 named First results**. Only `propext`, `Classical.choice` and `Quot.sound` were found in the transitive axiom audit. The replay excludes 4,299 unsafe or partial compiler declarations. It rejects 12 new modified statements and 92 negative controls across the project. No `sorry` or problem-specific axiom was used.

* [Tags](../barrier/lean/Direct/FirstTag.lean), [moments](../barrier/lean/Direct/FirstMoments.lean), [order](../barrier/lean/Direct/FirstOrder.lean), [cap](../barrier/lean/Direct/FirstCap.lean) and [sampling](../barrier/lean/Direct/FirstSamples.lean) prove the cap bound for signed conjunctions over arbitrary finite input samples. The Lean proof uses the polynomial ring over the field of two elements, a dual linear map of observations and two Vandermonde systems. It includes all intermediate exponents.
* [Priority](../barrier/lean/Direct/FirstPriority.lean), [scan](../barrier/lean/Direct/FirstScan.lean), [exact caps](../barrier/lean/Direct/FirstExact.lean), [majorization](../barrier/lean/Direct/FirstMajor.lean) and [retained rules](../barrier/lean/Direct/FirstRules.lean) give the extremal comparison and a subfamily covering within the stated finite error budget. Lean scans from the high end and orders the positive sets by the sum of their one-based positions, with a finite tie breaker. On each input the unique maximizing set is the set of the largest eligible indices. Reversing coordinate order gives the law in the paper.
* [Algebraic witnesses](../barrier/lean/Direct/FirstAlgebra.lean) prove the cap bound for tests given by arbitrary squarefree polynomials over the same binary polynomial ring. [Signed minors](../barrier/lean/Direct/FirstMinor.lean) prove triviality of the kernel on every consecutive interval for the signed recurrence over any field. [Face filling](../barrier/lean/Direct/FirstFill.lean) proves the maximum vacancy count for a sweep of bounded codimension. The reduction from exact codimension by refinement and the full matrix interpolation argument over arbitrary fields are written proofs.
* [Product averages](../barrier/lean/Direct/FirstProduct.lean), [thinning](../barrier/lean/Direct/FirstThin.lean), [pins](../barrier/lean/Direct/FirstPins.lean), [leakage](../barrier/lean/Direct/FirstLeak.lean), [boxes](../barrier/lean/Direct/FirstBoxes.lean) and [decoder](../barrier/lean/Direct/FirstDecoder.lean) prove the finite inequalities over rational probabilities. They take the common point in agreement coordinates. They raise the inequality to the integer power $j$ and allow rational biases $p$ with $(1-p)^j\ge 1/2$. This includes $1/(2j)$ used in the estimates. The sharp real bias in (16) is handled in the paper.
* The asymptotic estimates, label counting, adaptive recurrence, application to Wang's public construction and the complexity conclusions are outside this formalization.

From the problem directory, after installing the pinned Lean toolchain and fetching its dependencies, run

```sh
cd barrier/lean
lake build
lake env lean -DwarningAsError=true FirstAcceptance.lean
lake env lean -DwarningAsError=true --run Replay.lean all
python3 -BO reject_changes.py
```

## Independent finite checks and paper build

From this paper directory run

```sh
set -eu
for check in scan rank pins blocks
do
    python3 -B "code/$check.py" | cmp - "code/$check.json"
done
python3 -B package_preprint.py
```

* [Scan](code/scan.py) compares the formula to direct first hits for 18,434 caps through ten bits. It separately optimizes all ordered conjunctions by dynamic programming and all possible initial sets of the face process through four bits.
* [Rank](code/rank.py) computes both the full and retained column ranks independently of the proof for 1,538 steps through seven bits. It tests a lost tag and distinguishes bit length from number of set bits.
* [Blocks](code/blocks.py) evaluates 1,320 integer determinants, 256 exact expansion columns, and all 255 nonempty three-bit samples at an odd-prime specialization. It detects a repeated point. These samples do not establish invertibility in all characteristics.
* [Pins](code/pins.py) tests 114,692 pairs of decreasing events and 796 thinning inequalities. Small assignment systems include a deliberately introduced false positive. In the noisy example the exact densities are $257/512$ and $1/512$ and the lower bound after compression is $51/128$.

Two clean extractions of the single-file source bundle produced identical PDFs. All 17 pages were rendered and visually inspected. The file has 21 embedded fonts, 58 internal links, eight cited references and ten external links. The DOI and preprint details were checked against publisher and bibliographic records. The paper has not been submitted to arXiv.

## Contributions and review

Nazeeh Abdul-Hadi chose the research problem, specified uniform accuracy and adaptive queries with weakly proper output, and directed verification, continued work and release. Codex developed the mathematics, checks, Lean formalization and manuscript. Eight bounded readings in fresh AI contexts covered rank increments, the first-hit and percolation interpretations, the two test conditions, Wang's public construction, block interpolation, matrix multiplication order, compression and the integrated paper. Review sharpened the statement of the cap, the forbidden-value condition, the list-size range and the attribution of the adaptive upper rate. These are internal checks. The manuscript has not received external peer review.
