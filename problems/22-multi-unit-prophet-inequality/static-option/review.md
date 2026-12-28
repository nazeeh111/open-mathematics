# Verification of the static threshold comparison

This note distinguishes three quantities. The ratio for a **fixed mixture** is minimized over all laws. The guarantee for **a choice of rules** lets the selector first see the law and choose between the given rule and any static threshold. The **unrestricted value** allows all online policies. Theorem 2.2 optimizes the first quantity and identifies it with the second. The third can be strictly higher.

## The proof and the independent checks

Section 2 of the [paper](option.pdf) treats a given rank rule. Its decisions use the current and past quantiles and independent private randomness. Offers are independent with a known common nonnegative distribution of finite positive mean. Fresh uniform tie breaking allows atoms. Integration over heights covers unbounded laws as well.

* The two maxima in (2.3) measure the largest shortfall per unit of probability and the largest absolute shortfall. Their ratio determines the extra cutoff. One-sided derivatives at a minimum give two groups of layers and one balance equation. Moving to a boundary point of the resulting rectangle uses at most three layers in total. The supporting line to the threshold cost bounds all static rules at once, including a threshold that varies with a law in an approximating sequence.
* At a pure static optimum a one-sided inequality suffices. At a pure original-rule optimum the limiting base reward in the proof can exceed one. The argument retains this factor in the prophet reward. Remark 2.3 uses the closure of the graph at zero when the divided profile has no limit.
* In the four-offer example the two positive contacts have opposite derivative signs. Matching the tangent forces positive weight on both contacts and on a third layer of limiting size zero. A law with three reward values has at most two movable layers. Any third layer has size one. No ordinary law gives positive prophet weight to a layer of size zero. This proves strictness under the three-value restriction and nonattainment without that restriction.

Jiang, Ma and Zhang already obtain the sharp static guarantee and the result for mixing static thresholds alone. See [Theorems 8 and 9 and Corollary 2](https://arxiv.org/abs/2205.00588v5). The question here adds one specified rank rule that may depend on its history.

## Three arithmetic checks

Run `python3 -I -B anc/verify.py`. This checks source digests and compares the complete output of each calculation with its recorded digest.

1. [The optimal mixtures](anc/envelope.py) use the [previous tree computation](anc/split.py) from a [fixed revision](https://github.com/nazeeh111/open-mathematics/blob/ba85e65311389e83168bbb16fc3d1c425d6d5aa5/problems/22-multi-unit-prophet-inequality/optimal-splitting/anc/check.py). The interval calculation encloses the tree parameters and the two positive contacts, excludes all breakpoints from their full intervals, and bounds the signs at the crossing. The [resulting intervals](verified/envelope.txt) refer to the exact rule behind Table 1.
2. [A separate rational calculation](anc/four.py) starts from the printed integers, then covers a box of radius $10^{-9}$ around the entries with the equalities specified in Section 6.3. It checks the static mixtures on both sides of 90%, the two integer tables and the three increments in (6.1). Enumeration of all 256 ordered outcomes checks the prophet total. Ten Bernstein intervals certify the upper bound for every real static cutoff. This gives [a four-value witness](verified/four.txt) below 0.900409 for the choice of rules. It requires no nonlinear solve. Applying the box conclusion to the exact rule uses the eighteen enclosures from the first calculation.
3. [The path calculation](anc/paths.py) takes the rational rule with the 1% switch to the top fifth and completes it by taking remaining offers if necessary to fill the slots. This can only increase coverage. On the same four-value law it checks six complete words, the two cut expressions, the separator and the [signed residual](verified/paths.txt). The separate, unrestricted optimal stopping ratio on that law is between 0.980798 and 0.980799.

[Eleven negative tests](audit/controls.py) reject missing, reordered or augmented dependency reports, a wrong table entry, a wrong cutoff, an excessive upper-bound claim, a changed separator and a reversed error sign. The [record](verified/controls.txt) also checks the printed rows and increments.

## The shared decision

Write S for taking an offer and R for passing. On the four-value law the separator is SRRS. At the cell reached after one S and one R, the two branches have opposite errors of magnitude about $9.71\cdot10^{-11}$ in units of height. A calculation that enforced zero error on each branch separately would lose this example.

The [calibrated dual](../ordered-cuts/calibrated-dual.md) requires cancellation after **combining** the branches. Proposition 4.1 uses a single matrix of probabilities, one for each ordered pair of a take and a pass. Its coefficient on the shared cell multiplies both signed errors. Figure 3 illustrates the cancellation. Neither the comparator paths nor the histories of a shortened policy must be independent.

## Lean 4

The final archive contains [Backup.lean](anc/Backup.lean), [Table.lean](anc/Table.lean), 70 local source dependencies and three build and version files. The [replay instructions](anc/README.txt) specify Lean 4.19.0 and Mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

* [Nine reports](verified/Backup.txt) cover the quantitative improvement from a positive payment and its application to the original infimum, including independent seeds. The sign of the payment is a hypothesis. The argument for this sign in the [all-capacity comparison](../uniform-lower-bound/) uses additional estimates.
* [Eight reports](verified/Table.txt) concern two integer bounds on twenty terms and the static terms. The lower bound covers every real layer. The upper bound tests $q=541/2500$. The comparison uses unnormalized profiles and $4L$. Python checks all eighty entries against the input box.
* The two proofs were run from the extracted archive with previously built imports. The driver checked the local source inventory before and after the run. The reported dependencies are contained in propositional extensionality, classical choice and quotient soundness. A source inventory alone does not authenticate the compiled imports. A clean source build is described in the instructions.

The minimax theorem, the necessity of four values, the calculation of the active contacts and the conversion of the tree to the tables use the mathematical proofs or arithmetic programs above. For the unrestricted two-choice problem at every horizon, see the [separate Lean kernel replay](../two-choice-kernel/kernel/).

## Figures and publication files

The [static chart](audit/chart.py) checks the rounding of both ends of each result interval. The [offline example](explore.html) uses the rational table. It computes the minimum separately on each affine piece by testing the sign of the derivative of the ratio. The displayed curve connects 201 samples in the cutoff variable.

The [JavaScript check](audit/check-curve.cjs) tests 201 switch probabilities, the initial markup, presets, slider and pointer calculations with simulated inputs. The [independent check](audit/curve.py) compares all nine rows, then certifies sixteen numerical minima to within $10^{-10}$ by rational upper and lower bounds over all real layers. [Recorded output](verified/curve.txt). These tests cover the calculations and event logic. They do not measure browser layout.

Two clean extractions of the [source-only submission](arxiv.tar.gz) each underwent three passes of pdfLaTeX without shell escape. Both reproduced the inspected [19-page paper](option.pdf) byte for byte. The final logs had no warnings or box diagnostics. All 24 fonts are embedded, the four figures are vector drawings, all 75 internal links resolve and the ten external targets agree with the references. The [package check](audit/package.py) compares every source file in the decompressed archive with the repository.

| File | SHA-256 |
| --- | --- |
| [option.tex](option.tex) | `fd557c9c1c7ff6ea73f07ae86ffe3d74b57fddb4b3c195f8ff77d3901ceb7d63` |
| [option.pdf](option.pdf) | `ca9e3b9d2e1e0ebcb625fd285de1cec202265c342b2d1d2f0e3e29276e308ab1` |
| [arxiv.tar.gz](arxiv.tar.gz) | `c750b1b92b9dec3930ba8991adc48bdc989a6063793c8726d82168cdb9b58e86` |

## Review and contributions

Four independent internal readings covered the minimax argument and support bound, the numerical optimization, the shared cut, and the transfer and Lean claims. They led to an explicit nonattainment statement, more precise descriptions of interval exclusion and normalization, and stronger tests of the path calculation. These checks are internal. The preprint has not been submitted to arXiv or a journal.

Nazeeh Abdul-Hadi chose the adjacent-horizon question and the known-law model, prioritized two choices, and directed the work on shared decisions, exact comparison and formal verification. OpenAI Codex developed the proofs, computations, Lean files and figures, prepared the manuscript and carried out the internal checks.
