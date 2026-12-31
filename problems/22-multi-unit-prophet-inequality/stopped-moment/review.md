# Verification of the sharper adjacent estimate

**Correction, 31 December 2026.** The historical second rectangle program read part of its left extension before filling it. Use the [corrected archive](../horizon-comparison/arxiv.tar.gz) for a new replay. The [exact counterexample to the old local calculation](../horizon-comparison/correction.md) explains the error. Recomputing the stronger proof changed 323 upper bounds and preserved its conclusion. The first program is unaffected. The earlier files and records below are retained for comparison.

## Target and result

[ORdős 58](https://github.com/ordos-problems/ordos-problems.github.io/blob/main/api/problems/kunit-prophet-iid-monotonicity-in-T.json) asks about the infimum over laws at each horizon. In the [paper](moment.pdf), Theorem 1.2 answers the question with a strict gap greater than
$$
\frac{23}{20000T}\sqrt{\frac{k}{(T+1)(T+1-k)}}.
$$
The policy knows the law, draws are independent with that common law, and the denominator is the expected sum of the largest $k$ observations. Both expectations are computed before division. For nonnegative laws of finite positive mean the denominator is finite and strictly positive.

We checked the problem against the [catalogue at the revision examined](https://github.com/ordos-problems/ordos-problems.github.io/blob/7b0dc2fc718b81b7a017d90ae3c43f9296cc3c77/api/problems/kunit-prophet-iid-monotonicity-in-T.json), the [Jiang, Ma and Zhang paper](https://arxiv.org/abs/2205.00588), the [Evidence Press release](https://www.evidencepress.org/releases/iid-multiunit-prophet-limits/), [Fang's preprint](https://hexagonmath.org/pdf/2612.00548v1#page=2), the [aiXiv problem thread](https://aixiv.online/problems/jiang-ma-zhang-horizon-question-for-k-choice-i-i-d-prophet-inequality) and public repository and issue searches. The catalogue recorded the problem as open at this check. Fang treats comparison with the limit at capacity two. The adjacent bound improves the coefficient in [our earlier proof](../monotonicity/monotonicity.pdf). We found no earlier external resolution of the full statement. The search is limited to public sources.

## Proof structure and review

Theorem 1.1 bounds the loss $C=k(1-v_{k,N})$ for $k,N-k\ge4$. Proposition 6.1 compares two expectations using the same labelled policy tree for every shorter law. For each history the incoming value $y$ is shared between both continuations, and the clipping correction has a nonnegative coefficient. The resulting lower bound on the change in online value contains $C-Z$, where $Z$ is the expected deletion cost. Lemma 6.2 bounds $Z$ separately. Only after combining these inequalities is the infimum taken at the shorter horizon. The first three increments and the first three capacities use the separate bounds cited in the paper.

Three internal readers in fresh Codex contexts examined the mathematical proof, use of the earlier cost computations and correspondence of the formal statements with the original problem. The revised paper gives the calibration argument, the direct shorter-horizon simulation and an independent derivation on the dual Bellman table. A further reader examined the revised dual proof, including atoms, unbounded rewards and the order of the quantifiers. The discussion of integration now distinguishes the minimum from the remainder multiplied by the selection probability. The proof uses domination by the integrable tail of the shorter law.

## Exact computations

* The [affine calculation](verified/affine.txt) uses 2,152 accepted closed squares and 102 strict exclusions. Its least lower endpoint for the difference is $173549677/10^{14}$.
* A [separate calculation](verified/derivative.txt) propagates values and partial derivatives with directed rounding over 3,856 rectangles, excluding another 111. Its least lower endpoint is $12591766/10^{15}$.
* The [finite checks](verified/edges.txt) compute 30 stopped sums and 4,628 mesh identities at 15 rational pairs. They reject the wrong final diagonal at $k=5,M=20$. This failure concerns the proposed proof of a bound.
* The [law-level replay](audit/laws.py) separates the two infima on [162 pairs](verified/laws.txt). At the shorter horizon it constructs a policy and checks coverage throughout every linear piece. At the longer horizon it evaluates a witness law by the Bellman recurrence and the binomial formula. The [dual replay](../monotonicity/audit/cell.py) tests [80 trees](verified/cells.txt) with 3,488 interior histories. A rise in the ratio for one fixed law is consistent with strict decrease of the infimum.
* The [combination script](audit/combine.py) verifies the [36 input and output hashes](audit/cost.sha256) of the earlier computation, coverage of both sets of estimates and the six edge ranges. Each calculation covers 17,639 finite rectangles with 288,137,937 required pairs, 196 intervals extending to arbitrarily large capacities and 58 remaining regions. The [smallest old margins](verified/combined.txt) in billionths are 1,001,080 and 1,001,939. The improvement of 150,000 in the same units is added at the actual pair of budgets. The proof compares the new lower bound to an upper bound on $Z$ itself.
* We rechecked the completed [primary](verified/primary.txt) and [alternate](verified/alternate.txt) deletion-cost runs from the earlier paper. After verifying the source and data hashes, we compared each complete output byte for byte with the archived tables and reran the region, coverage and margin checks. Both sets agree exactly with the corresponding archived results. Two further clean runs rebuilt both implementations and reproduced all 17,835 rows and 58 continuous regions byte for byte. Their [first](verified/fresh-primary.txt) and [second](verified/fresh-alternate.txt) outputs include the minimum margins. The [commands](audit/replay.sh) compile the programs with signed-overflow and shift checks. The mathematical justification of the integer comparisons appears in [Sections 4–6 and Appendices B–D](../monotonicity/monotonicity.pdf). The programs share the parameter subdivision. They differ in implementation of rounding, interpolation and triangular averages.

## Formal scope

[The application](anc/Check.lean) uses Borel decision events and the maximum over subsets of exactly $k$ coordinates of a word of i.i.d. real draws. The [seeded version](../monotonicity/lean/Prophet58/Seed.lean) permits arbitrary independent private randomness. The [loss theorem](../monotonicity/lean/Prophet58/MomentComplete.lean) quantifies over all integer budgets in its stated range. It includes a proof of the real inequalities behind the rounded arithmetic, closed-domain coverage and kernel reduction on [all 39 subdivision modules](verified/modules.txt). The [dual theorem](../monotonicity/lean/Prophet58/DualProduct.lean) supplies the comparison for every shorter law with the same tree.

The [52 application reports](verified/lean.txt) and the [shared acceptance test](../monotonicity/lean/Acceptance.lean) check the indicated declarations with Lean 4.19.0. The 168 ancillary files also matched the isolated build, whose 52 reports agreed byte for byte. The only permitted axioms are propositional extensionality, classical choice and quotient soundness. The formal proof covers Theorem 1.1 and Proposition 6.1. The general estimate for $Z$ in Lemma 6.2 and hence the full adjacent theorem use the separate numerical proofs above. The independent derivative check is outside Lean.

## Source package

The [submission package](arxiv.tar.gz) contains the manuscript, 133 local proof modules, the Lean configuration and application, the Python calculations and the deletion-cost programs and data. The [builder](audit/package.py) checks the complete import closure and the [archived cost inputs](anc/costs.sha256). The package regenerates byte for byte. Two clean extractions, each with three pdfLaTeX runs and shell escape disabled, gave identical copies of the 16-page PDF. All pages were visually inspected. Final builds had no warnings or box diagnostics.

| File | SHA-256 |
| --- | --- |
| `moment.tex` | `a01cc8ecd58d0bbf2db13c411dfc418c7a652bec8f079ce671d2d253812127af` |
| `moment.pdf` | `995fec47ed99d44df5743abebd672b8106b2e583e09e43f94fb688f3a40439a3` |
| `arxiv.tar.gz` | `e51aebdf47793a2a6fdac4652f19316d6fb8259cb60fa634011fa5469eccc7e7` |

## Contributions

Nazeeh Abdul-Hadi selected the problem, specified the known-law model, directed the two-choice investigation and required a uniform transfer, the shared dual correction, exact tests, independent review, formalization and a reproducible publication package. OpenAI Codex developed the arguments and implementations, wrote the manuscript, carried out the computations and conducted internal reviews in separate contexts. The article has not been submitted to arXiv or externally refereed.
