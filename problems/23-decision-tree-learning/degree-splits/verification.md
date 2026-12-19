# Verification of the split bounds

[Manuscript](splits.pdf) · [Source bundle](splits.tar.gz) · [Lean consumer](../barrier/lean/BandAcceptance.lean) · [Linux replay](https://github.com/nazeeh111/open-mathematics/actions/runs/50531080897/job/155917512580) · [Checked revision](https://github.com/nazeeh111/open-mathematics/tree/8c508ff35048929d7f59640cf159730dcfc02f6b/problems/23-decision-tree-learning)

## What this settles

[Blanc, Lange, Qiao and Tan](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf) allow arbitrary adaptive membership queries and any explicit decision tree written in polynomial time. [Molei Wang](https://github.com/Lixiaoyiao/learning-theory-lean/blob/cb1a551860214020d9894b7d89ecf31aeef668ca/papers/09_cost_of_returning_decision_tree.pdf) gave the earlier conditional barrier for that model. See the [audit](../prior/) and [literature check](../direct/literature.md).

Theorem 1.1 here is unconditional for the specified split rule. Even full information and an optimal choice among all allowed tests do not avoid the lower bound. A successful run of a randomized learner subject to this rule must write at least that many leaves. For $s=2^D$, $n=\Theta(D\log D)$, fixed $H$ and error $1/4$ the bound exceeds every polynomial in $n,s$. The restriction is on the output nodes and their relation to the original target. A general weakly proper learner may choose different tests. In fact Section 8 gives a nearby target on which the rule is cheap. The upper simulations start from a realizing tree.

## Formal scope

The Linux job ran the pinned Lean 4.19.0 project and the [kernel replay](../barrier/lean/Replay.lean). It checked 4,861 safe declarations across 230 project modules including the earlier work, with 91 named theorems in the 15 new modules. The audit found only propositional extensionality, classical choice and quotient soundness among their transitive axioms. The replay excludes 4,010 unsafe or partial compiler entries. All 71 [negative controls](../barrier/lean/reject_changes.py) passed. The eight new controls altered the leaf and advantage constants, the strict simulation cutoff, two bounds on sharing, the cycle estimate, the strict ternary threshold and the deep-leaf count. The check annotations record these changes and rejections.

| Location | Machine-checked content |
| --- | --- |
| Section 2 | [Coefficients](../barrier/lean/Direct/BandPolynomial.lean), [trees](../barrier/lean/Direct/BandTree.lean) and [simulation](../barrier/lean/Direct/BandCompile.lean) give the exact result over an arbitrary fixed field. The phase argument handles skipped tests on the true restriction. |
| Proposition 2.2 | [Parity](../barrier/lean/Direct/BandParity.lean), [advantage](../barrier/lean/Direct/BandBase.lean) and [prediction](../barrier/lean/Direct/BandPredict.lean) give the weak result over the rationals. The consumer restates the rule and expresses twice the advantage as the sum of agreement signs divided by the cube size. Its tail condition allows exceptions only in subtrees of height at most $r$. |
| Lemmas 3.2, 3.3 and 7.2 | [Posterior counts](../barrier/lean/Direct/BandPosterior.lean) give the finite tail comparison and the bound for repeated child names. [Cycle estimates](../barrier/lean/Direct/BandMixing.lean) give dispersion from the variance sum for rational coin probabilities. [Disclosure](../barrier/lean/Direct/BandDisclosure.lean) counts many overlapping records in a cell closed under replacing the unobserved coordinates, assuming the stated single-record bounds on disjoint blocks. |
| Lemmas 4.1, 6.3 and 7.1 | [Products and exclusion](../barrier/lean/Direct/BandFactors.lean), [ternary composition](../barrier/lean/Direct/BandTernary.lean) and [thresholds](../barrier/lean/Direct/BandGuard.lean) prove the disjoint product calculation, the degree retained from surviving word monomials, the threshold-to-product identity and the criterion ruling out a variable confined to a lower-degree summand. |
| Lemma 5.2 and Section 7 | [Rows](../barrier/lean/Direct/BandRows.lean) prove the $1/8192$ bound from pairwise overlap and the distinctness of views from nested set differences. [Counting](../barrier/lean/Direct/BandCounting.lean) handles repeated tests. [Price](../barrier/lean/Direct/BandPrice.lean) relates the sign sum, leaf count and exceptional input mass given bounds on the bias of the remaining leaves. |

The lower bound as a whole is proved in the manuscript. Lean does not construct the entire target, derive the sizes or tail estimates from its parameters, identify stopped history cells for its exact schedule, or assemble the asymptotic argument. The finite theorems state their general hypotheses explicitly. The consumer uses no unproved assumptions about this construction. Formal coverage excludes algorithmic running times and correctness of the Python implementation.

### Running the checks

From `../barrier/lean` with the pinned toolchain and dependencies, run

```sh
lake build Barrier Direct Profile
lake env lean -DwarningAsError=true BandAcceptance.lean
lake env lean -DwarningAsError=true --run Replay.lean all
python3 -BO reject_changes.py
```

See the [checked workflow](https://github.com/nazeeh111/open-mathematics/blob/8c508ff35048929d7f59640cf159730dcfc02f6b/.github/workflows/verify-23.yml) for the complete clean procedure. The verification branch contains the same certificate and formal sources as this release.

## Executable checks

The [run instructions](README.md#reproduce) compare each JSON result with a fresh calculation. Assertions must be enabled. These finite tests check mechanisms and formulas. They do not establish asymptotic growth by extrapolation.

* [Compiler and recurrence](code/check.py) check 3,081 combinations of tree and parameters, including all three-bit functions, repeated tests, and 393 skipped tests. A truth-table transform checks the compiler's initial polynomial. Descending the output rechecks the split against the true restricted target. The grouped recurrence works on at most six formal bits. For a field of prime characteristic a new support is possible only if the prime divides a nonzero integer coefficient. The field can change at every node. [Results](code/check.json) include groups of sizes 1 through 6 and 8. A separate local calculation expanded the four address indicators directly in the raw variables and reproduced all five minima for every group size through 6.
* [Groups](code/groups.py) check all 65,536 high-word assignments of one four-row view, all 39,203 half-size or larger subsets in the plane of order four, 600 view intersections and 160 nested layouts. The [results](code/groups.json) also check all 512 patterns of deleting leaves of a two-level ternary block, all 64 evaluations of the six-variable function and 4,949 exact energy identities.
* [Histories](code/histories.py) use rational binomial tails for a five-bit sparse test and enumerate all 65,536 inputs of an adaptive example, including 16,832 tied crossings and 6,144 inputs where at least one stage never crosses. At every pre-disclosure history the test enumerates the complete conditional support and checks that all possible remaining control words occur equally often. [Results](code/histories.json) include 54 first-stage and 3,030 second-stage histories.

## Source, review and credit

The sole source member of [the archive](splits.tar.gz) is `splits.tex` with an inline bibliography. Two fresh extractions built identical PDFs with pdfLaTeX. I checked all 17 rendered pages, 58 internal links, nine linked references and 20 embedded fonts.

Five bounded readings in separate AI contexts covered the algebra, adaptive disclosure, shared inputs, integrated proof and finite counts. We clarified the activity event, the constants for bounded scales, the time to describe the evaluator, and the distinction between a gap that depends on the field and one valid across all fields. Independent checks agreed on the five minima in Appendix A. These were internal audits.

Nazeeh Abdul-Hadi selected the question, specified the model and verification requirements and directed continued investigation and release. Codex developed this construction, proofs, software, formalizations and manuscript. The paper credits the earlier results used, including Pabbaraju’s rank method and Kushilevitz’s six-input function as reported by Hatami, Kulkarni and Pankratov. The preprint has not been externally peer reviewed or submitted to arXiv.
