# Verification of stability and deletion between optimal flows

## Scope

The [official problem](https://ordos-problems.github.io/problems/kunit-prophet-iid-monotonicity-in-T.html) compares two infima of online reward divided by the expected sum of the top $k$ draws. Each law is known to the online rule, is nonnegative and has finite positive mean. The law may change with the horizon. The [coverage formulation](https://doi.org/10.1287/moor.2023.0221) and the compact minimizing pair identify the ratio used in the [preprint](turn.pdf). This paper asks the stronger question of realizing the two optimum edge flows by erasing one rejection.

## Rational calculations

The [primary proof](anc/proof.py) uses trial flows, supporting tangents and a backward path recursion. Its [results](verified/proof.txt) bracket 44 original infima to width $10^{-40}$. The proof bounds all optimal flows simultaneously. Secants locate grouped masses even at a repeated price. The contraction argument and exclusion of a contact between the two grouped cells identify the exact ties at 12, 14 and 37 draws. This argument uses the inequalities in Section 4, independently of how the trial numbers were chosen.

The [second program](anc/forward.py) independently propagates paths in temporal order, uses binomial tail probabilities for the tangents, checks a bound using the spread of complete path values and constructs marked flows with the required marginals. Its [results](verified/forward.txt) agree on the ratio brackets and on the first failure at 42 draws. Both programs verify upper and lower bounds on the minimum simultaneous loss by the [two extra records](anc/joint.txt). They use opposite terminal prices in the two path maxima. The weighted sum of the resulting bounds excludes both losses being as small as the lower endpoint. Two directly coupled trial flows give the upper endpoint.

The [17 adverse tests](verified/controls.txt) include duplicate cells, moved cutoffs and tangents, a broken price tie, reversed terminal payments, shifted ratio bounds and attempts to couple incompatible flows. The [encoder](anc/encode.py) also regenerates the two smaller tables [byte for byte](verified/encode.txt). The table data themselves are checked by the Lean kernel.

## Formal statements

[TurnFlow](../monotonicity/lean/Prophet58/TurnFlow.lean) converts the integer tests to beta-mass bounds. [TurnSupply](../monotonicity/lean/Prophet58/TurnSupply.lean) and [TurnMinor](../monotonicity/lean/Prophet58/TurnMinor.lean) control the integral errors. [TurnWalk](../monotonicity/lean/Prophet58/TurnWalk.lean) proves the signed bound for allocated trees. [TurnRoot](../monotonicity/lean/Prophet58/TurnRoot.lean) specializes to calibration at the true infimum. [TurnTilt](../monotonicity/lean/Prophet58/TurnTilt.lean) proves the opposite probability bounds at 41 and 42.

The statements in Lean concern every instance of [Calibration](../monotonicity/lean/Prophet58/Calibrated.lean) at the two horizons. This structure includes a label schedule, validity of the deletion process and pricing inequalities. The argument for the event bound uses the budget constraints, allocation and pooled law. Section 7 of the paper proves the probability bounds under these latter conditions.

[TurnEvent](../monotonicity/lean/Prophet58/TurnEvent.lean) proves the implication for words and identifies the corresponding tree average. [TurnComplete](../monotonicity/lean/Prophet58/TurnComplete.lean) proves the strict decrease of the product-law infimum and excludes the proposed coupling of calibrated trees. The argument excludes any finite nonnegative weights with the two stated moments, even without normalization. The application also checks private randomization.

The [41 reports](verified/lean.txt) cover six statements in the [standalone application](anc/Check.lean) and 35 declarations of the eleven new modules. The allowed axioms are propositional extensionality, classical choice and quotient soundness. The [application controls](verified/pin.txt) reject changes to each of the six statements as identified by its report line, and changes that preserve the report list. The [source controls](verified/sources.txt) reject a missing module and one altered byte.

The all-horizon stability and uniqueness results, identification of arbitrary optimal flows with calibratable policies, the earlier positive couplings, the price classification, the five- and seven-choice examples and the sharp simultaneous loss are mathematical results of the preprint. These claims lie outside the Lean proof.

## Independent readings

Two internal Codex reviews read the same frozen problem, draft and witnesses in separate fresh contexts. The mathematical reading tested the reconstruction on the three tied instances and on all admissible pairings through six rejections. It led to an explicit statement of the one-way implication between terminal events. The arithmetic reading enumerated 423,175 words independently, recovered all 44 brackets and all 41 nontrivial adjacent margin reports, and constructed a marked decomposition for the joint witness. It also checked the sign change at the next integer in Theorem 6.1 and tested a defective cutoff.

A fresh formal review recomputed the polynomial integrals and compared all affine functions at both ends of every assigned interval. The largest balance error was below $9.19\cdot10^{-14}$. The signed bounds gave $\pi_{41}\le0.04031792954436$ and $\pi_{42}\ge0.04034962489690$ after outward rounding. The implication held for all 34,440 valid word and rank pairs. The reverse implication failed for two pairs. The reading prompted the clarification about the additional calibration fields in the formal statement. The 134 entries of the Lean inventory and all 41 reports were checked against the review inputs. All 142 ancillary files in the final archive agree byte for byte with the application run against the pinned project objects.

## Publication checks

The [source archive](arxiv.tar.gz) contains 143 files, including the [130 local Lean modules](audit/lean.sha256) and the dependency pins. The [archive generator](audit/package.py) reconstructs the import closure. Two clean extractions each compiled with three pdfLaTeX passes produced identical 17-page PDFs. All rendered pages were inspected, using byte comparisons for unchanged pages. The final logs had no warnings or box diagnostics.

| File | SHA-256 |
| --- | --- |
| `turn.tex` | `e941b21bb8d35b885a6082fc8c9e48d177e8caaf0836ea2453f28a8ef92b255e` |
| `turn.pdf` | `614b2f8a4e08ac70ec2a58e236b63f5bfe20a786c9f49bc046e46f6de4d54e4e` |
| `arxiv.tar.gz` | `fa56b2e6628bd10c9a56d5b689fa88e735742701c94c8a7ae953852d65c56f61` |

## Contributions

Nazeeh Abdul-Hadi selected the problem, specified the known-law model, directed the two-choice investigation and required a uniform transfer, the shared dual correction, exact tests, independent review, formalization and a reproducible publication package. OpenAI Codex developed the arguments and implementations, wrote the manuscript, carried out the computations and conducted internal reviews in separate contexts. The article has not been submitted to arXiv or externally refereed.
