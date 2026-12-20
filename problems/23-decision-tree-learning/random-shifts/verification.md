# Verification, reproducibility and credit

The [paper](shifts.pdf) is an unrefereed preprint. It addresses two steps in the use of shifted polynomials for tree testing. [Bshouty and Haddad-Zaknoon](https://doi.org/10.4230/LIPIcs.STACS.2022.17) supply the original method. The polynomial-time output in Theorem 1.2 is a program for traversing a potentially large tree. The conditional negative answer for explicit output is due to [Molei Wang](../prior/). The [literature record](../direct/literature.md) gives the scope of the source check.

## Kernel replay

The [Linux job](https://github.com/nazeeh111/open-mathematics/actions/runs/50666833616/job/156341765529) ran the [pinned workflow](https://github.com/nazeeh111/open-mathematics/blob/c5c0c76d7f6084524dc9c3380b91d774ac2571c1/.github/workflows/verify-23.yml) on [this commit](https://github.com/nazeeh111/open-mathematics/commit/c5c0c76d7f6084524dc9c3380b91d774ac2571c1) with Lean 4.19 and the project mathlib revision. It checked **142 named results across 34 new proof modules**. The kernel replay covered 6,270 safe declarations in all 340 project modules and excluded 4,733 unsafe or partial compiler declarations. The only axioms found transitively were `propext`, `Quot.sound` and `Classical.choice`. The [independent statements](../barrier/lean/AnchorAcceptance.lean) include both the explicit conjunction and the training guarantee for a supplied table. There are no placeholders or problem-specific axioms in those proofs.

An [earlier run](https://github.com/nazeeh111/open-mathematics/actions/runs/50664813714/job/156335456389) stopped at duplicate generated equation `Direct.Anchor.low.eq_1`. The final import graph shares the equation across uses. The replay still rejects duplicate declarations. All 14 new [negative controls](../barrier/lean/reject_changes.py) and all 120 across the suites were rejected as intended.

* [Conjunction](../barrier/lean/Direct/AnchorAnd.lean) and [26-bit example](../barrier/lean/Direct/AnchorExample.lean) construct an actual 27-leaf tree, specify the five-element set before observing answers and establish the strict rational inequality. [Counting](../barrier/lean/Direct/AnchorMass.lean), [path tails](../barrier/lean/Direct/AnchorTail.lean) and [reachability](../barrier/lean/Direct/AnchorReach.lean) bound the union over sets of revealed bits. [Shifted polynomials](../barrier/lean/Direct/AnchorSum.lean) and [isolation](../barrier/lean/Direct/AnchorIsolate.lean) cover truncation and a sufficient condition for a common disagreement over every field.
* [Search](../barrier/lean/Direct/AnchorSearch.lean), [pin requirements](../barrier/lean/Direct/AnchorDemand.lean) and [achievement](../barrier/lean/Direct/AnchorAll.lean) produce a fresh search on trees satisfying the private-variable and zero-alternative conditions. The design of the depth schedule, its size and the isolation probabilities for that schedule are written arguments.
* [Support counts](../barrier/lean/Direct/AnchorCount.lean), [large terms](../barrier/lean/Direct/AnchorDanger.lean), [marks](../barrier/lean/Direct/AnchorTrack.lean), [progress](../barrier/lean/Direct/AnchorProgress.lean) and [reply counts](../barrier/lean/Direct/AnchorCoin.lean) control the [decision tree](../barrier/lean/Direct/AnchorPlan.lean). The [risk proof](../barrier/lean/Direct/AnchorFinal.lean) and [output theorem](../barrier/lean/Direct/AnchorOutput.lean) give Proposition 5.1 with rational budgets. They use a fixed field and classical choice of an eligible index. They include relabeling to the original input coordinates and independence of coefficients at and above the upper cutoff. This is an existence proof with a concrete recursive tree definition. It starts with exact coefficients.

The sharp order in Theorem 1.1, the characteristic-dependent limit, asymptotic calibration, acquisition of the table, bit costs, the printed tester analysis, dimension reduction and the lower bound in Section 8 use written proofs. The scripts below test finite instances. No formal proof of those remaining statements or of the entire tester is claimed.

From the problem directory, after installing the pinned dependencies, run

~~~sh
cd barrier/lean
lake build Barrier Direct Profile
lake env lean -DwarningAsError=true AnchorAcceptance.lean
lake env lean -DwarningAsError=true --run Replay.lean all
python3 -BO reject_changes.py
~~~

## Exact and numerical checks

Each script writes a JSON report on standard output. The [instructions](README.md#reproduction) compare the reports byte for byte. All seven reproduced on Linux with Python assertions disabled.

* [Paths](code/paths.py) checks the 65,780 choices of five zeros, small truth tables, reachable restrictions, unions of path events and truncation cancellations. [Tails](code/tails.py) compares exact binomial counts and characteristic-dependent predictions. [Search](code/hunt.py) checks feasibility and isolation by direct search and recursive counting, with the latter reaching a 5,088-leaf example.
* [Traversal](code/walk.py) builds 24,576 trees and tests 196,608 traversals. Deliberately small budgets expose errors and test the exclusions in the proof. Exact rational comparisons determine the larger theoretical stopping budgets.
* [Training](code/batch.py) checks 524,288 bucket identities, including 22 rank-deficient matrices, and 40,960 coefficient comparisons in the squared-error calculation. A reduced-parameter experiment uses 230,113 actual membership queries chosen before any answers on a 257-bit input. It recovers all 17 Walsh terms and checks the converted list at 256 shifts and five cutoffs. This is an experiment on one target. The guarantee in Section 6 uses larger budgets.
* [Testing](code/tester.py) uses integer arithmetic for the majority example at $s=2^{128}$. It enumerates the 1,024 reduced gate cases, finding 128 in which the last conditional test rejects, and checks 2,048 resampling identities and 442,368 signed projections. For the majority distance estimate it uses the conservative bound $R=2^{20}\cdot133^2$. The proof holds throughout the stated asymptotic range of caps. No truth table of exponential dimension is being enumerated.
* [Counts](code/counts.py) tests 77,184 families of finite differences by greatest common divisors, 18,072 coordinate counts by inversion and two small balanced selectors, with 524,288 inputs for the larger one. The parameter calculations for large examples are arithmetic checks. A negative control translates the polynomial additively by 2 in the three-element field. It has only 92 occurrences per coordinate at dimension 13, below the bound 128 for Boolean shifts. All shifts in the theorem are bit flips.

## Manuscript and contributions

The [packaging script](package_preprint.py) creates a one-file source bundle and builds twice from clean extractions using pdfLaTeX. The checked runs under TeX Live 2026 produced identical 18-page PDFs. Each page was rendered and inspected. Checks covered the title and author, 22 embedded fonts, 66 internal links, 14 cited references and the 14 external destinations. The PDF SHA-256 is `53cd11e8a511152885f9b97077385daddbb48970251a16232e0823f37de04995`.

Nazeeh Abdul-Hadi selected and specified the problem, directed the continuing investigation and set the verification and publication standards. Codex developed the arguments, wrote the formal proofs and tests, and prepared the manuscript. Fresh internal AI reviews examined the sharp tails, the use of fresh bits and the polynomial lower bound. Separate readers checked the assembled paper against the cited hypotheses and pseudocode. These checks prompted explicit integer conventions for the budgets, a definition of the Boolean shifts throughout Section 8 and agreement on decoding a zero measurement. A further comparison of the two decoders matched all 2,120 cases on up to three bits with a one-row hashing matrix and distinct coordinate colors. These are internal checks, without external peer review or arXiv submission.
