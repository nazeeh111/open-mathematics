# Verification of the rescaled comparison

## What is proved

The [statement of ORdős 58](https://ordos-problems.github.io/problems/kunit-prophet-iid-monotonicity-in-T.html) takes a separate infimum over laws at each horizon. [Jiang, Ma and Zhang](https://doi.org/10.1287/moor.2023.0221) characterize the tight finite values by coverage of reward levels. [Fang's two-choice theorem](https://hexagonmath.org/pdf/2612.00548v1) compares the finite values to their limit. The [general mathematical proof](../uniform-lower-bound/) of strict decrease at adjacent horizons uses two computational upper bounds on a deletion cost.

The [present paper](rescale.pdf) proves an estimate independent of those two computations. It extends the [long-horizon bound](../long-horizons/) to smaller rejection budgets with a weaker coefficient. The argument uses the sharp scale factor $\psi(u)$ in $\psi(u+(1-u)x)\ge\psi(u)\psi(x)$ for $0\le u,x\le1$ and $\psi(x)=1-x+x\log x$, extended at zero. The time change also affects the cost of a power of the selection odds. The corresponding coefficient is recomputed for each interval.

## Lean proof

The [application](anc/Check.lean) gives nine direct statements and checks 189 further theorems in the library. The [verifier](anc/verify.sh) checks the source inventory, two generated proof files, the independently specified application source and the [198 axiom reports](verified/lean.txt). The permitted dependencies are propositional extensionality, classical choice and quotient soundness. The [source tests](verified/sources.txt) rejected removal of an input and a one-byte change. The [application tests](verified/pin.txt) rejected an omission and a substitution for each direct statement, as well as a source change preserving every report name.

* [DilationMove](../monotonicity/lean/Prophet58/DilationMove.lean) gives the scale inequality. The direct statement verifies sharpness at zero. [DilationRise](../monotonicity/lean/Prophet58/DilationRise.lean) handles time steps crossing knots, and [DilationBill](../monotonicity/lean/Prophet58/DilationBill.lean) controls the change in the price.
* [DilationSource](../monotonicity/lean/Prophet58/DilationSource.lean) separates the requirements on the spline from the former combined acceptance test. [DilationBook](../monotonicity/lean/Prophet58/DilationBook.lean) uses the 970 interval proofs and all 79 new scalar tests. For example, the direct application proves that clearing six fields makes the earlier validity test fail for every table. It then verifies the new comparison for $1083\le k\le1179$, $M\ge35{,}000$ with the cleared table 22. The old comparisons retain their role in previously proved estimates on the complement of the finite set and in the stronger bound on the tail.
* [DilationComplete](../monotonicity/lean/Prophet58/DilationComplete.lean) proves the comparisons for the original product laws and for policies with an independent random seed. It gives strict decrease outside an explicit finite set and an equivalence for the universal weak comparison. The direct application checks the exact cardinality, the three maxima and their witnesses. [DilationLimit](../monotonicity/lean/Prophet58/DilationLimit.lean) bounds the distance to the limiting infimum of the decreasing tail.

This reduction leaves 145,319,847 pairs. It does not use every available comparison. For instance, the [short rejection ranges](../cutoff-transitions/) cover all pairs with at most 17 rejections. There is no claim here of a Lean verification of both general cost calculations.

## Replays and review

The [first program](anc/check.py) recomputes the scalar inequalities with integers and checks the [table parameters](anc/tables.txt) against the copied Lean declarations. The [second program](anc/alternate.py) uses rational arithmetic, a binomial expression for the price and an independent count in the other coordinate. [Both](verified/check.txt) [calculations](verified/alternate.txt) locate the smallest margin on row 67, with exact value $43{,}482{,}427/434{,}413{,}000{,}000$. The [negative controls](verified/controls.txt) include a price too small to bound the moment, a price too large for the required margin and breaks in the interval covering. Both checkers rejected all nine inputs. The [encoder](anc/encode.py) reproduced the [two generated proof files](verified/encode.txt).

Two internal Codex reviews in separate contexts checked the mathematical argument using pinned inputs. One reconstructed the most restrictive interval from its spline coefficients. Both readers identified the dependence of the old validity predicate on the earlier price estimates. The revised proof separates the price estimates as described above. A separate review of the proof interfaces checked all 589 source inventory entries and 198 ordered axiom reports. Independent evaluation of the 79 scalar rows and two counts of the remaining pairs agreed. The review distinguished the abstract potential in Section 3 from the specialization to the spline representation proved in Lean. The paper now states this scope explicitly. The direct application used the compiled project objects after checking all 585 imported proof sources and the dependency revisions against the archive.

## Publication checks

Two independent extractions of the [598-file source archive](arxiv.tar.gz) produced identical 12-page PDFs after three pdfLaTeX passes each. All pages were inspected, using byte comparisons for unchanged renderings. The final logs had no warnings or box diagnostics. The [archive generator](audit/package.py) checks the inventory of 585 project modules and four configuration and root files.

| File | SHA-256 |
| --- | --- |
| `rescale.tex` | `88ce28d3ad2924c54e83407296446a5423a5cd26182508af123be65cef54a0af` |
| `rescale.pdf` | `8a46a8df87f3bf2c0ac55e6a9569336379441f108ca9d87276e6a67b928b2851` |
| `arxiv.tar.gz` | `be676dab806dec67bffadee8e78feeaad7c92c5d9f1df6d23198b426a04f5ba8` |

## Contributions

Nazeeh Abdul-Hadi selected the problem, specified the known-law model, directed the two-choice investigation and required a uniform transfer, the shared dual correction, exact tests, independent review, formalization and a reproducible publication package. OpenAI Codex developed the arguments and implementations, wrote the manuscript, carried out the computations and conducted internal reviews in separate contexts. The article has not been submitted to arXiv or externally refereed.
