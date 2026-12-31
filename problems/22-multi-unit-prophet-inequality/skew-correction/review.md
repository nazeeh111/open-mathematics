# Verification of the signed Gaussian comparison

**Update, 31 December 2026.** For the current formal reduction use [the new case lookup](../horizon-comparison/audit/cases.py). For the external comparison use the [corrected second calculation](../horizon-comparison/correction.md). The formal results here are independent of that program.

## Scope

The [statement of ORdős 58](https://ordos-problems.github.io/problems/kunit-prophet-iid-monotonicity-in-T.html) asks for a comparison of the infima over known i.i.d. laws at adjacent horizons. The proof uses a calibrated tree for the longer infimum and obtains an inequality uniform in the shorter law. The online and prophet objectives are defined on the same law in each ratio. [Jiang, Ma and Zhang](https://doi.org/10.1287/moor.2023.0221) characterize the tight finite ratios by coverage. [Fang](https://hexagonmath.org/pdf/2612.00548v1) compares the two-choice values with the limiting one.

A [research note by Adrián Vázquez Velasco](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/0935a94b09d2933f408bdc0b854e8acc02c5f527/partials/r389-adjacent-prophet/PROOF.md) proves an eventual adjacent comparison for each fixed capacity from 2 through 10. Its proof uses a different first variation and a compensated sum. An independent scalar implementation of Section 5 using wide integer products reproduced all nine final numerators. The fixed-capacity statement leaves the general finite-horizon question open.

The [paper](skew.pdf) gives a quantitative estimate when $D^2=kM/N\ge625$. For $D\ge43$ this improves the [earlier uniform coefficient](../uniform-lower-bound/) of $1/400$. The [previous Gaussian estimate](../gaussian-comparison/) gives a better bound for $D>176$. The comparison for every capacity at $N\ge24{,}245$ or $M\ge23{,}603$ uses the new estimate together with earlier results.

## Proof in Lean 4

The [direct application](anc/Check.lean) has nine theorems and checks 171 more from the library. The [180 reports](verified/lean.txt) allow only propositional extensionality, classical choice and quotient soundness. The [verifier](anc/verify.sh) checks the pinned source inventory, four generated files and the application source before inspecting the axiom reports.

* [The signed reserves](../monotonicity/lean/Prophet58/SkewClocks.lean) control the admissible correction along each path. [SkewCushion](../monotonicity/lean/Prophet58/SkewCushion.lean) and [SkewEnd](../monotonicity/lean/Prophet58/SkewEnd.lean) give the positive-part bound.
* [SkewTime](../monotonicity/lean/Prophet58/SkewTime.lean) and [SkewSpace](../monotonicity/lean/Prophet58/SkewSpace.lean) give the one-step expansions. [SkewMoments](../monotonicity/lean/Prophet58/SkewMoments.lean), [SkewCoefficients](../monotonicity/lean/Prophet58/SkewCoefficients.lean) and [SkewCombine](../monotonicity/lean/Prophet58/SkewCombine.lean) bound the conditional terms. [SkewPool](../monotonicity/lean/Prophet58/SkewPool.lean) controls the total charge by the beta law of the pooled labels.
* [SkewWalk](../monotonicity/lean/Prophet58/SkewWalk.lean) gives the tree bound. [SkewComplete](../monotonicity/lean/Prophet58/SkewComplete.lean) applies the comparison to the original infima and to independent randomization, and proves the lower bound above the limit. [SkewFinal](../monotonicity/lean/Prophet58/SkewFinal.lean) combines the comparison with the earlier estimates. [SkewDomain](../monotonicity/lean/Prophet58/SkewDomain.lean) verifies the intervals and their extreme pairs, and [SkewCount](../monotonicity/lean/Prophet58/SkewCount.lean) proves the exact count.

The finite reduction retains the 12,743,538 pairs specified in Theorem 8.1. Further estimates can apply inside this set. The proof uses earlier results on the [first seventeen rejection budgets](../cutoff-transitions/), on [long horizons](../rescaling/) and on [unrestricted deletion](../deletion-polynomials/). It avoids the two large general cost computations in the [all-horizon argument](../uniform-lower-bound/). The present Lean proof does not establish all the comparisons in the displayed set.

## Replays and independent review

The scalar tests include the Gaussian obstacle, the cubic majorant for a beta tail and the final quadratic inequality. The [constants](verified/scalars.txt) are rational. The [square decompositions](verified/squares.txt) and [tensor Bernstein calculation](verified/cube.txt) correspond to the four files reproduced by the [encoder](anc/encode.py). The [second computation](anc/alternate.py) evaluates the Gaussian inequalities by a fractional-linear change of variable on the half-line. It solves interpolation systems with rational entries and [recovers](verified/alternate.txt) both polynomial minima. The [two count calculations](verified/count.txt) traverse opposite coordinates. The [arithmetic tests](verified/controls.txt) rejected all nine altered inputs. The [source checks](verified/sources.txt) rejected an omitted module and a one-byte change. The [application checks](verified/pin.txt) rejected omission and substitution for each direct theorem and a change preserving every report name.

Two internal Codex reviews used the same fixed mathematical inputs in separate fresh contexts. Both recovered the conditional expansion, the polynomial estimates and the residual count. One tested reversal of the signed update and found nonzero coefficients. The arithmetic review also noted an overlap of the finite set with the earlier unrestricted deletion inequality. This is why the cardinality is stated for the particular set of Theorem 8.1. A separate formal review traced the original product model and the cost proof. It independently checked every table value for the 2,612 capacities from 5 through 2,616, all 709 inventory entries and the 180 dependency reports. The paper and the code extend the budget table by different constants above 2,616. The disjunction admits every larger capacity without consulting that table. Both counts and the verified reduction are independent of its extension. The review used the direct application against the pinned project objects. All 720 verification inputs are byte-identical in the final typesetting archive.

## How the two cost calculations cover the finite set

The [repository audit in Lean](audit/Families.lean) partitions the exact set in [SkewCount](../monotonicity/lean/Prophet58/SkewCount.lean). Coordinates are $k$ and $M=T+1-k$. The following counts use the additional restrictions in §8 of the paper in every row.

| Conditions within the finite set | Pairs | Rows used by the audit |
| --- | ---: | ---: |
| $M\le3000$ or $k\le15$ | 4,778,733 | 18,347 rectangles |
| $M\ge3001$ and $16\le k\le720$ | 7,916,298 | 28 strips |
| $M\ge3001$ and $k\ge721$ | 48,507 | 1 box |

For $5\le k\le15$ the upper bound on $M$ is at most $5899$. In the third range, $k\le789$, $M\le4694$, $24<D<25$ and $1/8<k/(k+M)<1/4$. Thus row 41 of the [continuous tests](../uniform-lower-bound/anc/bands.txt) covers the whole third range. The [six extra Lean reports](verified/families.txt) concern this partition and its size. They are separate from the 180 reports for the article.

The [integer check](audit/residual.py) constructs the set again using one bit per capacity at fixed $M$. It checks the scalar comparisons for the recorded outputs of both cost programs and assigns each pair to the first matching row of its family. The row counts record this order of assignment. Removing rectangle 55, strip 12 or box 41 in separate trials exposes $(k,T)=(5,22),(16,3016),(721,3721)$, respectively. See the [transcript](verified/residual.txt).

This check links the domains and final inequalities. To verify the underlying local bounds on the deletion cost, run the [two full computations](../uniform-lower-bound/anc/replay.sh). Those computations remain outside Lean.

## Publication checks

Two extractions of the [721-file source archive](arxiv.tar.gz) produced identical 16-page PDFs after three pdfLaTeX passes each. All pages were inspected, using byte comparisons for unchanged renderings. The final logs had no warnings or box diagnostics. The [archive generator](audit/package.py) checks the inventory of 705 project modules and four configuration and root files.

| File | SHA-256 |
| --- | --- |
| `skew.tex` | `7ffe0b2b93e96ef269c5413622aed4a1c61f6ccc3f46677aa84d21a10677466f` |
| `skew.pdf` | `2d1ed5206de613866a473b95da6d19f0f2ea7483a0f724bbe99631cee22b818b` |
| `arxiv.tar.gz` | `0b60cfb27e53d370784a63ee51ab4aa2ef6a930dedaa191fc02035df61d57f49` |

## Contributions

Nazeeh Abdul-Hadi selected the problem, specified the known-law model, directed the two-choice investigation and required a uniform transfer, the shared dual correction, exact tests, independent review, formalization and a reproducible publication package. OpenAI Codex developed the arguments and implementations, wrote the manuscript, carried out the computations and conducted internal reviews in separate contexts. The article has not been submitted to arXiv or externally refereed.
