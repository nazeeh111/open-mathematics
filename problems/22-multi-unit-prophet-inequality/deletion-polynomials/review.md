# Verification of the deletion cost

## Scope

For [ORdős 58](https://ordos-problems.github.io/problems/kunit-prophet-iid-monotonicity-in-T.html) the law at each horizon is known to the decision maker. It is nonnegative and has finite positive mean. The [transfer](../monotonicity/monotonicity.pdf) takes a single calibrated tree at the longer horizon and uses it against every shorter law. Section 7 of the [paper](coins.pdf) gives the common incoming mass at each decision and the integration step before the shorter infimum. The [earlier loss bound](../stopped-moment/) is used for $k,M\ge4$. The [first three steps](../affine-bounds/) are handled separately.

The unrestricted control has $M$ rejections and any finite number of selections. It need not obey the constraints on the longer policy. Its sharp expansion in Theorem 1.1 applies to this supremum alone. For fixed $k$ and unbounded $M$ it grows without bound while $k(1-v_{k,N})\le k$. The [original proof](../monotonicity/) limits the selection probabilities and bounds the cost of using them.

## Related results

* [Chudnovsky and Seymour](https://doi.org/10.1016/j.jctb.2006.06.001) and [Leake and Ryder](https://doi.org/10.5802/alco.63) give background for the real zeros of the finite recurrence. The weighted recurrence of [Ahlberg and Alexandersson, Lemma 42](https://arxiv.org/pdf/2605.03473v2#page=21) gives interlacing after division by $d_i=\prod_{j=1}^i(1-q_j)$ when $q_j<1$ for all $j$. The corresponding weight in their recurrence is $q_i d_{L_i}/d_i$. Continuity allows a zero coefficient. Section 2 includes a direct proof, then bounds changes of the parameters by increments of the deletion state. The factorization into Bernoulli trials is classical. See [Tang and Tang](https://doi.org/10.1214/22-STS852).
* The extremal reduction uses [Hoeffding](https://doi.org/10.1214/aoms/1177728178) and [Mattner](https://arxiv.org/abs/2204.06040v1). [Elezović](https://arxiv.org/abs/2608.06232v1) treats binomial deviations and their expansions. Section 3 bounds the deviation for arbitrary Bernoulli probabilities with integer total mean. The correction in Section 5 uses cumulant estimates specific to the deletion process.
* The public search for the adjacent problem is recorded in the [project status](../status.md). I did not locate a previous calculation of the deletion supremum or its second coefficient. The finite sign for the whole range already follows from the [earlier comparison](../monotonicity/). The larger coefficients on the two narrower ranges improve the [uniform bound](../stopped-moment/).

## Independent readings

Four separate internal Codex reviewers read fixed copies of the manuscript and the relevant proof inputs in fresh contexts. They examined the representation and interlacing, the variance bounds and expansion, the exceptional budgets, and the deviation inequality and transfer to the original problem. No material discrepancy was found. These were bounded internal AI reviews. External review of this manuscript remains outstanding.

The first reading prompted an explicit $M\ge2$ condition at the first use of the splitting construction. The expansion reading independently recovered the second coefficient, including the contribution of the lattice correction. The arithmetic reading supplied a strictly interior finite policy for the failed correction, incorporated and replayed below. The application reading checked both sides of the stopping rule, the law quantifiers and the three advertised lower bounds. The independent readers used the earlier project proofs in their stated ranges.

## Exact arithmetic

* The [primary calculation](anc/bounds.py) encloses the subcell of the power function by integer exponentiation. It maximizes a fractional linear expression at the endpoints, rounding upward. The [record](verified/bounds.txt) includes 1,973,538 endpoint evaluations for $2\le M\le28$. The least margin in the squared comparison exceeds $0.18$ at $M=3$. The argument from 29 onwards uses the analytic comparison in Section 4.
* The [second calculation](audit/independent.py) uses 150 intervals per unit in place of 128, integer Newton iteration, a different scale and separate bounds on the interpolation and denominator. The sign of the increment determines which denominator to use. All 27 budgets pass. The code also integrates the unshifted powers for the variance estimate and computes the moments recursively. The resulting coefficient is $894194837206061519/1614144280000000000$ in [both calculations](verified/independent.txt).
* At $M=7$ the three lower bounds are $382560567823/2^{40}$ by supporting lines, $17403342820681/(5\cdot10^{13})$ by a different mesh, and $382684028521/2^{40}$ by the policy with 57,344 slots. Each exceeds $\sqrt{49/(108\pi)}(1-3/35)$. This rules out a stronger auxiliary bound on $Z_M$. It gives no reversal of the adjacent comparison of infima.

## Lean

[CoinComplete](../monotonicity/lean/Prophet58/CoinComplete.lean) proves Theorem 8.1 using the fundamental theorem of algebra from Mathlib and the earlier [stopped-moment calculation](../monotonicity/lean/Prophet58/MomentComplete.lean). The cost proof handles every finite admissible tree for $M\ge13$ without a table of upper prices. It bounds $Z$ by $(399/1000)\sqrt{7M/54}$ using grids of arbitrary fineness. For $M\ge13$ and $k\ge8M$, assuming also that either $M\ge57$ or $k\ge8M+640$, the [direct applications](anc/Check.lean) prove the strict decrease by more than $D/(4000M(N-1))$ including for an independent private seed. The two infima and the optimal rewards are explicit in the statements.

The [145 dependency reports](verified/lean.txt) cover 137 new declarations, six previous ones and the two applications. The permitted axioms are propositional extensionality, classical choice and quotient soundness. The [source test](audit/direct.py) rejects an omission, a substitution or a changed source with unchanged report names. See its [record](verified/pin.txt). The application was run against the built Lean 4.19.0 project after checking the original sources against the full import closure of the archive, the dependency revisions and the project configuration.

The limiting polynomial law, variance correction, Fourier expansion, sharper range of Theorem 1.2 and the finite integer experiments have their own mathematical or arithmetic proofs outside Lean.

A fifth Codex reader traced Theorem 8.1 and both direct applications through the product model, the feedback tree, the polynomial estimate and the transfer. The initial diagnostic script named a missing alias for a previous theorem. The corrected script requests the actual result `Moment.Jet.checked`. This change affected a report request and its integrity check. All proof terms are unchanged. The reader observed that the output of the direct application alone could not identify the build. The two archive applications checked every imported source and all nine pinned dependency revisions, including Mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Their Lean 4.19.0 transcripts agree byte for byte. The SHA-256 digest from the Lean version through the validation of the 145 reports is `10cad71759e02bbf00b604e6cb89ad38723e7568e03a5bd55c544220b3f29ad4`. The build and the joint traversal of 884 declarations supply additional evidence for the shared library. The final literature revision adds the citation to Ahlberg and Alexandersson. I checked that every one of the 166 ancillary files in the revised archive agrees byte for byte with the original source package, and repeated the direct application on the final archive.

## Publication files

The source archive contains the amsart manuscript and 166 ancillary files. Two fresh extractions and three passes of pdfLaTeX on each, with shell escape disabled, yielded the same 19-page PDF. There were no warnings or box diagnostics in the final logs. Every rendered page was inspected, with byte comparisons for unchanged pages.

| File | SHA-256 |
| --- | --- |
| `coins.tex` | `a2fd23dc8c75ba2df9426f9396143776f71ef3ce322aa2d4bf0b2eb99105e947` |
| `coins.pdf` | `417deac68ab3179086e5398718657eb5121d570722da5a5dac4b6456558ec4f4` |
| `arxiv.tar.gz` | `fd200e328bd25b4043f3c425238a20dc25cfcc07279ad7d55cb9e1ed7c6035ca` |

## Contributions

Nazeeh Abdul-Hadi selected the problem, specified the known-law model, directed the two-choice investigation and required a uniform transfer, the shared dual correction, exact tests, independent review, formalization and a reproducible publication package. OpenAI Codex developed the arguments and implementations, wrote the manuscript, carried out the computations and conducted internal reviews in separate contexts. The article has not been submitted to arXiv or externally refereed.
