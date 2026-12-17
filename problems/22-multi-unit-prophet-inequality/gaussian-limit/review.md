# Verification of the large-capacity limit

## Claims and normalization

The [original problem](https://github.com/ordos-problems/ordos-problems.github.io/blob/3725a069dd8646288b92a6d29604a254f77c74fc/api/problems/kunit-prophet-iid-monotonicity-in-T.json) compares infima taken separately over laws. The [paper](limit.pdf) studies the same ratios. Both budgets diverge in the simultaneous limit. In Corollary 7.3 the horizon tends to infinity before the capacity. A weighted average of adjacent drops need not control any individual adjacent pair.

## Mathematical reading

Four independent internal readings of a fixed snapshot covered the policy reduction and approximation, the Brownian optimizer, the arithmetic, and the model in Lean. A fifth reading considered the revised allocation, blocking and summation arguments. These are internal checks by Codex in separate contexts. The paper has no claim of external refereeing.

* The finite allocation uses all live visits, even if a threshold rule leaves some slots unfilled. The separating vector is oriented by a feasible positive multiple of the root vector. The correction at zero converts the concave function back to an integrable ordinary law. The earlier [threshold theorem](../threshold-duality/) gives a stronger interval partition.
* The loss of coverage when a virtual rule is stopped is bounded simultaneously at every reward height. The [projection test](audit/projection.py) compares two seeded rules with their binary trees. Each has 3,456 outcomes. The excesses are $37/144$ and $143/432$. The beta call test includes possible stationary points between all knots.
* Two readers identified the need to specify when the increments are observed. Lemma 3.3 now requires observation by the end of each block. The [exact examples](audit/revelation.py) compare delayed and immediate observation with the same increments. Their respective costs are $1/2$ versus at most $1/8$, and $1$ versus at most $1/2$. In continuous time Section 3 uses the augmented canonical Brownian filtration.
* The terminal sign is unique because the residual has no atom at zero. Running two independent pasts with common future increments yields a monotone support. Independent copies of this pair and stopping at the first exit from a strict straddle exclude atoms at every interior time.
* Summation by parts gives the error $3\sqrt{D_b}$ in Corollary 7.1, with $D_b=\sqrt{kb/(k+b)}$. The initial error vanishes for a range starting at zero. The estimate does not use individual signs. The compact normalization in Lemma 7.2 includes lost live credits when dropping a uniformly sampled selection.

## Exact numerical checks

| Test | Quantity | Outward bound |
| --- | --- | ---: |
| [Time change](verified/lower.txt) | Lower bound | 0.1553647802 |
| [Separate time change calculation](verified/witness.txt) | Lower bound | 0.1553648616 |
| [Rounded control](verified/upper.txt) | Retained terminal positive part | 0.1574650441 |
| [Separate control calculation](verified/alternate.txt) | Full upper bound | 0.1574796260 |

The primary lower calculation uses 1,024 secants and 385 intervals for the coupling bound. The [independent program](audit/witness.py) uses 4,096 time intervals, a squared error bound and 451 intervals for the coupling. Both use the same five signed weights. The upper checks use the same [512-row table](anc/controller.json). The [primary computation](anc/upper.py) uses base $10^{48}$ and downward mass rounding at $10^{-23}$. The [second calculation](audit/alternate.py) uses base $2^{128}$, mass units $10^{-18}$, a finer strike grid and alternating Gaussian polynomials. A separate reviewer reproduced all four logs and compared the Gaussian enclosures across the two methods. Both upper calculations account for the omitted paths. All table entries are proposals whose validity is tested by the arithmetic.

## Formal scope

The local project has 80 proof modules. [VirtualComplete](../monotonicity/lean/Prophet58/VirtualComplete.lean) gives the finite bound with the infimum of expected excesses described by [VirtualEmbed](../monotonicity/lean/Prophet58/VirtualEmbed.lean). The virtual rules in Lean are binary trees, with one constant cutoff per exhausted suffix. The [direct statements](anc/Check.lean) cover a feasible record with the original loss, the two-sided comparison in the ordinary and seeded models, and the difference at two horizons. No unproved estimate for deletion costs enters these theorems.

An isolated extraction of the final archive rebuilt its local Lean modules with the pinned dependencies. The build resumed after interruptions, checking the ancillary inputs and package revisions again. Its 104 lines of signatures and verification output matched the direct application byte for byte.

The [68 axiom reports](verified/lean.txt) use at most propositional extensionality, classical choice and quotient soundness. The nine [negative tests](verified/pin.txt) reject omission or substitution of a required report and modification of the application with its report names unchanged. The informal reduction from general virtual controls to these trees, stochastic limits, numerical certificates and inverse-horizon expansion remain outside this Lean proof.

## Publication files

The [submission package](arxiv.tar.gz) contains 91 files. All 90 ancillary files agree between the reviewed calculation and the final package. Two clean extractions built the same 21-page PDF using three pdfLaTeX passes with shell escape disabled. The final logs had no warnings or box diagnostics. Every rendered page was inspected, using byte comparisons for pages identical to a previously inspected rendering.

| File | SHA-256 |
| --- | --- |
| `limit.tex` | `8f38aef46be246ec46cfbc99b1214c33b8db2aba988938fbea648bebaf1898d6` |
| `limit.pdf` | `b88a5746d3205540ebd955907fd7029597201c2d5ebb3f06e76a52527c84b140` |
| `arxiv.tar.gz` | `43b0d36037b51a9f8c682daf20eda1beeb52fe5f3c9fbf4c85cad5dd40aac331` |

## Contributions

Nazeeh Abdul-Hadi selected the problem, specified the known-law model, directed the two-choice investigation and required a uniform transfer, the shared dual correction, exact tests, independent review, formalization and a reproducible publication package. OpenAI Codex developed the arguments and implementations, wrote the manuscript, carried out the computations and conducted internal reviews in separate contexts. The article has not been submitted to arXiv or externally refereed.
