# Scope, sources and reproducibility

## What has been proved

Both algorithms return ordinary Boolean decision trees. Neither evaluates a shared circuit or queries the target after training. The probability space for the error bound consists of independent fair input bits. The algorithms are deterministic and so satisfy the success probability requirement under their stated promises. Time is measured in bit operations and includes output length. The constants in the height estimate are large. These are polynomial-time guarantees for parameter ranges in the [article](intervals.pdf#page=2), with no claim that the worst-case bound is practical.

* The [first learner](code/alternate.py) takes a bound $b=qk$. For a Boolean combination of $q$ increasing $k$-DNFs, it can infer all required alternation thresholds on a restricted cube by queries with at most $b$ free ones. Signed subcube sparsity bounds the number of maximal points just below the final threshold. The learner never obtains the expansion, the DNFs, their outer rule or a size bound.
* The [second learner](code/learner.py) takes the dimension, accuracy, leaf bound and gate parameters. It uses [recovery](../weighted-gates/code/recover.py), checks whether a set of marks admits four relevant members at once, and [prices the changes of coefficients](code/intervals.py) for supports of size at most three. It can choose marks from the recovered expression. [Definition 1.3](intervals.pdf#page=3) requires all functions on their own inputs to be increasing, including before substitution. The height counts each passage through an unmarked position of a width gate. Bounded height here need not bound the number of nested gates.
* [Section 8](intervals.pdf#page=20) separates the sufficient conditions and identifies a failure of the coefficient test at four. In the example $x_1x_2x_3\lor x_4(x_1\lor x_2\lor x_3)$ every position matters and the full coefficient vanishes. An exact tree must have a path using all four. Fixing any one of the first three to zero leaves the AND of a bit with a two-bit OR, and fixing the fourth to zero leaves a three-bit AND. Each needs depth three. This obstruction applies to one way of charging for a query order.

## Lean 4

[The verification revision](https://github.com/nazeeh111/open-mathematics/commit/f924e33588db6b67f5c81b3cedf9cab229bf6bd7) pins the [Linux workflow](https://github.com/nazeeh111/open-mathematics/blob/f924e33588db6b67f5c81b3cedf9cab229bf6bd7/.github/workflows/verify-23.yml). [This job](https://github.com/nazeeh111/open-mathematics/actions/runs/51951015949/job/160622721941) reproduced all eight reports byte for byte and replayed the proofs with Lean 4.19. The release uses the same implementation, reports and Lean files. The extra [example exporter](example.py) was checked separately.

[Kernel replay](../barrier/lean/Replay.lean) checked 8,510 safe declarations across 539 project modules. It excluded 5,726 unsafe or partial compiler declarations. This count comes from the replay log before the test-only correction below. The rerun used byte-identical Lean files and passed every step. The added 15 project modules contributed 155 safe declarations including 55 named theorems. The dependency audit found only `propext`, `Quot.sound` and `Classical.choice`. There are no placeholders or problem-specific axioms. The [independent consumers](../barrier/lean/SliceAcceptance.lean) are separate from the modules under test. [Negative controls](../barrier/lean/reject_changes.py) rejected 224 altered claims and checks across all suites, including twelve for this work. An [earlier run](https://github.com/nazeeh111/open-mathematics/actions/runs/51947220073/job/160610787380) timed out inside Lean while checking a changed power. We replaced the expensive power comparisons with changes to the conclusions and premises that give explicit type errors. These controls test whether an altered claim still typechecks with the supplied proof. They do not assert that every strengthening is false.

| Formal entry point | Scope |
| --- | --- |
| [Difference](../barrier/lean/Direct/SliceDifference.lean) and [catalogue](../barrier/lean/Direct/SliceCatalog.lean) | An inclusion-maximal nonzero word yields a contributing cube with the required missing pins. The list after deletion has bounded size and weight. |
| [Avoidance](../barrier/lean/Direct/SliceAvoid.lean) and [colors](../barrier/lean/Direct/SliceColors.lean) | Count colorings and obtain sufficiently many good colors at once. |
| [Merge](../barrier/lean/Direct/SliceMerge.lean), [code](../barrier/lean/Direct/SliceCode.lean) and [faces](../barrier/lean/Direct/SliceCharts.lean) | Allow one omission per position, record the choices and extend on the faces that keep a witness. |
| [Interpolation](../barrier/lean/Direct/SliceInterpolate.lean) and [estimate](../barrier/lean/Direct/SliceEstimate.lean) | Theorem 1.1 for natural-number prices and natural charge bound over any ring. Here $B$ in the code is a family of generators of the forbidden upset. The proof constructs the cover and proves the stated bound with $Q(a)=4(a+1)(4(a+1)+10)$. |
| [Levels](../barrier/lean/Direct/SliceLevels.lean) | Under the interval and maximality hypotheses the count holds with $Q(a)$. A sequence with $t$ strict increases and final value at most $t$ must take every value from zero to $t$. |
| [Ternary](../barrier/lean/Direct/SliceTernary.lean) | Nonvanishing and the interval calculation for essential increasing three-bit tables encoded by the six nontrivial entries. |
| [Masks](../barrier/lean/Direct/SliceMasks.lean), [moments](../barrier/lean/Direct/SliceMoments.lean), [costs](../barrier/lean/Direct/SliceFunds.lean) and [total](../barrier/lean/Direct/SliceTotal.lean) | Bound the sum over sets of at most three marks by $16kV$ under the zero-leaf comparison, choose a distinguishing index and combine the individual cover bounds with a common denominator. |

The Lean results do not establish the entire learning theorem. The sharper linear exponent in Proposition 2.2, real prices in the written version, extraction of the interval hypotheses from the target, comparison of arbitrary interleavings, fractional cover construction, separation results, running time and both complete accuracy guarantees use written proofs. The formal development does not certify the Python source.

## Finite replay

Use the [reproduction commands](README.md#reproduce-the-eight-reports-and-the-preprint). All checks use integers or exact fractions. Every test below contributes to the Linux replay.

| Report | Check |
| --- | --- |
| [Interpolation](code/interpolation.json) | Delete colors, compute maximal points and combine them for three disjoint-block instances and a signed instance with negative pins and cancellations. |
| [Coefficients](code/profiles.json) | Check the intervals for up to three marks and stage calculations for every increasing table and proposed marking through four positions. The four-bit example survives as a regression case. An injected zero is rejected. |
| [Alternation](code/levels.json) | Test all 278 Boolean functions on at most three bits. Compare every restriction on three bits with a separate longest-chain recurrence. Test all 256 outer rules on three overlapping predicates, then a twelve-bit example with 239 mistakes in 4,096 words. |
| [Increasing targets](code/census.json) | Use the minimum exact leaf counts for all 7,780 targets through five bits. All 245,472 labels agree. Output size can exceed the supplied bound. |
| [Hidden families](code/families_test.json) | Learn from membership on 16 and 21 bits, with both orientations. Check each leaf at both extremes using monotonicity. In the 21-bit examples the computed height drops from two to one. |
| [Fractional prices](code/fractions_test.json) | Check optima $3/2$ and $7/3$. The latter costs $5/2$ with the implemented approximation. Two hidden ten-bit instances force an actual fractional stage in the recovered plan. Each shortened tree makes twelve errors. |
| [Raw comparisons](code/optimal.json) | Optimize over the next raw bit in 3,325 compositions. Doubling the weak positions changes 1,368 optima. Also check 3,667 complete plans on 603,136 words and 284 interrupted executions. |
| [Shortening](code/short.json) | For each orientation of the 16-bit example compare the actual errors on the whole cube to the exact mass of unfinished paths. |

In a further [export](example.py), the emitted tree reproduces the table at every stopping depth. The unshortened tree has depth 13, with every leaf reached. At depth ten, 3,584 inputs are unfinished, of which 1,792 are positive. This uses all 65,536 labels for checking. The learner itself used 5,846 distinct membership queries.

## Literature and scope of the advance

The [original problem](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4) and the [reduction audit](../gate-rank/literature.md) distinguish the monotone milestone from the general case. The [prior audit](../prior/) checks Wang's Theorem 1.1 and Appendix B. That conditional reduction uses general targets. It gives no negative result for the promises here. The [influence algorithm](https://arxiv.org/abs/2109.00637) and the [polynomial-time Fourier learner](https://doi.org/10.1137/060669309) do not supply polynomial-time explicit tree output for every increasing target and variable accuracy.

The search through 26 December 2026 included primary papers, public proof and formalization leads from the audit, and the branch tips of this repository. The comparison includes the companion work on [partial lists](../gate-rank/certificates.pdf) and [incidence](../gate-rank/incidence.pdf) at [this revision](https://github.com/nazeeh111/open-mathematics/commit/7ad45fbb7768642850b8fb72f3b6d4dd3a9688bb). I found no proof resolving the general monotone case or giving the same two guarantees. The searches cannot certify absence or establish priority.

* Chattopadhyay, Dahiya and Lovett [compare exact and approximate generalized monomial representations](https://eccc.weizmann.ac.il/report/2025/101/) and [develop restriction trees](https://eccc.weizmann.ac.il/report/2025/172/). Liu treats [symmetric functions](https://arxiv.org/abs/2608.06256). The interpolation result here uses exact expansions, bounded positive width for the excluded upset and local intervals of nonvanishing. [Proposition 2.2](intervals.pdf#page=6) has linear dependence on this width in the exponent for maximal points.
* [Blais et al.](https://doi.org/10.4230/LIPIcs.APPROX-RANDOM.2015.512) give the alternation decomposition. [Bshouty](https://arxiv.org/abs/2502.01265) considers exact learning with membership and equivalence queries. The new use of sparsity bounds the penultimate list and pays for an ordinary tree. Enumeration uses [bounded dimension](https://doi.org/10.1142/S0129626400000251). [Elbassioni](https://arxiv.org/abs/2610.34474) explains why counting both boundary lists does not generally control exact size.
* [Disjoint substitution](../hierarchies/), [one simultaneous input](../weighted-gates/) and [unrestricted nesting at width two](../graph-gates/) give the earlier recovery and planning results used here. [Propositions 8.2 and 8.3](intervals.pdf#page=21) compare the new hierarchy with the one-input rule and the companion fractional block sensitivity criterion. The disjoint OR of ANDs in the second comparison already appears in the companion work. The comparison with threshold degree there uses [Kothari et al., Theorem 7](https://arxiv.org/abs/2601.08727v3).

## Review and publication files

Four independent internal AI reviews covered the mathematical construction, the implementation of the marked learner, the manuscript, and the sharper count and hierarchy comparison. Review prompted an explicit increasing-expression rule, a distinction between a slot's original charge and its paid charge, and the integer convention for Proposition 8.3. A test previously exercised fractional pricing only in a supplied plan. Both orientations now exercise it after recovery from membership. The new negative control and the two-bit expansion in the exact comparisons also came from review. These checks are separate from external peer review.

The archive contains only the self-contained source with its bibliography. Two fresh builds using TeX Live 2026 produced identical PDFs with no warnings or overfull or underfull boxes. All 26 pages were inspected visually. All 20 fonts are embedded. The PDF has 107 resolved internal links and 18 distinct external destinations matching its 18 cited sources.

| File | SHA-256 |
| --- | --- |
| [intervals.tex](intervals.tex) | `1e4e4067288233c1f55f21e565f949d6c04764e5752cf7003aa939dc8a26426b` |
| [intervals.tar.gz](intervals.tar.gz) | `013d1c4017d26204ffac40e07e0377bcbdc4b75317a56b95eaf93ce889bc58ee` |
| [intervals.pdf](intervals.pdf) | `f8edac39ebaa8b4350baaea94df9993beef02016040e7301dd2477128f306e51` |

Nazeeh Abdul-Hadi selected the open problem and directed the constructive focus, verification goals and dissemination requirements. Codex developed the proofs, implementations, formal checks and manuscript. This is an unrefereed preprint. No submission to arXiv or a journal was made.
