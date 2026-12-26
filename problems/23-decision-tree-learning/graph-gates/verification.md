# Verification and contributions

## Claim

[Theorem 1.2](nested.pdf#page=2) gives a deterministic membership-query learner under the hidden-expression and leaf promises. The arity parameter applies only to the arbitrary increasing gates. Graph gates may have any number of vertices, and no height constraint is used. Polynomial time holds at logarithmic arity. All copies of all output subtrees count. This is weakly proper learning, so the output can exceed $s$ leaves and may lose monotonicity. [Proposition 8.1](nested.pdf#page=19) shows that a logarithmic arity bound in this syntax does not follow from the leaf promise.

[Theorem 1.3](nested.pdf#page=3) concerns the worst charge of a decision tree on a **known** graph. An early set is chosen by matching copies of vertices in a cover. A shared plan is computed in singly exponential time in the price of the cover. The learning theorem separately accounts for the entire expansion down to its cutoff.

## Lean and executable replay

The [verification commit](https://github.com/nazeeh111/open-mathematics/commit/9708035d477d8efb531347fa85a836eeeb8acaf9) pins the [Linux workflow](https://github.com/nazeeh111/open-mathematics/blob/9708035d477d8efb531347fa85a836eeeb8acaf9/.github/workflows/verify-23.yml). Its [successful job](https://github.com/nazeeh111/open-mathematics/actions/runs/51911789864/job/160498530944) regenerated the seven reports in this directory and checked them byte for byte. It also replayed the earlier suites. The implementation and proof files in this release match that verification revision.

With Lean 4.19, [kernel replay](../barrier/lean/Replay.lean) checked 8,355 safe declarations across 524 project modules. Of these, the new 22 modules add 277 safe declarations and 72 named theorems to the previous replay. The kernel run excluded 5,466 unsafe or partial compiler declarations. The complete transitive dependency check found only `propext`, `Quot.sound` and `Classical.choice`. The new modules use no placeholders or problem-specific axioms. The [separate test file](../barrier/lean/EdgeGateAcceptance.lean) states consequences independently. [Mutation tests](../barrier/lean/reject_changes.py) rejected 212 altered cases, including 18 for this work. In local preparation two attempted mutations hit Lean's recursion limit. The final tests negate the corresponding claims and require a type mismatch. All 18 gave the specified error on Linux.

## What the formal statements mean

* [Packing](../barrier/lean/Direct/EdgeGateMatching.lean) proves the size and charging inequalities for a matching satisfying the stated maximality and disjointness conditions. [Size](../barrier/lean/Direct/EdgeGateSize.lean) bounds the powerset used for activation and the sum of the cover prices via the earlier directional product.
* [Maximal extensions](../barrier/lean/Direct/EdgeGateExtend.lean) and [reconstruction](../barrier/lean/Direct/EdgeGateMasks.lean) show that the raw one-set extends without changing the activations and that a leaf with a specified activation has at most one extending profile. [Choices](../barrier/lean/Direct/EdgeGateScan.lean) and [costs](../barrier/lean/Direct/EdgeGateSpend.lean) bound the two stages of disjunction tests.
* [Block certificates](../barrier/lean/Direct/EdgeGateTags.lean) and [pruned trees](../barrier/lean/Direct/EdgeGatePrune.lean) prove the zero-leaf bound for a pruned comparator in which a counted one-sided exit is terminal for its block. [Branch choices](../barrier/lean/Direct/EdgeGateFork.lean) and [arbitrary interleavings](../barrier/lean/Direct/EdgeGateTrack.lean) give the local ratios and the path product bound. [New compulsory positions](../barrier/lean/Direct/EdgeGateActivate.lean) pay for weak one answers.
* [Fourth powers](../barrier/lean/Direct/EdgeGateFourth.lean) and the [leaf records](../barrier/lean/Direct/EdgeGateLedger.lean) prove the fourth moment estimate with probabilities cleared to a common integer denominator. The [largest cost](../barrier/lean/Direct/EdgeGatePeakTrace.lean), [interpolation](../barrier/lean/Direct/EdgeGateInterpolate.lean) and [combined theorem](../barrier/lean/Direct/EdgeGateTotal.lean) give the aggregate price inequality from the two trace constructions. The [uniform output lemma](../barrier/lean/Direct/EdgeGateOutput.lean) applies to a fresh strategy with the proved mistake bound.

In particular, the combined theorem takes the finite records as inputs. The written proof constructs those records from a general hidden tree, establishes the scheduling and recovery guarantees, and analyzes total time. The Lean files do not formalize every link of that construction, the full learner or its translation into Python.

## Independent checks and limitations

The [reproduction commands](README.md#reproduce) use only standard Python for the experiments. The verifiers have access to truth tables and optimal costs. The learner never calls those routines.

* [Census](code/census.json) compares all 7,780 increasing functions through five bits against a separate exhaustive parser. With $d=2$, all 5,590 accepted targets were learned exactly. The other 2,190 were outside that class. On 745 accepted targets the output exceeded the optimal leaf count.
* [Optima](code/optima.json) covers 15,115 nonchain compositions through seven bits. It independently enumerates the 38,550 profiles by testing all raw assignments. All 1,635,400 pointwise checks and 888 further prefix tests passed. The fourth moment comparison also passed with rounding up on this finite collection.
* [Matching](code/matching.json) compares 1,532 weighted graphs against unrestricted minimax search. The early-test plan exceeded the unmodified optimum in 179 cases and stayed within the stated comparison in every case. [Exceptional input](code/exception.json) checks both the dominant-test order and a constant fallback. Without preliminary protection the graph rule asks for 357 units. Both certified plans meet the ceiling of 355.
* [Examples](code/examples.json) checks the two recursive placements, dual gates and a tower, including a height-three case. Each exact tree is certified by checking both extremes of every leaf, which covers all points by monotonicity. [Arity trials](code/arities.json) exercises the separate wrapper that grows $d$ when necessary, using the exact minimum leaf counts of cyclic examples.
* [Cutoff](code/cutoff.json) counts 2,043 and 1,029 errors out of $2^{27}$ for the five-cycle with a long disjunction and the dual instance. Both outputs have 96 leaves at depth 18. Their common unresolved-mass certificate allows at most 3,072 errors.

Three independent internal AI reviews examined the mathematical argument, the executable learner and the complete manuscript. The first review prompted an explicit factor swap in the dominant rule and a direct return on a constant pin failure. The code review independently counted the two 27-bit errors. The final review prompted an explicit relevance condition and a clarification of rounding. These are internal checks and finite reproductions. No external peer review is implied.

## Article and credit

The [source archive](nested.tar.gz) contains only [nested.tex](nested.tex) with its bibliography. Two clean builds from the archive with TeX Live 2026 produced the same [PDF](nested.pdf). All 23 pages were inspected visually. All 22 fonts are embedded. The PDF has 102 resolved internal links and 14 external links matching the 14 cited sources. See the [literature notes](../direct/literature.md).

| File | SHA-256 |
| --- | --- |
| `nested.tex` | `0e7144021652bb89cc192f7fef966769f605061a22bb1876200468c3ec78faa0` |
| `nested.tar.gz` | `549e09775365bca48fdd8ef73f96cea4dffe3b5673826d782b40b9a5e7b5f369` |
| `nested.pdf` | `036cede8ad8ea805734b8879b1bbb236c070c07420090ec3ee68f6aabfafbf5c` |

Nazeeh Abdul-Hadi selected the open problem and directed the constructive monotone focus, verification criteria and dissemination goals. Codex developed the arguments, implementation, checks, formal proofs and manuscript. This is an unrefereed preprint. No submission to arXiv or a journal was made.
