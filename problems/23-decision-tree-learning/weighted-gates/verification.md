# Verification and contributions

## Which claim the evidence covers

[Theorem 1.3](branching.pdf#page=3) gives a deterministic learner with membership queries. A hidden expression of the specified kind suffices. The learner recovers an exact expression without a height bound. Its guarantee for writing a single ordinary tree in polynomial time needs bounded width, bounded height counting unmarked steps at width gates and at most logarithmic arity for the other finite gates. The only information supplied by the oracle is the label at each queried input.

The approximation uses the uniform law. The tree may be larger than the promised $s$ leaves and may lose monotonicity. This is a partial result for [Blanc, Lange, Qiao and Tan, Section 4](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4). The last family of Section 9 stresses the height bound. There is no general lower bound against learners in that example.

## Lean 4

The [Linux replay](https://github.com/nazeeh111/open-mathematics/actions/runs/51636811940/job/159609432040) used [this workflow](https://github.com/nazeeh111/open-mathematics/blob/f9a81546da9004f129d748cadccafee5a9daa5da/.github/workflows/verify-23.yml). The proof and learner files match the verification revision. [Replay.lean](../barrier/lean/Replay.lean) checked 8,078 safe declarations from 502 project modules with Lean 4.19. It excluded 5,450 unsafe or partial compiler declarations. The new 59 modules contribute 653 safe declarations, including 236 named results. The only axioms in the transitive dependency check were `propext`, `Classical.choice` and `Quot.sound`. No problem-specific axioms or placeholders were introduced. The [negative controls](../barrier/lean/reject_changes.py) rejected 194 altered statements as intended, including 28 changes to the [new statements](../barrier/lean/TollAcceptance.lean).

* [Links](../barrier/lean/Direct/TollLink.lean) and [completion](../barrier/lean/Direct/TollComplete.lean) prove the recovery of deleted sets and the sufficiency of one maximal completion per transversal, including the cap argument.
* [Crossing modules](../barrier/lean/Direct/TollCommon.lean), [dominance](../barrier/lean/Direct/TollLeader.lean) and the [maximum height test](../barrier/lean/Direct/TollArity.lean) cover key local steps in the recovery argument.
* The [cherry inequality](../barrier/lean/Direct/TollAssigned.lean), [directional inequality](../barrier/lean/Direct/TollDirectional.lean) and [singleton intersections](../barrier/lean/Direct/TollPrivate.lean) give the weighted bounds for natural prices. [Separate selections](../barrier/lean/Direct/TollSelections.lean) give an additive bound against a common raw tree.
* [Finite plays](../barrier/lean/Direct/TollPlay.lean) and [retained prices](../barrier/lean/Direct/TollReaches.lean) account for payments. [Projection](../barrier/lean/Direct/TollDecide.lean) and [priority](../barrier/lean/Direct/TollPriority.lean) handle the final choice. [Exit inequalities](../barrier/lean/Direct/TollMultiple.lean) and [scaling](../barrier/lean/Direct/TollOuter.lean) cover the local cost comparison and passage to a uniform cutoff.

These are component theorems with their own explicit hypotheses. The written proof supplies the full identification and budget induction, the assembly of the schedules into the learner, the running time, the extension to real prices and the examples. The Lean files do not certify the Python translation or give an end-to-end formalization of Theorem 1.3.

## Executable checks

The [replay commands](README.md#reproduce-the-checks) regenerate the following reports and compare the bytes. In oracle experiments the checker has separate access to the target. It may examine all inputs or use the two extrema of a leaf subcube to certify its label by monotonicity.

* [Recovery](code/exhaustive.json) covers all 7,780 increasing tables through five bits and 69,722 capped link tests. [Single preferences](code/parse_costs.json) compare with an exhaustive search over decompositions.
* [Simultaneous marks](code/all_marks.json) checks 237,692 nonempty subsets against table restrictions. For $d=k=2$, the independent optimum agrees for all 5,590 accepted tables and 2,190 are outside the class. For $d=2,k=3$ all 7,780 are accepted.
* [Coefficients](code/coefficients.json) covers 12,834 oriented compositions on at most seven bits. There are 638 equalities at the $2kV$ bound and 5,120 failures on dropping the factor two. [Integer prices](code/capacity.json) covers 553,680 nonzero price vectors with entries in $\{0,1,2\}$ and records 804 instances with a strict improvement after integer rounding.
* [Schedules](code/choices.json) tests 19,345 cases with fees raised to the permitted maximum, 1,232,632 pointwise evaluations and 1,080 short-horizon checks. [Single preferences on larger targets](code/families.json) include a 37-bit example and a false proposal on 24 bits where a capped dual search exposes a fresh three-coordinate restriction in 310 calls.
* [Layered examples](code/layered.json) include an exact tree with 67 leaves and depth nine using 37,582 distinct queries on 36 variables. A tower on 37 variables used 118,525 queries and returned 153 leaves. The competing positions on 14 bits gave a 234-leaf tree tested against the full cube.
* [Long chains](code/long_chain.json) tests the compilers directly on a 2,128-variable conjunction. All four entry points returned a tree of depth 2,127 and an exact 641-digit denominator. The [full variant](code/long_chain.py) also passed locally on 14,287 variables with $\epsilon=2^{-4760}$. It returned 14,287 leaves, depth 14,286 and unresolved mass $2^{-14286}$. These two tests supply the signed terms directly.

Separate internal AI reviews examined the inequalities, marking and identification arguments, full manuscript and executable learner. The manuscript review led to explicit handling of constant blocks and more detail on the final family. The code review exercised 260 end-to-end examples and 64 mixed schedules. It found a genuine error after tree construction. Python's integer string conversion limit could prevent return of the answer. The failure was reproduced, then [exact fraction formatting](../hierarchies/code/scheduler.py) was shared by the compilers. The long-chain regressions check the fix. The learner leaves the interpreter limit unchanged.

## Article and credit

The [archive](branching.tar.gz) contains only [branching.tex](branching.tex), including the bibliography. Two clean builds from the bundle gave the same [PDF](branching.pdf) with TeX Live 2026. All 28 rendered pages were visually inspected. The PDF embeds all 21 fonts. All 93 internal links resolved and the 14 references were checked against the linked sources. See the [literature notes](../direct/literature.md).

| File | SHA-256 |
| --- | --- |
| `branching.tex` | `e7348fcaa3152a11ed5cdd8b4c5d66794eae81861c9345890c3f15a145205f2e` |
| `branching.tar.gz` | `5c620252d4e10b16a31ea14684dc35ccdcb29bffd6c89a696f2b7e121b818c7a` |
| `branching.pdf` | `57eab214478d83cb894ceea719cacd7f25fc40205f3373c014493b4f5629918e` |

Nazeeh Abdul-Hadi selected the problem, directed the shift toward a constructive monotone learner and specified the verification and dissemination goals. Codex developed the arguments, programs, Lean proofs and manuscript. The paper credits the companion work on forgetting tests for the interaction graph characterization. This is an unrefereed preprint. No submission to arXiv or a journal was made.
