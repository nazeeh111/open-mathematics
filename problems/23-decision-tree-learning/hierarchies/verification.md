# What was verified

## Mathematical scope

The [article](substitution.pdf) proves Theorems 1.2 and 1.3 under the respective structural promises in Section 1. The comparison tree may test raw bits in any order. It is never supplied to the learners. The approximate output is a single explicit tree and its leaf count may exceed $s$. It need not be increasing. Remark 8.1 gives an example of the issue with general cutoff procedures. Exact recovery of an expression does not by itself give a polynomial bound on the number of leaves in its full expansion.

The general monotone question in [Blanc, Lange, Qiao and Tan](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4) remains unresolved in this work. Proposition 10.2 rules out deducing the required parameter bounds solely from small trees. [Wang’s conditional result](../prior/) concerns unrestricted targets.

## Lean 4

The [first Linux run](https://github.com/nazeeh111/open-mathematics/actions/runs/51601513763/job/159491180747) passed the proof replay and the four program checks. During the negative controls, an intentionally altered statement timed out in definitional equality. This was a failure of the check. Three expensive mutations were changed to negate conclusions directly. The checker still requires the specified error for every mutation. The [second run](https://github.com/nazeeh111/open-mathematics/actions/runs/51604386773/job/159500761868) uses the same proofs, consumers and program files. The [pinned workflow](https://github.com/nazeeh111/open-mathematics/blob/54acad8aefeb286f32c0e6c99571e6dfa41476bd/.github/workflows/verify-23.yml) records the toolchain and commands.

With Lean 4.19, [kernel replay](../barrier/lean/Replay.lean) checked 7,425 safe declarations in 443 project modules, including 176 named results in the 42 new modules. It excluded 5,307 unsafe or partial compiler declarations. The complete transitive axiom set was `propext`, `Quot.sound` and `Classical.choice`. No new mathematical axioms or placeholders were used. The [negative controls](../barrier/lean/reject_changes.py) recorded 166 expected rejections including 16 changes to the [new consumers](../barrier/lean/CrownAcceptance.lean).

* **Recovery.** [Minimum row](../barrier/lean/Direct/CrownRow.lean), [matrix](../barrier/lean/Direct/CrownMatrix.lean) and [descent](../barrier/lean/Direct/CrownMoves.lean) prove forced enlargement from two active sections and a disagreement. [Cell projection](../barrier/lean/Direct/CrownLift.lean) lifts a fresh term to a fresh parent term under monotonicity.
* **Pair count.** [Exchange](../barrier/lean/Direct/CrownExclude.lean) and [counting](../barrier/lean/Direct/CrownDisjoint.lean) prove the forced common coordinate and the sum over all projected cells for arbitrary lists satisfying separation.
* **Lower bounds.** [Tree interpretation](../barrier/lean/Direct/CrownTree.lean) relates the minimum cherry count to a comparator’s actual leaf count. [Restriction](../barrier/lean/Direct/CrownPrune.lean) and [subcubes](../barrier/lean/Direct/CrownBox.lean) handle the directional costs. For a [dominant block](../barrier/lean/Direct/CrownPort.lean), the [product](../barrier/lean/Direct/CrownMultiply.lean), [first directional inequality](../barrier/lean/Direct/CrownRaise.lean) and [second](../barrier/lean/Direct/CrownTwice.lean) hold with the hypotheses in Section 6. [Reordering](../barrier/lean/Direct/CrownOrder.lean) treats the special case of a single light side.
* **Planning and output.** [Missing corner](../barrier/lean/Direct/CrownGap.lean) checks the gain from the hull witness. [Budget arithmetic](../barrier/lean/Direct/CrownRoute.lean) assumes the path inequalities and the indicated input fees. [Uniform truncation](../barrier/lean/Direct/CrownEnd.lean) assumes a fresh prediction tree computing the target, agreement with the comparator and the certified budget and prediction bounds. The result bounds the number of leaves and the error count on the whole cube. These hypotheses appear explicitly in the consumers.

The formal development does not construct the full learner. The recursive discovery and restart arguments, simulation of arbitrary interleavings in Lemma 7.1, implementation and size of the scheduling search, derivation of the prediction invariant, time bounds, examples and unknown-orientation extension are written proofs. The executable code is separate from the Lean definitions.

## Tests and independent checks

The [reproduction commands](README.md#reproduction) compare the following files exactly with fresh program output. Tests use standard Python without a solver. The learner has only a membership callback. The verifier can also inspect truth tables.

* [Structure](code/structure.json) covers all 7,780 increasing functions on zero through five bits. At five bits it encountered 10,420 unsuccessful tentative splits and 16 failed dominant choices. For an eleven-bit weighted composition the learner used 542 distinct membership queries. Its recovered expression agreed at all 2,048 inputs.
* [Pairs](code/pair_checks.json) independently checks the closure rule against enumeration and runs the exact learner with the formula routine disabled on all 7,780 tables. Of 6,894 five-bit functions using every bit, 6,864 admit a singleton and 30 have minimum group size two. A single signed term can be transmitted several times. This happened for 20,620 of the 32,970 distinct seed closures counted at five bits. The script also checks a 15-bit example with reuse and two sizes of the graph obstruction.
* [Local costs](code/cuts.json) checks 35,599 compositions including 33,420 admissible sign choices for Lemma 6.2. The [independent recurrence](code/optimum.py) minimizes over every raw first test.
* [Scheduling](code/laboratory.json) includes 31,584 cases and 6,535,936 pointwise checks. In the eight-bit example of Section 12 the unrestricted optimum is two mistakes. Each of the three choices of an input that must be completed first costs three. The planner uses two. A nested majority detects reversing the corner checks. A 90-bit disjunction has one unresolved cell of mass $1/4096$ at the chosen depth twelve.

Separate AI reviews examined the local inequalities, the pair search, the scheduling argument and the full mathematical manuscript. One independently minimized the eight-bit example above. The reviews prompted explicit treatment of output monotonicity, the order of the two extremal checks and the need to try all budgets when a terminal procedure does not guarantee nested successes. These were internal checks, without external peer review.

## Article and credit

The [archive](substitution.tar.gz) contains only [substitution.tex](substitution.tex), including its bibliography. Two clean builds from the archive produced identical [PDFs](substitution.pdf) with TeX Live 2026. All 26 rendered pages were inspected. The logs had no warnings, missing glyphs or box diagnostics. All 19 fonts were embedded. The 101 internal destinations resolved and the 14 cited references matched the 14 external links. See the [source audit](../direct/literature.md).

| File | SHA-256 |
| --- | --- |
| `substitution.tex` | `9b46bb83c18efb97ee054ab4f3e7edb0f6c07e8f312fc243202c186a1dcbfa74` |
| `substitution.tar.gz` | `ac7b9be8ed0b9bc7cef64be43bedae0c7bd154b1561c964aac8face06b1ec696` |
| `substitution.pdf` | `caf8abc34e9e0077c361fccbc5a63109a3d409a8627f663bf1a9a023300bd2bb` |

Nazeeh Abdul-Hadi selected the open problem, redirected the project toward the constructive monotone question and specified the verification and dissemination goals. Codex developed the proofs, experiments, Lean modules and manuscript. The paper records overlap with the companion project on symmetry classes and read-once formulas. The article is an unrefereed preprint. No submission to arXiv or a journal was made.
