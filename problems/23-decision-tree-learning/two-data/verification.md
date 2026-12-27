# Verification, scope and credit

[Manuscript](simulations.pdf) · [Source archive](simulations.tar.gz) · [Learner](code/learner.py) · [Deletion search](code/restarts.py) · [Lean statements for pairs](../barrier/lean/PilotAcceptance.lean) and [for higher order](../barrier/lean/RelayAcceptance.lean)

## Exact claim

[Section 4 of Blanc, Lange, Qiao and Tan](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4) asks in particular about increasing targets. The input here is the dimension, a bound $s$ on the number of leaves in some exact tree, the accuracy, and an oracle returning the value on a specified word. All other structural quantities are for analysis or are computed. A deterministic algorithm achieves the required probability whenever its running-time promise holds. It learns the two prime lists and expands an ordinary tree, counting every copy. The output size may exceed $s$.

* For arbitrary increasing targets, the query and output bounds are polynomial. The search time can be exponential. This leaves the general monotone problem open.
* Under the order-two condition [Theorem 1.2](simulations.pdf#page=3) gives a root mistake allowance of $36\lceil\log_2 s\rceil$. It sharpens the direct numerical guarantee from [the section method](../gate-rank/sections.pdf). [Theorem 1.3](simulations.pdf#page=4) also permits the earlier price alternative at individual gates.
* [Theorem 1.5 and Corollary 1.6](simulations.pdf#page=4) allow dense mixtures of three relevant inputs per control setting at arbitrarily many nested gates. The sufficient conditions use logarithmic control cost at each canonical prime and the square-root bound on each child's minimum cherry count. The more general criterion has an explicit coefficient test. That test is automatic through arity three and can fail at arity four.
* [Theorem 1.7](simulations.pdf#page=5) offers another sufficient condition when a single position has a large price. The cheaper partner can be different for each triple. When its cost comes from the pair estimate, the bound is required at every prime in that partner's canonical subtree. The algorithm can discard answers only after verifying that deleting the designated positions preserves the function on the current subcube.
* [Section 9](simulations.pdf#page=25) separates sufficient conditions, including the comparison with the [weighted hitting-set method](../gate-rank/histories.pdf) in [Proposition 9.4](simulations.pdf#page=29). An example outside a guarantee need not make that program slow. The weighted method also covers the example of Proposition 9.3.

## Replay the finite checks

Use Python 3.10 or later in this directory. The code uses the standard library and the adjacent [gate-rank/code](../gate-rank/code/) sources. Each script regenerates its own report. Run the following in a shell.

```sh
set -eu
out=$(mktemp -d)
python3 -BO example.py > "$out/tree.json"
for tool in census controls_test profiles examples dense cutoff reset_test separation
do
    python3 -BO "code/$tool.py" > "$out/$tool.json"
    cmp "code/$tool.json" "$out/$tool.json"
done
```

| Check | Evidence |
| --- | --- |
| [Census](code/census.py) · [report](code/census.json) | The two searches each ran on all 7,780 increasing truth tables through dimension five. A separate cofactor recurrence minimizes the leaf and cherry counts. The oracle receives individual masks and rejects duplicates. At accuracy $1/16$ all 490,944 test labels agreed, with 453,281 training queries in total. For nonconstant targets the audit also counts minimal positive and negative rows directly at their extreme points. |
| [Control sets](code/controls_test.py) · [report](code/controls_test.json) | Direct enumeration checks support by flips, with uniform and nonuniform costs. At each order the 6,894 fully relevant five-bit tables give 27,576 budget checks. In the partial test 186 four-bit sublist pairs include 114 complete and 72 incomplete pairs. A separate eight-bit case returns the uncovered word 204. |
| [Pair simulations](code/profiles.py) · [report](code/profiles.json) | Through five data bits the test visits 27,648 possible prefixes, including resumed runs, and checks the choice of a paying completion. It admits touched sets that a reference tree might never realize. |
| [Hidden examples](code/examples.py) · [report](code/examples.json) | The 14-bit example uses 1,870 queries and returns 176 leaves of depth 12 with no error. For the OR of two 13-bit conjunctions the truncated tree has 79 leaves, depth 12 and 16,383 errors in $2^{26}$ words, counted by disjoint leaf volumes. The requested tolerance there is $1/4$. |
| [Dense selectors](code/dense.py) · [report](code/dense.json) | For five data bits and six address bits, the minimum control cost drops from 9 to 6 on changing order two to three. With four hidden three-bit majorities and the basic order-three search, 6,881 membership queries give 630 leaves, depth 15 and zero errors on all 262,144 inputs. |
| [Signed differences](code/cutoff.py) · [report](code/cutoff.json) | The 150 nonconstant increasing four-bit tables with nonzero top coefficient on their support give 2,250 tests. The other 16 have zero coefficient. The program also checks chronological requests on 11,160 price instances and 72 partner orders. |
| [Restarts](code/reset_test.py) · [report](code/reset_test.json) | Of 1,422 expanded plans, 322 replay answers. Their census checks 89,280 labels in all. Other cases test a continuing control prefix at a deletion, full-depth labeling, and the choice of an actual plan reusing a completed child. That last plan makes six cached calls, has fee 6, depth 13 and 420 leaves and agrees on all 262,144 words. |
| [Selector construction](code/separation.py) · [report](code/separation.json) | Each of two 22-bit selectors checks monotonicity by bit operations on 4,194,304 labels, with 9,792 exchanges and 3,360 trace witnesses. These are finite construction checks. The lower bounds for unbounded families are proved in the paper. |

Each census setting has 6,809 targets with some control plan selected during search and 6,141 with such a plan at the accepted root. With order three enabled, 5,709 accepted roots use the order-three option. In the nine-bit discarded-trial example, three temporary wins leave no such plan in the accepted trial.

To check that the cache test detects an incorrect answer, run the following separately from this directory. It reverses the branch on a reused child in memory. The test must reject this version with the stated label error. It changes no source file.

```sh
cd code
python3 -BO - <<'PY'
from pathlib import Path
import types
import reset_test

old = "prog = prog.right if done[prog.source] else prog.left"
new = "prog = prog.left if done[prog.source] else prog.right"
source = Path("restarts.py").read_text()
if source.count(old) != 1:
    raise ValueError("missing branch")
broken = types.ModuleType("reversed_cache")
exec(compile(source.replace(old, new), "reversed_cache.py", "exec"), vars(broken))
reset_test.restarts = broken
try:
    reset_test.cached()
except ValueError as e:
    if str(e) != "wrong answer after a cached call":
        raise
    print("Rejected", e)
else:
    raise ValueError("reversed answer survived")
PY
```

## What Lean 4 checks

The files are under [barrier/lean/Direct](../barrier/lean/Direct/). The [pair](../barrier/lean/PilotAcceptance.lean) and [higher-order statements](../barrier/lean/RelayAcceptance.lean) import the proof modules. The existing [replay](../barrier/lean/Replay.lean) rebuilds a fresh kernel environment and audits the transitive axioms. It rejects project axioms and allows only the standard `propext`, `Classical.choice` and `Quot.sound`. No proof uses `sorry`.

* [Branch](../barrier/lean/Direct/PilotBranch.lean), [Width](../barrier/lean/Direct/PilotWidth.lean), [Triple](../barrier/lean/Direct/PilotTriple.lean) and [Gap](../barrier/lean/Direct/PilotGap.lean) prove the simultaneous fixing, its size bound $k(k+1)$, the single-row branch, the deletion gap and reduction to the mentioned support.
* [Trace](../barrier/lean/Direct/PilotTrace.lean), [Front](../barrier/lean/Direct/PilotFront.lean), [Fork](../barrier/lean/Direct/PilotFork.lean) and [Pay](../barrier/lean/Direct/PilotPay.lean) use finite deterministic reference trees. They prove progress for distinguishing words, the common first inspection and the two continuations paying for a pair. A prefix can already have paid for one or both slots.
* [Advance](../barrier/lean/Direct/PilotAdvance.lean), [Counter](../barrier/lean/Direct/PilotCounter.lean), [Step](../barrier/lean/Direct/PilotStep.lean) and [Bound](../barrier/lean/Direct/PilotBound.lean) check counter updates, domination by prefix mistakes and the final phase estimate from a paying completion and the reference path bound.
* [Mean](../barrier/lean/Direct/PilotMean.lean) and [Progress](../barrier/lean/Direct/PilotProgress.lean) establish estimates for a version using strict decrease of interval width. [Four](../barrier/lean/Direct/RelayFour.lean) checks the power inequality with the improved multiplier four. [Enable](../barrier/lean/Direct/PilotEnable.lean), [Pins](../barrier/lean/Direct/PilotPins.lean) and [Spare](../barrier/lean/Direct/PilotSpare.lean) address enabling pins and the spare charge in composition.
* [Exposure](../barrier/lean/Direct/RelayExpose.lean), [Scripts](../barrier/lean/Direct/RelayScript.lean), [Faces](../barrier/lean/Direct/RelayFaces.lean) and [Words](../barrier/lean/Direct/RelayWords.lean) address chronological replies, signed differences and support tests. [Matching](../barrier/lean/Direct/RelayMatching.lean), [Overflow](../barrier/lean/Direct/RelayOverflow.lean) and [Latest](../barrier/lean/Direct/RelayLatest.lean) address the light cover, the mistake cutoff and payment through the last required partner. [Drop](../barrier/lean/Direct/RelayDrop.lean), [Book](../barrier/lean/Direct/RelayBook.lean) and [Compose](../barrier/lean/Direct/RelayCompose.lean) cover estimates for deletion, accounting and composition.

These are **component proofs**. To see the interface, inspect `CheckRelay.scripts`. The path price bound, absence of repeated expensive questions and inclusion of the required positions in the transcript are explicit hypotheses. The paper derives those properties in the application. It also proves the reduction from a raw tree, the choice and resumption of the three pair runs, the transfer from partial lists, the algorithm, the running time, the uniform error bound and the separation families. These arguments and the correspondence with the Python program have no end-to-end Lean verification.

From this directory with the pinned toolchain and dependencies installed, run

```sh
cd ../barrier/lean
lake build Barrier Direct Profile
lake env lean -DwarningAsError=true PilotAcceptance.lean
lake env lean -DwarningAsError=true RelayAcceptance.lean
lake env lean -DwarningAsError=true --run Replay.lean all
lake env lean -DwarningAsError=true --run Smoke.lean
python3 -BO reject_changes.py
```

The [clean replay](https://github.com/nazeeh111/open-mathematics/actions/runs/52070482620) passed. The [workflow](https://github.com/nazeeh111/open-mathematics/blob/e7d06c8ff60091ed2479e272160ebedb084821c1/.github/workflows/verify-23.yml) requires 57 named `Direct.Pilot` results and 85 `Direct.Relay` results, 20 and 22 expected rejections in the two new consumers, respectively, and regeneration of the eight reports above. The earlier clean build exposed a missing direct import. The corrected sources were tested again, including the selected-plan cache case. The release check compared the Lean tree and learner sources to the verification commit.

## Sources and independent review

The [original milestone](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4) and [near-polynomial learner](https://arxiv.org/abs/2109.00637) set the model. [O'Donnell and Servedio](https://doi.org/10.1137/060669309) give polynomial dependence on dimension and size at fixed accuracy using a different representation. [Wang's Theorem 1.1 and Appendix B](https://github.com/Lixiaoyiao/learning-theory-lean/blob/cb1a551860214020d9894b7d89ecf31aeef668ca/papers/09_cost_of_returning_decision_tree.pdf) give a conditional obstruction for unrestricted targets. The [reduction audit](../prior/) explains the signed comparison that prevents direct application to increasing targets. The [mixed-depth counterexample](../direct/code/mixed_depth.py) addresses the size estimate in [Theorem 1.1 of Decision Tree Learning on Product Spaces](https://arxiv.org/pdf/2605.12983v2). It does not exclude other learners.

The 26–27 December 2026 refresh covered current papers, public proof threads, [OpenTCS](https://opentcs.cc/problems/properly-learning-decision-trees-in-polynomial-time/), public repositories, [the literature record](../gate-rank/literature.md) and changes since the [branch inventory](../gate-rank/branches-27c.tsv). No prior resolution of the full increasing-target case was verified. This search cannot establish absence or priority.

The proof builds on [disjoint substitution](../hierarchies/substitution.pdf), [partial certificate lists](../gate-rank/certificates.pdf), [subset search](../gate-rank/subsets.pdf) and [location by signed differences](../gate-rank/sections.pdf). The last of these already handles pairs and sparse mixtures. The comparisons also use [unequal costs](../priced-gates/search.pdf) and [weighted hitting sets](../gate-rank/histories.pdf). The latter permits whole read-once controls and has a different condition for continuing through arbitrarily many levels. All eight project references were compared with their pinned PDF versions. The section and weighted comparison programs were replayed separately.

Fresh-context internal AI reviews covered the arguments, code, manuscript and comparison with fixed levels. The checks led to the control-first order in the enabling test, tracking unfinished controls across a deletion, separate counts of successful trials and accepted choices, and the regression checking a reused child in a selected plan. None of the asymptotic claims is inferred from the finite samples.

## Manuscript and credit

Run `python3 -B package_preprint.py` in this directory with pdfLaTeX, amsart, amssymb, hyperref and microtype. Two clean builds from the single-file archive produced byte-identical PDFs with no TeX warnings or bad boxes. All 32 pages were visually inspected. The final PDF has 19 embedded fonts, 143 resolved internal links and 14 external destinations for the 14 cited references.

| File | SHA-256 |
| --- | --- |
| [simulations.tex](simulations.tex) | `1ae471c54f812b380324e566712d017aed40a4942ebf9657b52df66ab2b08f6f` |
| [simulations.tar.gz](simulations.tar.gz) | `4eba55149090175444dc35738ab3d46e36b551f0934bca25bee2fecdfb3260e7` |
| [simulations.pdf](simulations.pdf) | `fb280db41141fd23f73386390dd6acfae793c498ef35970d66e3a9a182ee09cc` |

Nazeeh Abdul-Hadi selected the problem and directed the monotone focus, verification goals and preparation of publication materials. Codex developed the arguments, code, formalizations and text. These were internal checks. The preprint has not been externally refereed or submitted.
