# What has been checked

[Paper](repeat.pdf) · [Learners](code/) · [Formal statement](../barrier/lean/RepeatAcceptance.lean) · [GitHub replay](https://github.com/nazeeh111/open-mathematics/actions/runs/53125440853/job/164509918053) · [Pinned test sources](https://github.com/nazeeh111/open-mathematics/tree/5092e36a4b3f40daff1cad6d26f9922eaf7f3a1e/problems/23-decision-tree-learning)

## Start with the statement

In [Blanc, Lange, Qiao and Tan, Section 4](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4), the target is increasing and has some decision tree of at most $s$ leaves. Error is under independent fair input bits. The output must be an explicit tree. The required running time is polynomial in the dimension $n$, the leaf budget $s$ and the reciprocal error tolerance $1/\varepsilon$.

[Our main theorem](repeat.pdf#page=2) imposes a bound $r$ on occurrences of each variable in one witnessing tree. At $r=s$ the statistical and output guarantees still hold, but the running-time estimate may be superpolynomial. The count in [Section 7](repeat.pdf#page=23) concerns the two searches here. It leaves open the possibility of a different algorithm. [Wang’s result](../prior/) has a computational assumption and concerns unrestricted Boolean targets.

## Read the Lean theorem

[CheckRepeat.accepted](../barrier/lean/RepeatAcceptance.lean#L126) gives the following finite statement for unate targets, which include increasing ones.

* The ordered coordinate type has $n$ members. The input is a word in the entire Boolean cube. The target has a representing tree with the supplied bounds on leaves and occurrences. This tree, and the orientations that make the function increasing, are used only in proofs.
* Use the positive size and accuracy hypotheses in the theorem. The integer parameters must satisfy $16s\le\varepsilon 2^D$, $128D^2\le\varepsilon 2^L$ and, if $m<D$, $64rD\le\varepsilon 2^m$. The choices in equation (1) meet these inequalities.
* With $N\ge192(n+1)2^{16D}$ the sample space is the set of **all ordered tuples** of $N$ words. Each tuple has the same probability under independent uniform sampling, including tuples with repeated words. Labels are the target values on that tuple.
* The conclusion counts tuples on which the actual capped learner returns a fresh tree of depth at most $D$, at most $s$ leaves and uniform error strictly below $\varepsilon$. The count times three is at least twice the size of the sample space. The error counts new inputs from the whole cube, independently of training.

The endpoint quantifies over every sample index type meeting the size condition. The [increasing specialization](../barrier/lean/Direct/RepeatLearn.lean) uses a finite interval of the indicated length. The arithmetic proof of concentration takes a larger sufficient constant than the separate Hoeffding proof in the paper. Neither proof needs a validation set.

| Step | What to inspect |
| --- | --- |
| Recover pivotal mass with one label | [Signed identity](../barrier/lean/Direct/RepeatUnate.lean) and [two thresholds](../barrier/lean/Direct/RepeatUnateSplit.lean) |
| Control simultaneous estimation error | [Finite products](../barrier/lean/Direct/RepeatSampleProduct.lean), [tails](../barrier/lean/Direct/RepeatSampleTails.lean) and [all sample tuples](../barrier/lean/Direct/RepeatSample.lean) |
| Remove questions without exceeding the budget | [Skipping tests](../barrier/lean/Direct/RepeatPrune.lean), [occurrences](../barrier/lean/Direct/RepeatPruneFresh.lean) and [admitted comparison](../barrier/lean/Direct/RepeatUnateWitness.lean) |
| Count the states | [Common positions](../barrier/lean/Direct/RepeatDense.lean), [inverse means](../barrier/lean/Direct/RepeatInverse.lean), [list count](../barrier/lean/Direct/RepeatNested.lean) and [dictionary bound](../barrier/lean/Direct/RepeatLedgerAccepted.lean) |
| Optimize and bound the written tree | [Leaf costs](../barrier/lean/Direct/RepeatUnateLoss.lean), [table](../barrier/lean/Direct/RepeatOptimizeTable.lean), [choice](../barrier/lean/Direct/RepeatOptimize.lean), [overflow](../barrier/lean/Direct/RepeatOptimizeGuard.lean) and [bounded learner](../barrier/lean/Direct/RepeatOptimizeCap.lean) |
| Remove the accurate-sample hypothesis | [Success on at least two thirds of samples](../barrier/lean/Direct/RepeatLearn.lean) |
| Other checked steps | [Overlap at a skipped test](../barrier/lean/Direct/RepeatCoinPathMass.lean), [expected charge](../barrier/lean/Direct/RepeatCoinPathBudget.lean), [resampling](../barrier/lean/Direct/RepeatPivotAccuracy.lean), [batch filtering](../barrier/lean/Direct/RepeatFilterSearch.lean), [all-pairs error](../barrier/lean/Direct/RepeatCutAccuracy.lean) and [fork bound](../barrier/lean/Direct/RepeatMarkState.lean) |

The formal list count uses integer exponents. The all-pairs result takes a discrepancy sample and covering rows as inputs. For the smaller sample bound in [Theorem 6.1](repeat.pdf#page=17), the formal development proves the weighted overlap and charge inequalities. The full ranking and probability argument is in the paper. The time bounds, the other learners as complete algorithms, the lower examples and the Python implementations lie outside the formal guarantee.

### Replay with Lean 4.19.0 and the pinned mathlib

Run from this directory. The [project](../barrier/lean/) supplies the toolchain and dependency manifest. The last command intentionally compiles invalid variants and checks the reason for each rejection.

```bash
cd ../barrier/lean
lake build Barrier Direct Profile
lake env lean -DwarningAsError=true RepeatAcceptance.lean
lake env lean -DwarningAsError=true --run Replay.lean all
python3 -B reject_changes.py
```

The [verification job](https://github.com/nazeeh111/open-mathematics/actions/runs/53125440853/job/164509918053) compiled all 94 new modules and verified the ten independent statements. It replayed 13,013 safe declarations across 832 project modules, including all 669 named repeated-variable results. The transitive axiom check reported only `propext`, `Classical.choice` and `Quot.sound`. The kernel check excludes unsafe or partial compiler declarations. It does not assume them in replaying the safe declarations.

All 20 altered versions of the new statements were rejected by type checking, among 416 project checks. Examples include demanding a strict improvement in leaf count and changing the success inequality to require every sample to work. A separate local run on the repeated-variable imports replayed 2,143 safe declarations from 95 modules and the same 669 named results. An earlier run found that several imports generated the same equation names. Sharing these equations from their defining modules fixed that conflict without relaxing the duplicate check.

## Test on actual inputs

Run the [reproduction commands](code/README.md#repeat-the-checks) with assertions enabled. Each row links the test and its expected output. The examples deliberately use small data sets. A complete labeled cube gives exact averages. A short batch checks a calculation and supplies no probability guarantee.

| Check | Inputs and outcomes |
| --- | --- |
| [Two tests](code/check_popular.py) · [output](code/check_popular.txt) | All 199 increasing functions through four bits at every budget from 1 to the cube size, in both access models. The checker independently minimizes over truth tables. It also tests all 278 Boolean functions through three bits with paired access. |
| [Ballots](code/check_ballots.py) · [output](code/check_ballots.txt) | Four learned trees for the same 32 ballots. The [interactive check](votes/check.cjs) traces 128 paths and checks every single vote change from each ballot. |
| [Rankings](code/check_votes.py) · [output](code/check_votes.txt) | All 2,294 unate functions through four bits and 446 targets with paired queries. Independent enumeration checks 5,600 two-stage examples and 1,280 paired samples. |
| [Counting](code/check_transport.py) · [output](code/check_transport.txt) | Check the balancing and inverse inequalities by exact arithmetic. Enumerate 131,328 two-step instances and test the weighted bound for 4,168 triples of adaptive tables. |
| [Groups](code/check_missing.py) · [output](code/check_missing.txt) | All 199 increasing targets at their minimum sizes. Two blocks of four required 106 membership calls, 6,480 states and 21 leaves. |
| [Batches](code/check_batches.py) · [output](code/check_batches.txt) | Compare the two objectives with 3,582 separate optima. Include an OR of 25 bits, an AND of 96 and a ten-bit discrepancy test. |
| [Exact learning](code/check_forget.py) · [output](code/check_forget.txt) | The seven-bit majority took 92 membership calls and 70 leaves. A long chain tests expansion without recursive Python calls. |
| [Separations](code/check_families.py) · [output](code/check_families.txt) | Compare stopping vertices against literal paths, verify the two selector families and count resamplings. |
| [Appendix A](code/check_dictionary.py) · [output](code/check_dictionary.txt) | Compare coverage with explicit pairs and estimate the price of omitted positions. |
| [Appendix B](code/check_uneven.py) · [output](code/check_uneven.txt) | Check projection, suppression and rounded geometric scores, including 3,408 batch comparisons. |
| [Appendix C](code/check_masks.py) · [output](code/check_masks.txt) | For 446 targets and 41,356 faces, test deletion and reconstruction. Experiments with approximate deletions are separate from the exact theorem. |

The executable Lean recurrence also reproduced the four ballot state and split counts. At the half-share cutoff the full optimizer returned a two-leaf tree with ten mistakes. For majority of three, lowering a custom cap from 25 to 24 forced a one-leaf fallback. We checked the other five-voter optima with Python. The complete Lean proof is independent of those examples.

## Manuscript

Run `python3 -B package_preprint.py` from this article directory with pdfLaTeX, amsart, amssymb, booktabs, TikZ, microtype and hyperref. The [builder](package_preprint.py) extracts the one-file [source archive](repeat.tar.gz) into two clean directories. It runs three passes in each with shell escape disabled. All figures are drawn by the source itself.

On TeX Live 2026 the PDFs matched byte for byte. We rendered and inspected every page, moved two labels clear of their boxes in Figure 3 and made the conditional probability explicit in Figure 7. After rebuilding, only pages 9 and 15 changed in the rendered comparison. Both were checked again. The 47 pages include 14 figures. The audit checked all 182 internal links, 12 distinct external reference targets and 28 embedded fonts. Other installations can produce different bytes.

| File | SHA-256 |
| --- | --- |
| [repeat.pdf](repeat.pdf) | `c45eede7b050e5dbd024a01fca88d6a182baac7a847b4e4cebcc14893c914b37` |
| [repeat.tex](repeat.tex) | `53248e49b01c9d45abb5c8b4f000f828fa5e2b67ac0c1edbc4fbcf3c5b369948` |
| [repeat.tar.gz](repeat.tar.gz) | `a422d2315677ec95a448bd2fb98105479e901b32d09ead06ab37ea306d962ab5` |

## Contributions and review

Nazeeh Abdul-Hadi chose the research problem, directed the move to constructive learning of increasing targets, and requested independent review, formal verification and accessible presentation. Codex developed the algorithms, mathematical arguments, Lean proofs, software and illustrations. Independent AI reviewers checked the counting argument, the search and the probability estimates. The review clarified the scope of the late estimates, the treatment of ties, the distinction between centers and queries, and the numerical hypotheses of the formal theorem. [Literature and branch checks](../gate-rank/literature.md) record what was compared. This work has not undergone human peer review or been submitted through this workflow.
