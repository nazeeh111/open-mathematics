# Which group can a decision tree skip?

**[Read the paper](../paired.pdf)** · **[Try all 4,096 settings](https://nazeeh111.github.io/research/decision-tree-learning/skipped-votes/)** · [Run the learner](../code/README.md#accounting-for-failed-tests) · [Lean 4 proofs](../lean/README.md#accounting-for-failed-tests) · [LaTeX](../paired.tex) · [Source bundle](../paired.tar.gz)

Four groups vote in a line. Each group needs two yes votes out of three. Two neighboring yes groups turn on a light. Each individual vote can matter, yet a tree can **skip an entire group on every input**.

[![Four groups A, B, C, D have three votes each. Ask group B first. A no leaves C and D, so skip A. A yes leaves A or C, so skip D.](groups.png)](https://nazeeh111.github.io/research/decision-tree-learning/skipped-votes/)

Try changing B’s answer in the [interactive example](https://nazeeh111.github.io/research/decision-tree-learning/skipped-votes/). The numbered votes come from the actual tree returned by the learner. Choosing **Show a mistake** takes you to an input where a smaller tree stops early. The map shows every input, including the rare ones.

## What the learner sees

We give it twelve input positions, an upper bound of 126 leaves, an accuracy target and a way to ask whether the light is on for any setting. The groups and the rule are hidden.

It asks 462 distinct questions about the target for each of these three runs. After learning, each tree needs at most nine votes to decide a new input.

| Allowed error | Leaves actually written | Longest path | Mistakes over all 4,096 inputs |
| --- | ---: | ---: | ---: |
| Less than one input, 1/8,192 | 126 | 9 | 0 |
| 1/32 | 110 | 8 | 128 |
| 1/8 | 78 | 7 | 512 |

The exact tree has 126 leaves for a reason. Asking for a group majority has three ways to finish with yes and three ways to finish with no. Either answer from B leaves a two-group question with 21 leaves. Attaching a fresh copy at all six exits gives **3 × 21 + 3 × 21 = 126**. Computing all four group votes without simplifying would give 6⁴ = 1,296 leaves.

[Inspect the six runs including the dual](../code/evidence/paired_skip.jsonl) · [See how many inputs take each path length](../code/evidence/paired_demo.jsonl)

## The result in plain language

The [question of Blanc, Lange, Qiao and Tan](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4) asks whether every increasing Boolean function with a small decision tree can be learned efficiently as a tree. Increasing means that changing a no to a yes cannot switch the light off.

**Theorem 1.1 gives a deterministic polynomial-time learner for a family of hidden formulas with no depth limit.** Think of each group as a smaller voting problem on its own set of inputs. At each stage, list the minimal ways to force yes, or work with the ways to force no. The first example has three rows, AB, BC and CD.

* A position can appear in only a fixed number of rows at that stage.
* Each row can require many ordinary conditions that are just ANDs of raw bits. A fixed number of its conditions can be more complicated. In the opposite orientation, exchange AND and OR.
* A stage with only logarithmically many classes of interchangeable positions can instead use a separate procedure. It can occur at any level.

The [earlier grouping proof](../guards/) relied on a position private to each group of marked rows. The middle row BC has no position of its own when all four letters are marked. The new argument allows overlapping rows without that requirement. [Section 8](../paired.pdf#page=21) constructs a recursive example that excludes the earlier representation even when the hidden formula can be changed.

[Theorem 5.3](../paired.pdf#page=15) allows more complicated children by using the lengths of short explanations. [Theorem 9.1](../paired.pdf#page=25) can justify an early question even when its cost grows. It checks the cost of each prefix, including later questions that a particular input might skip. The example on [page 27](../paired.pdf#page=27) explains why any fixed ceiling on the cost can miss these savings.

**The general case remains open.** No hardness claim follows from the difficulty of a particular search.

## Why failed tests matter

A tree can spend time ruling out a row and then find that its remaining work is still expensive. Paying for both with the same full allowance at every level can grow too quickly. The paper uses two comparisons.

1. A path returning zero in one comparison pays for the rows that failed. Restoring earlier questions matters because one of those questions may have ruled out several rows.
2. A path in a second comparison pays for a separate part of the rule that still needed to be evaluated.

Both comparisons bound the cost of the same final strategy. We can use the one that leaves more room for the earlier questions. The [two-path proof](../paired.pdf#page=10) explains why the paths may be different. The [expansion argument](../paired.pdf#page=19) includes every copied continuation in the ordinary tree.

### A bit that matters only rarely

On the [recursive graph example](../paired.pdf#page=23), a fixed error tolerance can hide most of the structure. The proof chooses a smaller tolerance and exhibits a set of inputs on which one selected bit determines the whole answer. It works for every bit. Ignoring any one of them on all inputs would cost at least four times the allowed error.

## Reproduce the example

Run from the repository root with Python 3.10 or later. The learner needs no third-party packages.

```sh
cd problems/23-decision-tree-learning/gate-rank/code
python3 -B skipped_demo.py --summary
python3 -B replay.py --only paired_skip paired_stop paired_cap
```

The summary prints one record per tree. The next command checks the saved path counts, early exits and a weighted search. To see the actual tree arrays, omit `--summary`. Each branch records a zero-based bit number, the zero branch and the one branch. An integer is a leaf label.

The [offline board](board.html) opens directly from a local checkout. Keep [the exported trees](learned.js), [script](vote.js) and [styles](vote.css) next to it. From this guide's directory, `node check.cjs` uses Python to compare all 12,288 predictions with freshly exported trees.

| What was checked | Where to look |
| --- | --- |
| 15,560 returned trees, all monotone truth tables through five bits | [Census](../code/evidence/paired_tables.jsonl) · [Verifier](../code/verify_paired.py) |
| 4,141 weighted searches checked by a separate recursion | [Counts](../code/evidence/paired_games.jsonl) · [Method](../code/verify_weighted_play.py) |
| Questions removed and restored along a zero path | [Pair simulation](../lean/Monotone/PairLift.lean) · [Restored charges](../lean/Monotone/FailureCover.lean) |
| Early tests on a graph with up to 3,564 edges | [Every recorded history](../code/evidence/paired_stars.jsonl) · [Proof](../paired.pdf#page=22) |
| A later witness can pay for an earlier failure | [Figure 10](../paired.pdf#page=26) · [Lean](../lean/Monotone/PriceScan.lean) · [Tests](../code/evidence/paired_prefix.jsonl) |
| Formal coverage, contributions and limitations | [Lean 4](../lean/README.md#accounting-for-failed-tests) · [Verification record](../verification.md) |

**Preprint** · Nazeeh Abdul-Hadi, *Learning monotone decision trees by accounting for failed tests* (2027). Developed with AI assistance. The result has not been peer reviewed.

[More on increasing targets](../) · [Decision tree learning](../../) · [Open Mathematics](../../../../) · [Figure source](groups.tex)
