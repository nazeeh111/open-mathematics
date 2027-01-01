# Four switches in a sealed box

**[Try the hidden order](https://nazeeh111.github.io/research/decision-tree-learning/hidden-scan/)** · [Read the 27-page paper](../frequency.pdf) · [Run the learners](../code/README.md#learning-an-interrupted-scan) · [Lean 4 scope](../lean/README.md#learning-an-interrupted-scan) · [LaTeX](../frequency.tex) · [arXiv source](../frequency.tar.gz)

A machine reads A, B, C and D in a secret order. It stops at the first switch that is off. The machine tells you only whether it needed more checks than the limit. How do you find the order?

Turn off one switch and leave the other three on. Do this once for each switch, always using the same limit. Then try a different limit.

[![One yes for A, three for B, none for C and two for D. Reading from zero to three gives C, A, D, B.](order.svg)](https://nazeeh111.github.io/research/decision-tree-learning/hidden-scan/)

At a limit of two, A and C both finish in time. Neither can come after B or D. Four orders are still possible. Adding the limits of one and three separates every pair. **The switch with the fewest yeses comes first.**

In the [proof](../frequency.pdf#page=15), several rows share a limit. The learner can set the other rows but cannot see how much of the limit they use. It repeats the comparison with fresh settings. A later switch can never receive fewer yeses than an earlier one. Once the counts differ, the learner has recovered the order.

## Why the order matters

Imagine a row that passes only when every switch is on. The machine usually finds a zero quickly. Across many rows, the learner needs a rule for the rare input on which almost every switch is on. In this family the machine changes its answer if the scan would run too long. That keeps the exact tree small. It also lets the learner induce comparisons that would almost never occur on a random input.

Two tempting strategies are to start with a switch whose flip often changes the answer, or a switch found in many terms of the polynomial describing the answer. Our [main theorem](../frequency.pdf#page=3) gives increasing functions where even switching between these strategies, or adding their scores, can cost far more than polynomially many leaves. The precise choices of ranks and weights matter. If the smallest exact tree has $s_*$ leaves, one regime requires at least $2^{\Omega((\log_2 s_*)^{3/2})}$ leaves at any fixed error below one half. A matching upper bound follows from the influence rule alone.

**On the very same functions** the [hidden-order learner](../code/scan_order.py) takes the dimension, a leaf bound and access to the answers. It finds and writes an exact ordinary tree in polynomial time with probability at least two thirds. All inputs may be permuted. There is no wiring diagram. The bound is asymptotic and the polynomial can be large.

## What the tests cover

| Experiment | Result |
| --- | --- |
| [Four-switch illustration](check.cjs) | All 24 orders and all eight subsets of limits. The decoder agrees with a direct scan on 192 tables. |
| [Order comparisons](../code/evidence/scan_order_orders.jsonl) | 5,220 row orders recovered for lengths three through six. |
| [Shuffled 33-bit example](../code/evidence/scan_order_example.jsonl) | Given the numerical shape and sample counts, the learner found 53,688 scan endings and wrote a tree with 68,900 leaves at depth 20. |
| [Separate check of the tree](../code/verify_scan_order.py) | Both corners of every leaf had the claimed answer. Monotonicity and the partition check cover all 8,589,934,592 inputs. |

The 33-bit example is a small version with literal switches and a finite fallback for finding the groups. The asymptotic proof uses a prescribed threshold. The [technical record](../verification.md) distinguishes proofs, finite checks, formal coverage and contributions.

## What is still open

[Section 4 of Blanc, Lange, Qiao and Tan](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4) asks for polynomial total time on **every** increasing target with a small decision tree. A learner can use other ways to choose questions. The [search by sampling](../frequency.pdf#page=7) gives a concrete goal for such a learner. It needs a procedure that proposes useful groups often enough across the restrictions that matter. A small exact tree alone has yet to give that guarantee.

[Main monotone investigation](../research.md) · [High accuracy](../../precision/) · [All results for Problem 23](../../)
