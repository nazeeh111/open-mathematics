# A hidden variable order in monotone decision tree learning

[Paper, 22 pages](order.pdf) · [LaTeX](order.tex) · [Source bundle](order.tar.gz) · [Try the switches](https://nazeeh111.github.io/research/decision-tree-learning/order/) · [Programs and Lean proofs](verification.md)

**The order is hidden, and the learner can find a different one.** Suppose some reader can compute an increasing Boolean rule by scanning the bits once in a suitable order, using only a fixed number of memory states. Suppose also that a decision tree with at most $s$ leaves computes the rule. A deterministic algorithm can learn and write an ordinary decision tree of uniform error at most $\varepsilon$ in polynomial time in $n,s,1/\varepsilon$. It asks at most $(n+1)s$ membership queries.

The reader and the tree can use entirely different orders. The algorithm receives neither one. It needs no width bound as input. Its time guarantee depends on the existence of a fixed width bound.

## Four switches, eight backups

A device works if every switch is on. It can also survive one switch being off if both backups for that switch are on. Read the first backup of each switch before any other bits. You need to distinguish all 16 possibilities. For example, if switch three turns out to be the only failed one and its second backup works, the entire answer depends on its first backup.

Now take a switch together with its two backups. Between triples, you need to remember only one of three situations.

1. Everything so far has worked.
2. One failure was covered.
3. A failure could not be covered, or there were two failures.

A fourth state suffices inside a triple. The **width** is the largest number of states needed at any step. [Figure 1](order.pdf#page=2) shows both orders.

| Stage in the recorded run | Result |
| --- | ---: |
| Width if the first backups come first and the second backups next | 16 |
| Distinct membership queries | 110 |
| Width in the order the learner found | 9 |
| Errors of the intermediate program | 0 of 4,096 |
| Depth and leaves of the final tree | 10 and 300 |
| Errors of the final tree | 128 of 4,096 |

The error rate is $1/32$ with a tolerance of $1/16$. The algorithm aims for a provable bound. The wiring gives a width-four order, and a person who knows it can build an exact 19-leaf tree. Both are smaller than what the learner found. The [interactive version](https://nazeeh111.github.io/research/decision-tree-learning/order/) lets you follow the actual tree, including an input it gets wrong.

## How the algorithm finds the order

* **Find the important inputs.** A minimal yes input loses its yes whenever any one of its ones is switched off. There are at most $s$ minimal yes and maximal no inputs together. Each must reach a different leaf of any exact tree. [Figure 2](order.pdf#page=10) shows how a new minimal yes input can be located one prefix at a time.
* **Choose a manageable order for each prefix test.** Record each known minimal input by the product of its one positions, using a different variable for each position. The sum is a sparse polynomial. The ranks of its mixed derivative matrices let us choose which positions to read together. [Proposition 2.1](order.pdf#page=5) explains why controlling this rank bounds the memory required.
* **Write a tree.** The exact program can share states, while a decision tree must pay for every repeated subtree. The algorithm predicts an answer before each bit it tests. [Sections 4–7](order.pdf#page=11) bound the maximum number of incorrect predictions by comparing against any exact tree, including ones that switch back and forth between blocks. On fair inputs a long path with few mistakes has small probability. The algorithm expands the tree until the unfinished paths have total probability at most $\varepsilon$.

## What remains open

The [COLT 2022 question in Section 4](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4) gives only the leaf bound and monotonicity. [Proposition 8.1](order.pdf#page=21) gives increasing rules with small exact trees that require large width in **every** order, even with some error allowed. The query count remains polynomial without the width promise. The time spent finding orders, testing prefixes and converting the resulting program can then be much larger.

[Reproduce the learner](verification.md) · [Compare the hidden control method](../hidden-controls/) · [Return to the main question](../)
