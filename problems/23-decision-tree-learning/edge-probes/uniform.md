# Four bits to check an answer, four and a half to find it

[Illustrated paper](uniform.pdf) · [LaTeX](uniform.tex) · [arXiv source bundle](uniform.tar.gz) · [Try all 16 addresses](https://nazeeh111.github.io/research/decision-tree-learning/#subcube-partitions) · [Lean on certificates](../barrier/lean/FairAcceptance.lean) · [Lean on the threshold](../barrier/lean/ThresholdAcceptance.lean) · [Finite checks](code/uniform.py)

**A short explanation can be hard to find.** The following table uses four address bits and eight data bits. Read the first two address bits down the side and the last two across the top. The entry tells you which data bit is the answer.

| First two \ Last two | 00 | 01 | 11 | 10 |
| :--: | :--: | :--: | :--: | :--: |
| **00** | $d_1$ | **$d_7$** | $d_5$ | $d_5$ |
| **01** | $d_3$ | **$d_7$** | $d_2$ | $d_3$ |
| **11** | $d_6$ | $d_6$ | $d_2$ | $d_8$ |
| **10** | $d_1$ | $d_4$ | $d_4$ | $d_8$ |

The addresses **0001** and **0101** point to the same data bit. Either way, the pattern **0∗01** and the value of $d_7$ settle the answer. The star can be zero or one. This is a four-bit certificate. Every address has one.

A decision tree has to find the right certificate. Read bits 1 and 3 first. If both are zero, only the top left square of four entries remains.

* If bit 4 is one, read $d_7$ and finish in **four reads**.
* If bit 4 is zero, bit 2 decides between $d_1$ and $d_3$. Then read that data bit. This path needs **five reads**.

Eight addresses take four reads and eight take five. The best exact tree averages 4½ reads on fair bits. [Lemma 2.1](uniform.pdf#page=4) proves that even a tree that sometimes stops early has to pay for the advantage it obtains.

## Why the difference grows

Feed each input with the answer from a fresh copy of the same table. Repeat on disjoint bits. A subcube fixes some bits and leaves the rest free. The certificates form a partition into disjoint subcubes on each of which the function is constant.

| Levels | Bits in the input | Bits fixed by a smallest certificate | Best mean cost of an exact tree |
| ---: | ---: | ---: | ---: |
| 1 | 12 | 4 | 4.5 |
| 2 | 144 | 16 | 20.25 |
| 3 | 1,728 | 64 | 91.125 |
| 4 | 20,736 | 256 | 410.0625 |
| $j$ | $12^j$ | $4^j$ | $(9/2)^j$ |

A tree can switch between several unfinished tables. [Section 3](uniform.pdf#page=5) accounts for the information obtained on each of those visits. [Appendix A](uniform.pdf#page=24) gives a second proof with a table of rational numbers. This is the proof used for the formal lower bound.

Even a tree with error at most one third on uniformly random inputs needs at least $2^{(9/2)^j/3}$ leaves. The exact partition has $2^{4^j}$ cells. The ratio of the exponents tends to infinity, so every fixed power of the number of cells eventually falls short.

This gives an explicit answer to the separation question in [Köhler-Schindler and Steif, Sections 5.2 and 8](https://arxiv.org/abs/2408.12995). In their proposed example the answer tests whether three bits are equal, then flips it if an odd number of extra bits is one. With at least three extra bits the best mean cost multiplies exactly under iteration. The more general Conjecture 8.1 fails. [Page 7](uniform.pdf#page=7) gives a counterexample where peeking at one bit reveals which of two blocks is cheaper to finish. The general classification for iteration in Question 8.1 is left open. The [six-bit study](../average-cost/) proves a growing ratio for increasing functions by a separate existence argument.

## What this says about the learning reduction

In the [learning problem](../README.md), each membership query asks for one output of a Boolean function. A reduction can use a graph to compute these outputs. In an $h$ by $h$ grid, the goal is to find a clique with one vertex from each row. Call a graph with such a choice a yes graph. There are $N=h^2$ possible edges between two rows. The quantity $q$ counts edges inspected to compute **one** output. It puts no limit on the learner's number of membership queries.

Suppose every yes graph gives a label function with a small exact tree. At a fixed error such as one third, must every graph then have a small approximate tree?

| How the edges are chosen | Guarantee or example |
| --- | --- |
| Before reading any graph replies, with $q/N\le 1-\delta$ for fixed $\delta>0$ | [Pair comparisons](erasure.pdf#page=9) always give polynomial size. |
| Adaptively, with $q/N\le1/2-\delta$ for a fixed $\delta>0$ | A majority vote over a fixed number of graphs with added cliques gives polynomial size. |
| Adaptively, with exactly $\lfloor N/2\rfloor$ probes | For every fixed positive error below one half, the empty graph can require superpolynomial size. |
| Adaptively, with a budget of $(1/2+\delta)N$ for a fixed $0<\delta<1/2$ | There are balanced examples with linear depth on yes graphs and a superlinear logarithm of the required number of leaves on the empty graph. A separate example gives linear **size** on yes graphs and exponential size on the empty graph. |

[Figure 3](uniform.pdf#page=12) shows how two computations can agree on sparse nonempty inputs while starting from different answers at zero. [Figure 4](uniform.pdf#page=17) shows why even one edge between the first two rows can make all the difference. In the parity example only a bounded number of strings can change the answer. A tree need only follow prefixes of these strings.

## Exactly half is enough for a gap

[Theorem 8.1](uniform.pdf#page=20) gives a single rule for each grid size and probe budget. At $q=\lfloor N/2\rfloor$, all graphs with a solution have exact trees with at most $2N$ leaves. On the empty graph even a tree that is wrong one time in three needs more than **every fixed power of $N$** for sufficiently large $N$. The input itself has at most $1+\lfloor\log_2 N\rfloor^2$ bits.

The same problem arises if the budget fraction gets arbitrarily close to half from below. The exact condition for a polynomial guarantee at fixed error $0<\varepsilon<1/2$ is that, from some point on, the fraction stays below half by a fixed positive amount. [Lean statement](../barrier/lean/ThresholdAcceptance.lean)

### Why skipping a block helps

Picture four blocks of possible edges numbered 0, 1, 2 and 3. The positions in each block have alternating colors 1 and 0. A hit means that the edge is present. Read the colors of the hits in order. The rule starts with one bit, **skips the block named by the address**, then changes its bit to the color of every hit it encounters. It can skip a position whose color already matches the bit. If the bit changes more times in any one block than the address allows, stop and answer zero.

[Figure 5](uniform.pdf#page=21) uses this graph. Block zero has no hits. Blocks one, two and three have hit colors 101, 0 and 1. Start with the parity of the two address bits.

| Address | Starting bit | What happens | Answer |
| ---: | ---: | --- | ---: |
| 0 | 0 | The first change in block one already exceeds the limit. | 0 |
| 1 | 1 | Skip block one. The bit changes once in each of the last two blocks. | 1 |
| 2 | 1 | The colors 101 cause two changes. Skip block two and finish at one. | 1 |
| 3 | 0 | The colors 101 cause three changes. Block two sets the bit to zero. Skip the last block. | 0 |

On a nonempty first pair of rows the general answer is a comparison with a fixed integer, with at most three exceptions. This graph shows that all three can matter. On the empty graph the starting bit survives.

The final step uses a long address made of certificates from the table. To compare it with a fixed address, check each proposed certificate in turn. At the first failure, find **just that one** certificate to decide the comparison. Later certificates are unnecessary. [Figure 6](uniform.pdf#page=22) shows the first mismatch. On the empty graph the tree must predict the parity of the outputs of all the tables, even when it interleaves their queries. [Check the scans and comparisons](code/half.py)

## Two finite examples

* [The 17-bit example](uniform.pdf#page=18) uses a budget of $7N/8$. Every graph with a solution needs at most 258 leaves. The empty graph needs at least 43,691 at one-third error. On [one explicit graph](uniform.pdf#page=19) the exact tree checks whether the first sixteen bits match a single string. It uses 34 leaves. [Run the example](code/grid512.py)
* [Recovering one missing value](uniform.pdf#page=11) is a different task. You can ask for the value at other inputs. At exactly half of $N$, every randomized strategy with fixed error below one half needs at least a constant times $\sqrt N$ requests. On the cube, $2N-1$ requests suffice for exact recovery. On grids a [weighted comparison](uniform.pdf#page=13) gives polynomial time for every number of rows. In the [six-row example](code/weighted.py), counting cliques equally gives the wrong answer in both tests.

Recovering **one** missing value with polynomially many requests can still be expensive to express as a tree. Each request can depend on the previous answers. Substituting an entire decision tree at every request can multiply the leaf count at every step.

**Scope.** The empty graph is easy to recognize. Even a graph without a solution may have a small exact tree in these examples. A computational barrier at fixed error from exact Grid Clique would require more. The original polynomial-time question already has a conditional negative answer from [Molei Wang](https://github.com/Lixiaoyiao/learning-theory-lean/blob/cb1a551860214020d9894b7d89ecf31aeef668ca/papers/09_cost_of_returning_decision_tree.pdf), using a precision that depends on the problem size. See the [verification record](verification.md) and [source check](literature.md).
