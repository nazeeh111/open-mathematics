# Finding a hidden address in a monotone decision tree

[Paper, 21 pages](address.pdf) · [LaTeX](address.tex) · [Source bundle](address.tar.gz) · [Try the repairs](https://nazeeh111.github.io/research/decision-tree-learning/repair/) · [Verification and reproduction](verification.md)

**Which bits choose the rule?** Imagine three switches and seven sensors. Each switch selects a different group of three sensors. The group votes yes when at least two of its sensors are high. Two more bits can override the votes. The learner can set the twelve bits and see the answer. It receives no wiring diagram.

Turn on just $c,x_6,x_7$. That is a minimal yes input. Lose either sensor and $x_5$ repairs the vote. Lose $c$ and $x_5$ no longer helps. This suggests trying one of the sensors and the switch as possible first tests. [Figure 2](address.pdf#page=6) shows how the learner compares repairs.

## The guarantee

An increasing Boolean rule stays true when more bits are switched on. Suppose at most $k$ hidden bits, called the address, select a rule on at most $w$ other bits. These data bits can overlap between rules. Make one additional assumption. **Whenever turning on more address bits takes one nonconstant rule to another, the two rules agree on every input.** For example, if all nonconstant rules occur at a single weight of the address, there is no extra comparison to check.

[Theorem 1.2](address.pdf#page=2) gives a deterministic membership learner. It returns an **exact ordinary tree** of depth at most $k+w$ with at most $2^{k+w}$ leaf occurrences. Its total time is

$$
4^k 2^w \operatorname{poly}(n+1).
$$

Both $k$ and $w$ may grow. Under $k+w=O(\log(2ns/\varepsilon))$, this is polynomial time in the parameters of [Blanc, Lange, Qiao and Tan, Section 4](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4). Here $n$ is the number of inputs and $s$ bounds the number of leaves of a tree computing the target. The required uniform error is $\varepsilon$. The guarantee here has zero error and success probability one. Larger output trees are allowed.

**Why two trials suffice.** First see whether a short table already describes the current rule. Check all-low and all-high completions of each entry. A disagreement reveals a new relevant bit. If the table would be too large, start with a minimal yes input and remove each of its bits in turn. Search for disjoint minimal repairs outside that input. Choose a recorded repair that works minimally for the largest number of losses. Group the bits it repairs together and leave the other bits in a second group. If it repairs every loss, use the repair itself as the second group. If there are no repairs, try any bit of the minimal yes input. The [two-choice lemma](address.pdf#page=4) gives at most two groups of bits, one consisting entirely of address bits. Try one representative from each. Testing a true address bit lowers the budget. A different test is also safe to accept if both branches succeed.

| Numbering of the same twelve bits | Distinct requests | Leaves | Depth | Wrong answers out of 4,096 |
| --- | ---: | ---: | ---: | ---: |
| Switches and overrides first | 994 | 192 | 8 | 0 |
| Reversed | 528 | 128 | 7 | 0 |

In the first run the tree starts with the sensor $x_6$. The aim is to compute the rule. The learner need never reconstruct the physical wiring. [Run the example](verification.md#run-the-example).

## Further results

- [Theorem 4.2](address.pdf#page=7) allows addresses inside addresses and conjunctions or disjunctions on disjoint inputs. Charge each address its length plus the largest cost of a selected rule. Add the two costs at a disjoint operation. Given an upper bound $d$ on this cost, the learner writes an exact tree of depth at most $d$ in $2^{O(d)}\operatorname{poly}(n+1)$ time. It sees none of the expression.
- [Theorem 5.1](address.pdf#page=11) allows a separate learner at each address for a common class closed under restrictions and unused positions. For example, one can use a [bounded-memory reader](../hidden-order/) with different reading orders in different sections. The proof accounts for testing proposed splits, validating accuracy and making physical copies of trees.
- [Proposition 6.1](address.pdf#page=14) gives overlapping windows outside two earlier structural criteria. [Theorem 7.1](address.pdf#page=17) gives a limitation in the other direction. A short tree can switch **AND** to **OR** on the very same pair. Even an increasing approximation can require large cost in the nested model.

## What remains open

The [last example](address.pdf#page=20) shows why removing agreement is difficult. A repair can require a new switch and a new sensor together. The proof uses agreement to separate the two kinds of repair when a sensor is lost. Even solving that case for short addresses would leave a second step. An arbitrary increasing function with an $s$-leaf tree comes with no short address. The general Section 4 problem remains open in this investigation.
