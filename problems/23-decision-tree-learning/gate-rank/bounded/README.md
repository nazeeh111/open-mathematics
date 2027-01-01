# What can a decision tree forget?

**[Read the paper](../bounded.pdf)** · **[Try the ninth question](https://nazeeh111.github.io/research/decision-tree-learning/saved-question/)** · [Run the learner](../code/README.md#bounded-occurrence-at-every-gate) · [Lean 4 coverage](../lean/README.md#bounded-occurrence-at-every-gate) · [LaTeX](../bounded.tex) · [arXiv source](../bounded.tar.gz)

Two paths through a decision tree have each checked eight switches. Both need to find out whether **b and d** are on. The first path has already checked a different switch, b′. The second remembers that b is on. Give each one more question.

[![At the ninth question the first path checks b but still needs d. The second path remembers b and checks d, so it can turn the light on.](paths.png)](https://nazeeh111.github.io/research/decision-tree-learning/saved-question/)

[Change the pair to b′ and d′](https://nazeeh111.github.io/research/decision-tree-learning/saved-question/) and the other path finishes first. The same reversal happens in the twelve-switch example and the full 1,148-switch test. The planner can reuse one calculation for both paths. The writer must still remember the answers each path actually saw.

## The result in plain language

An increasing rule may be made of smaller increasing rules on separate blocks of switches. The learner receives no diagram of these rules. It can set the switches however it likes and ask only whether the final light is on.

At a gate, write one row for each **minimal way to force the light on**. For instance, the four rows below mean that the light comes on if every switch in any one row is on.

| Row | What has to be on |
| ---: | --- |
| 1 | x, a, b, c |
| 2 | z, a |
| 3 | z, c |
| 4 | b, d |

No switch occurs in more than two rows. Now replace each switch by another gate on fresh inputs. Keep going as deep as you like. The bound applies **inside each gate**. Rows may have any length and every position can hold a complicated rule.

[Theorem 1.1](../bounded.pdf#page=2) gives a deterministic polynomial-time learner when this local occurrence bound is a fixed constant. Each gate can instead use minimal ways to force zero. Gates with few groups of interchangeable inputs are allowed too, even if their row lists are very large. A majority vote has just one such group.

The additional promise is that the target has an ordinary tree with at most *s* leaves. Given the number of switches *n*, that bound and a tolerance ε, the learner writes an ordinary tree with error at most ε on equally likely inputs. For fixed occurrence bound *D* and at most *c* interchangeable groups at symmetry gates, the time bound is $2^{O_D(c)}\operatorname{poly}_D(n,s,1/\varepsilon)$. A logarithmic number of groups therefore suffices. The exponents depend on *D*.

**What changed.** The [previous learner](../paired/) imposed another condition on the children in a row or the size of a remaining search. The new theorem removes that requirement. The [paper on repetition](../../repetition/) counts copies of a variable throughout an entire tree. It gives a different guarantee.

## Try a hidden rule

In the experiment below, five groups of three people vote. A group needs two yes votes. Two neighboring yes groups pass the proposal. The learner received 15 input positions, a leaf bound of 7,776, an accuracy target and a way to ask about a full ballot. The voting groups and their order were hidden.

| Allowed error | Different ballots queried | Leaves written | Longest path | Wrong answers on all 32,768 ballots |
| --- | ---: | ---: | ---: | ---: |
| Less than one ballot | 2,556 | 1,116 | 15 | 0 |
| 1/16 | 2,556 | 700 | 11 | 1,216 |

The smaller tree misses **3.71%** of all ballots. Its allowance was 6.25%. We checked every ballot and counted every copy of every leaf. [Reproduce these two runs](../code/README.md#bounded-occurrence-at-every-gate) · [Inspect the four- and five-group records](../code/evidence/bounded_example.jsonl)

## Inside the proof

1. **Make choices in stages.** A short check can remove long rows from consideration. [Theorem 4.1](../bounded.pdf#page=9) bounds both the cost of these checks and the number of different questions left. [Figure 7](../bounded.pdf#page=20) shows why the search can offer many choices early and fewer later.
2. **Forget selectively.** If a long row fails, the planner keeps a reason for the failure. Some earlier ones need no place in the next search state. [Lemma 6.2](../bounded.pdf#page=15) shows why this is sound. The separate [replay](../bounded.pdf#page=17) restores the actual tests.
3. **Pay for all copies.** A child can give the same answer by several paths. Every path gets its own copy of what comes next. [Figure 9 and equation (29)](../bounded.pdf#page=26) count those paths and bound the total probability of unfinished work, including rare cases.

The [two-path demo](board.html) illustrates a fixed local strategy. The rule that chooses the cheapest plan need not choose it. At width four it uses a reduced threshold to make the example small. At width 288 it uses the proof threshold for two occurrences. [Python experiment](../code/probe_demo.py) · [All twelve settings](../code/evidence/bounded_demo.jsonl) · [Independent check](check.cjs)

## Where the argument stops

Choosing a longest surviving row, then trying its largest child, can require **superpolynomially many leaves** even if the allowed error is 1/64. The [construction](../bounded.pdf#page=27) explains why testing short rows first works on that family. The lower bound applies to the specified greedy rule.

[Blanc, Lange, Qiao and Tan’s unrestricted monotone question](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4) remains open. A small decision tree alone supplies no fixed occurrence bound to this proof. [Remaining obstacle](../research.md) · [Sources and earlier reductions](../literature.md) · [Verification and contributions](../verification.md)

**Preprint** · Nazeeh Abdul-Hadi, *Learning monotone decision trees with bounded occurrence at every gate* (2027). Developed with AI assistance. The formal results cover individual proof steps. No peer review or submission is claimed.

[All monotone learning results](../) · [Decision tree learning](../../) · [Open Mathematics](../../../../)
