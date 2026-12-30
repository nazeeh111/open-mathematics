# Learning monotone decision trees by moving between minimal inputs

[Read the paper](moves.pdf) · [LaTeX](moves.tex) · [arXiv source bundle](moves.tar.gz) · [Try the switches](https://nazeeh111.github.io/research/decision-tree-learning/moves/) · [Verification](verification.md)

A device has five switches and four sensors. In one setting, the answer follows a single sensor and ignores three switches. In another, the switches decide which sensors count. A learner can set the nine bits in any way it likes and observe a single answer. It gets no labels saying which bits are switches.

**The learner made 104 queries and wrote a 49-leaf tree.** It was correct on all 512 inputs. [Figure 1](moves.pdf#page=2) shows the two situations. [The interactive version](https://nazeeh111.github.io/research/decision-tree-learning/moves/) follows the tree’s actual questions.

## The result

Suppose an increasing Boolean function has an unknown set of at most $k$ controls. Each setting leaves a rule on at most $w$ other bits. A setting is *live* if both answers are still possible. Link two live settings when there is a path between them through comparable live settings, keeping every control on which they agree fixed.

[Theorem 1.1](moves.pdf#page=2) gives a deterministic exact learner when the data used at settings linked to each starting point total at most $W$. There is no bound on the overlap between the different unions. The output is an ordinary tree of depth at most $k+w$, counting every copy. The time is $2^{O(k+W)}\operatorname{poly}(n+1)$. At most $(n+1)s$ actual membership queries are needed if an exact tree of $s$ leaves exists.

[Theorem 1.2](moves.pdf#page=3) allows a different test at each live setting. Among any $L+1$ controls currently off, turning on at most $b$ of them must make the answer one for every data word. This test can replace the interval bound at that setting. The time becomes

$$
2^{O(W+k\log(2+b)+\min(k,L)\log(2+w))}\operatorname{poly}(n+1).
$$

In [Theorem 2.1](moves.pdf#page=5), the choice can depend even on the minimal positive input. The proof uses two observations.

1. [Count short moves](moves.pdf#page=7). When each minimal input can move to others by adding only a few bits, with enough different new bits available, the tree can collect useful votes for controls. A long walk cannot keep losing controls without adding some back.
2. [Vary two prices](moves.pdf#page=9). A bit common to two explanations can be held high. Charge one price for bits unique to the first and another for bits unique to the second. The cheapest input in between can expose controls that neither endpoint singles out.

## Scope

The result is polynomial when the exponent is logarithmic in $2(n+1)s/\varepsilon$. It is a special case of [Blanc, Lange, Qiao and Tan’s monotone question](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4). It does not require an error budget and returns zero error under its hypotheses.

The [comparisons](moves.pdf#page=14) hold even if the learner may change which inputs serve as controls. The combined criterion can still cost a factor of order $\log m$ in the exponent on targets with a short address of order $m$. The [earlier activation search](../gate-rank/pivots.pdf) handles both comparison families cheaply. The examples separate structural conditions and give no computational lower bound.

**What remains open.** A minimal input can have few short moves while the other rules reachable from it use many data and many controls remain outside the proposed pool. Even a general short-address algorithm would still need a way to handle small trees without a short address.
