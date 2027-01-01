# Fitting decision trees to high accuracy

[Read the paper](precision.pdf) · [Try the 256 ballots](https://nazeeh111.github.io/research/decision-tree-learning/precision/) · [LaTeX](precision.tex) · [arXiv source](precision.tar.gz) · [Run the learners](code/) · [Lean 4 and checks](verification.md)

**All eight mistakes are in one square.** Eight people vote. The first pair need one Yes, the second pair need two. When the pairs agree, their decision stands. If only the first pair agrees to the proposal, a majority of the next three decides. If only the second pair agrees, the eighth person decides alone.

[![The three trees make 56, 8 and 0 mistakes. Each square contains sixteen ballots. The square that needs the eighth vote is outlined.](votes/mistakes.svg)](https://nazeeh111.github.io/research/decision-tree-learning/precision/)

The second tree gets 248 ballots right. It never asks the eighth voter. On exactly one setting of the two pairs, the last vote matters. There are eight ways the other three voters can split, and the tree gets one of the two possible endings wrong for each. [Change a vote and follow its path.](https://nazeeh111.github.io/research/decision-tree-learning/precision/)

## More search now or a bigger tree later?

A **face** fixes some answers and leaves the rest open. Many orders of asking the same questions reach the same face. We process it once per fit.

| Training run | Faces processed | Leaves written | Mistakes out of 256 | Label queries |
| --- | ---: | ---: | ---: | ---: |
| Three successive fits | 261 + 678 + 120 = 1,059 | 36 | 0 | 74 |
| One more thorough fit | 4,752 | 28 | 0 | 74 |

The first run raises two cutoffs to make the tradeoff visible. Only the second uses the proof settings. An independent search gives 28 as the minimum number of leaves. These are [measured counts](code/check_votes.txt).

## The result

Suppose the target has a decision tree with at most $s$ leaves. The learner is given the size bound and may ask for the target value on any input. It returns an ordinary tree with error at most $\varepsilon$ under independent fair input bits. It counts every copy of a subtree.

Set $L=\lceil\log_2(2s)\rceil$ and $u=\lceil\log_2(2/\varepsilon)\rceil$. The [time bound](precision.pdf#page=3) is

$$
\operatorname{poly}(n+1)\,2^{O(L\log(2L)+L\sqrt{u}+u)}.
$$

This holds for **all** Boolean targets with the size promise. With the additional promise that the target is increasing, the deterministic version needs at most $(n+1)s$ membership queries. There is also a version using only independent uniform labeled examples for unate targets. Unate means that reversing some input bits makes the target increasing. Those reversals can be unknown.

At $u$ of order $L^{3/2}$, the exponent drops from order $L^2$ in [Molei Wang’s general upper bound, Theorems F.1 and G.1](https://github.com/Lixiaoyiao/learning-theory-lean/blob/db37ce0059df11ec874ec4cff878ef4dc1ab075d/papers/09_cost_of_returning_decision_tree.pdf#page=35) to $L^{7/4}$. This compares the terms independent of dimension. Smaller input dimensions can have better bounds. The polynomial range starting at $u$ of order $L^2$ was already available using [tree rank](https://doi.org/10.1016/0890-5401(89)90001-1).

## Where the argument stops

The learner can spend more time on a single fit to keep the original leaf budget, or refine the leaves later. An increasing family forces either too much initial search or too many leaves for **every** fixed precision in this procedure. Another learner finds the related questions together on these same examples and stays within $s$ leaves in polynomial time. This is a limit of one search rule.

At fixed accuracy the exponent still contains $L\log(2L)$. [The Section 4 question](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf#page=4) remains open in this work. The missing step is a polynomial search bound for arbitrary increasing targets or a different learner.

[Return to Problem 23](../) · [Literature and branches](../gate-rank/literature.md) · [Verification scope](verification.md)
