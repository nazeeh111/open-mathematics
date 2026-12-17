# Learning decision trees from overlapping terms

[Paper](overlap.pdf) · [Standalone LaTeX](overlap.tex) · [arXiv source bundle](overlap.tar.gz) · [Programs and certificates](code/) · [Verification and contributions](verification.md)

**Unrefereed manuscript.** The conditional obstruction for the original question is due to [Molei Wang, Theorem 1.1 and Appendix B](https://github.com/Lixiaoyiao/learning-theory-lean/blob/cb1a551860214020d9894b7d89ecf31aeef668ca/papers/09_cost_of_returning_decision_tree.pdf). See the [separate audit](../prior/). Wang’s Theorem E.1 already reaches a log inverse error of order $2^{O(\sqrt{\log D\log\log D})}$ with a supplied DNF. Here we ask how much time a learner needs when several terms can be true at once.

## What the learner can recover

Suppose each term in a list fixes at most $w$ bits, and at most $t$ terms hold at any input. The output bit may be **any Boolean function of the list of matches**. The learner gets membership queries and the numbers $n,w,t$. It does not need the list, its length or the rule for combining the matches.

Theorem 1.1 gives an exact tree in $2^{O(tw^2)}\operatorname{poly}(n+1)$ time, deterministically, with $2^{O(tw)}\log(n+2)$ nonadaptive queries. The depth bound, for $k=\lfloor w/2\rfloor$, is

$$
\left\lfloor t(w-k)\frac{(k+1)^{k+1}}{k^k}\right\rfloor\le tw^2.
$$

The leading constant $e/4$ as $w$ grows is sharp for the strategy which selects a largest monomial and branches on the entire block, allowing $t$ to vary. The same hard example for that strategy has a short alternative tree. The [randomized implementation](code/learn.py) uses adaptive queries and the simpler $tw^2$ cap. The [independently stated Lean theorem](../barrier/lean/OverlapAcceptance.lean) checks a randomized learner with the smaller of the two caps.

## When the cost is necessary

Let $s=n=2^D$. Require a balanced target with an exact tree of depth at most $D$. Fix a positive rational $\delta$ and use uniform error $2^{-\lceil\delta w\rceil}$. Under randomized grid-clique hardness, Theorem 1.3 excludes time $2^{o(tw^2)}\operatorname{poly}(n)$ when

$$
w\ge2^{C\lambda(D)},\qquad D=o(tw^2),\qquad tw^2=O(D\log w).
$$

Here $C$ is an absolute constant, $\lambda(D)$ is the rounded $\sqrt{\log D\log\log D}$ of the paper and the schedules are polynomial-time computable in $D$ with $\log w(D+1)=O(\log w(D))$. Each of the $t$ layers of terms is pairwise disjoint.

| Supplied formula | Permitted output |
| --- | --- |
| Disjunction of all terms | Any explicit tree, graph partition or CNF |
| Parity of all terms, $t\ge2$ eventually | Any of the preceding outputs or a DNF, chosen at the end of the run |

The learner may also receive the real, binary and Walsh expansions and all minimal forcing patterns through width $\lfloor D/\lceil\log w\rceil\rfloor$. These descriptions together fit in $n$ bits. The parity case gives the same exclusion for predicting a uniform anchor’s label from at most $cD$ pins under uniform completion. The local upper exponent from prime enumeration matches at $tw^2=\Theta(D\log w)$.

At the polynomial-time boundary the negative result requires no jump condition on $w$ and allows $tw^2/D$ to grow arbitrarily large. Corollary 8.2 gives the precise range and the alternative under [Li’s length hypothesis](https://hexagonmath.org/pdf/2610.00613v2#page=11). Corollary 8.3 specializes to the original weakly proper membership-query problem. These barriers use vanishing error.

## Further distinctions

* Corollary 1.4 gives a conditional lower bound at binary degree $a=D^{o(1)}$ and error $2^{-a}$. The time exponent $D\log a$ matches for either normal form and for local prediction. A matching tree upper bound for the entire binary-degree class is not claimed.
* Lemma 6.3 removes the dependence on the number of forcing patterns from the [earlier edit estimate](../normal/normal.pdf). The prescription must work on the ambient cube. Its factor $2^v$ is sharp.
* Theorem 7.1 gives an unconditional exponential output-size lower bound on a different class, where no small realizing tree is promised.
