# Uniform proper learning with few relevant variables

[Paper](few.pdf) · [LaTeX](few.tex) · [arXiv source bundle](few.tar.gz) · [Reproduction](verification.md) · [Checks](code/)

**Unrefereed manuscript.** [Molei Wang](https://github.com/Lixiaoyiao/learning-theory-lean/blob/cb1a551860214020d9894b7d89ecf31aeef668ca/papers/09_cost_of_returning_decision_tree.pdf) already gives a conditional answer to [Blanc, Lange, Qiao and Tan’s Open Problem 1](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf). Wang’s Appendix E also lets the ratio of dimension to log size grow arbitrarily slowly. See the [audit of Wang’s proof](../prior/).

## The tradeoff

A depth-$D$ tree has at most $s=2^D$ leaves. Suppose that at most $Dh$ bits are relevant and that the function depends on the truth values of width-$w$ terms. At most $t$ terms can hold simultaneously. Theorem 1.2 gives the time exponent

$$
B=\min\{tw^2,D\log_2 h\}.
$$

* **Upper bound.** With only membership queries, a deterministic algorithm learns an exact tree in $2^{O(D+B)}$ time and uses $2^{O(D)}$ nonadaptive queries. Neither the terms nor the function combining them need be known. The input has $Dh$ or $2^D$ bits in the theorem.
* **Conditional lower bound.** Under the stated randomized grid-clique hypothesis, time $2^{o(B)}\operatorname{poly}(s)$ cannot achieve uniform error $2^{-\lceil\delta w\rceil}$ for fixed rational $\delta>0$. Success must have probability at least $2/3$ for each target. The learner may ask adaptive membership queries and output any explicit tree within its running time. The target can be balanced with exactly $Dh$ known relevant variables.

For this matching range $h\to\infty$, $h\le w\le D$, $D=o(tw^2)$, $\log h(D+1)=O(\log h(D))$ and $w\ge 2^{C\lambda(D)}$ for an absolute constant $C$. Here $\lambda$ is the rounded $\sqrt{\log D\log\log D}$ defined on page 2. The integer schedules are computable in polynomial time in $D$. At the polynomial-time boundary Corollary 1.3 drops the jump condition. Constant $h$ gives a polynomial-time exact algorithm. Theorem 1.5 gives the separate rate under Li’s length hypothesis.

| Formula supplied in the lower bound | Allowed global output | Upper bound $V$ on total influence |
| --- | --- | --- |
| Disjunction of at most $t$ disjoint layers | Tree or CNF | $w$ |
| Parity of at most $t$ disjoint layers, $t\ge2$ | Tree, CNF or DNF | $\min\{D,tw\}$ |

Within each layer at most one term can hold. Different layers may be active together. The learner may also receive the exact real and binary polynomials, the Walsh expansion and every prime certificate for either label through width $\lfloor D/\lceil\log h\rceil\rfloor$. These data together take fewer than $s$ bits. In the polynomial-time exclusion the width supplied may be any prescribed polynomial-time computable $o(D)$.

## Influence and local prediction

Under the same lower-bound conditions, every relevant variable can have influence at least $\alpha V/(Dh)$ for any fixed $0<\alpha<1$. For global output the factor can approach one as specified in Corollary 7.3. Proposition 7.1 gives the finite upper bound $(|A|+1-2^a)p\le D-a$ for any set $A$ of variables of influence at least $p$ and $0\le a\le D$.

The lower bounds also hold for returning at most $cD$ pins at a uniform anchor, $c\ge1$ fixed, with conditional disagreement at most the stated error. The guarantee is joint over the anchor and learner. Even allowing a choice of adaptive filling order and conditional probabilities in $[1/3,2/3]$ does not avoid this reduction. The local upper bound here is $2^{O(D\log(2h))}$.

The proof stores many logical tests as parities of overlapping sets of physical bits. A small number of pins excludes only a controlled number of tests. The remaining prescribed outputs can be set simultaneously. A cycle of possible parity windows spreads influence across the input, while two possible locations keep the active tests disjoint from the chosen window. All lower bounds in this paper use vanishing error.
