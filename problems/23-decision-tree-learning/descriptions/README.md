# From short formulas to decision trees and polynomial explanations

[Paper](tradeoff.pdf) · [LaTeX](tradeoff.tex) · [arXiv source bundle](tradeoff.tar.gz) · [Finite checks](code/) · [Lean statements](../barrier/lean/ExplainAcceptance.lean) · [Verification and contributions](verification.md)

Suppose a formula already predicts every Boolean label correctly. How hard is it to return an ordinary decision tree? Could one first find a single region where a short explanation is reliable?

**On one promised class, returning an accurate tree takes polynomial time while finding a single lower-degree explanation is hard under the randomized grid-clique hypothesis.** The algorithm can choose the label, field and location of the explanation. The lower bound even allows the algorithm to receive a particular accurate tree along with the exact formula. It concerns explaining the target.

## Measure the supplied description

The paper studies a parity of signed terms, each using $t$ variables, with a separate known parity on other variables. Each term has at least $7t/8$ positive literals. Distinct terms share at most $t/256$ variables. Two terms true together have disjoint supports. The unmasked part is promised to have a tree of at most $2^{\beta t}$ leaves. The mask length $\lfloor2\rho t\rfloor$ is chosen with $\beta\le 2(1-\rho)$, so the complete tree size bound is $s=4^t$.

The learner sees the term list and the complete multilinear polynomial over the field of two elements. It may query any inputs adaptively. Write $B$ for the encoded length in bits, $b=\lceil\log_2(2+B)\rceil\le t$, $\lambda=\lceil n/t\rceil$ and $A=\lambda b/t$. The uniform error is $1/s$. All logarithms below are binary except $\ln$.

| Output | Algorithm | Conditional obstruction |
| --- | --- | --- |
| Explicit tree | $2^{O(tL)}\operatorname{poly}(n)$ for $L=\min(1+A,\log(2+\lambda))$ | No uniform $2^{o(tL)}\operatorname{poly}(n)$ algorithm. Every fixed cap on $A$ is tractable. Every admissible unbounded enlargement rules out polynomial time in $n,s$. |
| One explanation of degree below $t$ | Polynomial time in $n,s$ for $A\le1/\ln 2$ | For **each** fixed cap greater than $1/\ln 2$, no uniform $2^{o(t\log(2+\lambda))}\operatorname{poly}(n)$ algorithm. |
| One explanation of degree $t$ | Use the supplied polynomial or its complement. This works through any input of the selected label. | None. |

An explanation is a polynomial nonzero on some Boolean input and a proposed label. The uniform mass on which the polynomial is nonzero and the label is wrong may be at most $1/s$. A conditional error bound of $1/s$ also suffices. Programs must permit efficient exact evaluation. The supplied parity mask leaves the target balanced after fixing fewer than its length in coordinates. Nevertheless short, error-free explanations exist through almost every point on the learning promise.

## Other conclusions

* Theorems 1.1 and 1.5 distinguish the uniform lower bound over the class from the sharper leaf count when $A$ grows and relative intersections vanish. In that regime the coefficient of $At$ in the upper bound on log leaves is $2\ln2+o(1)$. Under the hypothesis a smaller leading constant cannot hold uniformly within the stated time bound.
* Theorem 1.2 and Corollary 1.3 separate search on promised small trees from deciding whether such a support exists. In the decision problem only the small side promises a small tree. Theorem 1.4 identifies a finer scale of allowable mass on the wrong label.
* Theorem 1.6 finds a maximal monomial in a specified block of variables of a degree-$d$ polynomial over any field. Only Boolean evaluations are used. The number of evaluations is $O(2^d\log((v+2)/\delta))$ with $v$ selected variables and failure probability $\delta$. One observed difference supplies a new input for the next comparison.

## Relation to Problem 23

[Molei Wang](https://github.com/Lixiaoyiao/learning-theory-lean/blob/cb1a551860214020d9894b7d89ecf31aeef668ca/papers/09_cost_of_returning_decision_tree.pdf) already gives the conditional negative answer to the original question. See the [separate replay and chronology](../prior/). The new construction keeps Wang's graph and code parameters. It augments each base term by a two-part address, a test on a line of a projective plane and a positive suffix. Small sets of positions cannot hit all these extensions without revealing a cover in the original instance.

The hard family is easy at fixed error. Predicting the mask alone makes error at most $M2^{-t}$ for $M$ raw terms, which tends to zero on the constructed sequences. No unconditional exclusion, fixed-error result from exact grid clique, or external peer review is claimed.
