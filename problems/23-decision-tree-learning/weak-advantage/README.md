# Weak prediction by decision trees under the uniform distribution

[Paper](weak.pdf) · [LaTeX](weak.tex) · [arXiv source](weak.tar.gz) · [Exact checks](code/) · [Verification and contributions](verification.md)

**Unrefereed manuscript.** A prediction with advantage $\nu$ makes at most $1/2-\nu$ errors under the uniform distribution. We show what a fast learner achieving a very small advantage would imply for approximating binary constraint systems.

## Main result

Fix rational $1/2<\gamma<\sigma<1$ and $\eta>0$. Set $k_D=\lceil\log_2 D\rceil$, $w=\lfloor k_D^\sigma\rfloor$ and $\nu=2^{-\lceil D/2^w\rceil}$. Suppose the learner has time $2^{O(D)}$, arbitrary adaptive membership queries and success probability at least $2/3$. Either guarantee below suffices.

* Return a tree of advantage $\nu$. The output may even be an affine partition with an affine label on each part, or a tree branching on Boolean functions of a bounded number of parities.
* At a uniform input, pin $O(D)$ ordinary coordinates so a uniform completion has the input's label with probability at least $1/2+\nu$. Here success is joint in the input and algorithm randomness.

The learner need only handle balanced targets of ordinary depth at most $D$ on $n=\lceil D k_D^\eta\rceil$ coordinates, all with influence at least $\alpha D/n$ for any fixed rational $0<\alpha<1$. An explicit parity of at most $D\,2^w$ width-$w$ conjunctions can be supplied. At most $D/k_D^\delta$ of them hold simultaneously, with $0<\delta<\min(\eta,\sigma-\gamma)/30$.

**Consequence.** For $K=\lceil\log_2 m\rceil$ and $A=2^{\lfloor K^\gamma\rfloor}$, on every satisfiable system of binary constraints on $m$ variables over at most $A$ values, one can find an assignment satisfying a constant fraction in time

$$2^{O(m\log A/\log\log m)}\operatorname{poly}(F+1),$$

where $F$ is the description length. Only assignments verified on the original constraints are returned. An effective $2^{o(D\log\log D)}$ clock instead gives fraction $1/\lceil\log K\rceil^2$ in $2^{o(m\log A)}\operatorname{poly}(F+1)$ time. Corollary 1.2 states the corresponding conditional exclusions. An elementary search over partial assignments learns an exact tree in $2^{O(D\log\log D)}$ time in this dimension.

## What was already known

[Molei Wang's Theorem D.1](https://github.com/Lixiaoyiao/learning-theory-lean/blob/cb1a551860214020d9894b7d89ecf31aeef668ca/papers/09_cost_of_returning_decision_tree.pdf) already gives the constant-fraction consequence for an ordinary tree learner at fixed error below $1/2$. Theorem T.4 treats gates on parities at error $1/s$ in a different construction. Theorem 1.1 of that paper gives the prior conditional barrier for [the original problem](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf). See the [audit](../prior/).

The new result extends the approximate constraint implication. A missed test can force one private bit into the label. With many disjoint missed tests the predictor has very small advantage, even after conditioning on affine equations that correlate their bits. The proof charges exceptional blocks by linear rank and uses the full product estimate in Lemma 5.3. This needs a separate approximation hypothesis to give hardness. Whether the exact grid-clique implication holds at fixed error is still unresolved here.
