# Short certificates and the cost of learning balanced decision trees

[Paper](normal.pdf) · [Standalone LaTeX](normal.tex) · [arXiv source bundle](normal.tar.gz) · [Reproducible checks](code/) · [Verification and contributions](verification.md)

**Status.** Unrefereed manuscript. The general conditional obstruction for [Blanc, Lange, Qiao and Tan's Open Problem 1](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf) is already in [Molei Wang, Theorem 1.1 and Appendix B](https://github.com/Lixiaoyiao/learning-theory-lean/blob/cb1a551860214020d9894b7d89ecf31aeef668ca/papers/09_cost_of_returning_decision_tree.pdf). The [separate proof audit](../prior/) includes the exact SAT specialization. This paper asks how the cost changes with the representation supplied to the learner and the one it must produce.

## Finding every short certificate

A prime certificate is an inclusion-minimal assignment of some input bits that forces one label. We count both labels. For a Boolean function of multilinear degree at most $a$ over the two-element field,

$$
\sum_P(a+2)^{-|P|}\le 1.
$$

There are at most $(a+2)^t$ such certificates of width at most $t$. At $t=a$ the maximum over dimensions lies between $a^a$ and $e^2a^a$. The lower example takes the parity of $a$ conjunctions on disjoint groups of $a$ variables.

* Given the $M$ monomials, a [deterministic algorithm](code/weighted.py) lists both signs in $(a+3)^t\operatorname{poly}(n,M)$ bit operations. Equal patterns must be merged before applying the score threshold.
* Given membership queries and real degree at most $d$, deterministic [Walsh recovery](../quadratic/) first supplies the polynomial with $2^{O(d)}\log(n+2)$ nonadaptive queries.
* In particular a hidden unambiguous DNF of width $w$ can be learned exactly as an ordinary DNF in $2^{O(w\log(w+1))}\operatorname{poly}(n)$ time. The output terms may overlap.

A depth-$d$ decision tree has a different extremum. For $d\ge6$ and $1\le t\le d$, the largest possible number of certificates of width $t$, or through width $t$, is within an absolute factor of $(d-\lceil\log_2 t\rceil)^t$. The [explicit-tree search and census](code/depth.py) test this bound and the exact recurrence for two pin weights.

## One prediction and all predictions

At a fixed input the most possible sufficient reasons, meaning compatible prime certificates, for a depth-$d$ tree are given by $s_1=1$ and $s_{d+1}=s_d(s_d+1)$. This recurrence and a complete tree construction appear in [Audemard et al., proof of Proposition 1](https://www.cril.univ-artois.fr/~marquis/audemard-bellart-bounia-koriche-lagniez-marquis-DKE22.pdf#page=40). They give the maximum at a single input. [Proposition 1 on page 12](https://www.cril.univ-artois.fr/~marquis/audemard-bellart-bounia-koriche-lagniez-marquis-DKE22.pdf#page=12) asks for the lower bound at every input of one tree. For $n=2^d-1$, $d\ge3$, even the mean over uniform inputs is below that proposed minimum. At depth three it is at most four, while the proposed minimum is five. See the [source comparison and Lean statements](verification.md#one-input-versus-all-inputs).

## Learning under the uniform distribution

Set $n=s=2^D$. All lower bounds below allow adaptive membership queries and arbitrary explicit output sizes within the running time. Realizing trees of depth at most $D$ exist on the promise. The targets are balanced. Fix any rational $\delta>0$.

| Task | Time bound under the randomized grid-clique hypothesis |
| --- | --- |
| Given a width-$w$ unambiguous DNF, output a tree, a listed partition into labeled graphs, or a CNF | No $2^{o(w^2)}\operatorname{poly}(n)$ time at error $2^{-\lceil\delta w\rceil}$ |
| Given such a formula for $A$ and an independent selector $z$, output a DNF or CNF for $A\oplus z$ | The same exclusion, even when the output polarity can depend on the run |
| In the selector problem find at most $cD$ pins at a uniform input predicting its label, for fixed $c\ge1$ | The same exclusion for conditional error under uniform completion |
| Return either DNF or CNF for a hidden depth-$h$ tree | No $2^{o(h\log h)}\operatorname{poly}(n)$ time at error $2^{-\lceil\delta\sqrt{h\log h}\rceil}$ |

The first three rows assume $D=o(w^2)$ and $w^2=O(D\log D)$ for a polynomial-time computable width schedule. In addition the learner may receive all three algebraic expansions of the actual target and its full list of prime certificates through width $w$. The supplied descriptions together fit in $n$ bits. In the last row $1\le h\le D$, $D=o(h\log h)$, and $h$ is nondecreasing, polynomial-time computable with $h(D+1)=O(h(D))$. Supplying the three expansions still leaves the lower bound. All clocks must be enforceable. The paper details the variants for biased completion and for [Li's length hypothesis at $C=3/4$](https://hexagonmath.org/pdf/2610.00613v2#page=11).

The upper exponent for the first two tasks is $O(w^2)$ even at zero error. The local upper bound is $O(D\log(w+1))$ in the exponent. The last row gives a matching exponent for DNF output, including when the promise is just a hidden unambiguous DNF. A separate unconditional example forces exponentially many graph parts and overlapping clauses on the same balanced function. That example carries no small-tree promise.

For the original problem the manuscript also gives a finite large-arity reduction. The [independently stated theorem](../barrier/lean/PredicateAcceptance.lean) includes a simultaneous $7/8$ guarantee over the construction and $7/9$ success for two independent adaptive tapes on the same target. No hardness hypothesis is a Lean axiom. The negative answers are conditional. The constructions here use vanishing error.
