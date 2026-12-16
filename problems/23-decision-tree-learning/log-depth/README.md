# Uniform proper learning at logarithmic decision tree depth

**Related result.** [Molei Wang, Theorem 1.1 and Appendix B](https://github.com/Lixiaoyiao/learning-theory-lean/blob/cb1a551860214020d9894b7d89ecf31aeef668ca/papers/09_cost_of_returning_decision_tree.pdf) gives a conditional barrier for the general learning problem. See the [proof comparison and Lean replay](../prior/).

[Paper](log-depth.pdf) · [LaTeX](log-depth.tex) · [arXiv source](log-depth.tar.gz) · [Finite checks](code/) · [Lean statement](../barrier/lean/GateAcceptance.lean) · [Proof and verification record](verification.md)

**Conditional hardness at fixed depth.** Even for balanced targets of depth at most $\log_2 n$, a polynomial-time weakly proper learner in [Blanc, Lange, Qiao and Tan’s Open Problem 1](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf) would find a satisfying assignment of any satisfiable $m$-variable 3-CNF $F$ in randomized time

$$
2^{O(m/\log m)}\operatorname{poly}(|F|).
$$

Every returned assignment is checked. This implication is unconditional. The negative answer assumes [Li’s Hypothesis 2.14](https://hexagonmath.org/pdf/2610.00613v2#page=11) at $C=3/4$, with general CNF length measured in literal occurrences. Under that hypothesis the proof excludes time $n^{\eta(\log\log n)^{1/4}}$ for a sufficiently small constant $\eta>0$.

The learner can choose arbitrary adaptive membership queries. Error is measured on independent uniform bits. Here $n$ is a power of two, $s=n$, and the error tolerance may be $1/n$. Any explicit output tree within the clock is allowed. The result extends to a listed partition into affine subspaces with a constant label on each part.

## Information supplied to the learner

All four descriptions below can be supplied **together**. Their total bit length is $n^{o(1)}$.

* An exact DNF with no two terms simultaneously true.
* The full Walsh expansion with dyadic coefficients.
* The real multilinear polynomial.
* The binary multilinear polynomial.

The DNF width and the three degrees are at most $t=O(\sqrt{\log n}\,(\log\log n)^{3/2})$. The proof allows the larger error $2^{-t}$ at the stated choice of $t$. It also gives a gap for testing a supplied unambiguous DNF for the existence of a shallow tree.

## Where the depth saving comes from

The [direct SAT proof](../direct/) gave depth $3b\log n$ with a bound of $n^{b/32768}$ on the number of output parts. Allowing a larger polynomial output required changing the depth constant.

Here a cover first reduces all possible successes to a list of candidate owners. [Three rounds](code/oracle.py) group owners into progressively larger batches. At most one owner in each batch can pass its test. At the last round there is only one batch. An exact tree checks a full primary event only for the last survivor. This gives worst-case depth $k+o(k)$ with $\log_2 n=2k+1$, for every setting of the input bits.

The [batch test](code/batch.py) uses [Chirag Pabbaraju’s signed sets and pointer to a certificate slot](https://arxiv.org/pdf/2608.02533v2#page=13). A deterministic weighted rule chooses the permutations. Under a uniform input, signal blocks simulate the zeroes used in the certificate argument. For affine outputs, [refinement](code/affine.py) exposes only prefixes of fully determined blocks. It may have to do this more than once. The rank can at most double.

## Further consequences and limits

The paper treats sublogarithmic depth, targets using almost every variable and targets using only $(\log n)^{1+\delta}$ variables for any fixed $\delta>0$. For the [disjoint XOR construction](../profile/) at cubic powers of two, the simultaneous approximation guarantee now coexists with realizing depth exactly $\log_2 n$ and three exact expansions of that degree. The different promises and input lengths are specified separately in the corollaries.

This paper’s argument uses closure under affine restriction. The later [width theorem](../quadratic/) handles arbitrary nonlinear graph partitions at the same depth. It uses two levels, permits a small number of rivals in the first level and subtracts one exceptional set on the entire uniform cube. The earlier [graph result](../direct/direct-sat.pdf) has a different depth guarantee. Constant-error learning remains open. In the present construction, the probability of any successful signal tends to zero, so a constant on the first branch and the known threshold on the second already give vanishing error.

## Reproduction

From this directory run the following with Python 3.10 or newer. The certificate programs use only the standard library and the adjacent [direct reduction code](../direct/code/). Optimized Python leaves the checks active.

~~~sh
python3 -BO code/check.py
python3 -BO code/variations.py
python3 -B package_preprint.py
~~~

The two checkers compare new calculations with [checks.json](code/checks.json) and [variations.json](code/variations.json) byte for byte. The optional paper build needs pdfLaTeX, amsart, amssymb, hyperref and microtype. It compiles two separate extractions (both by the author) of the standalone LaTeX source, checks the logs and requires identical PDFs. The [verification record](verification.md) separates the paper theorems, kernel checks, finite examples, prior work and contributions.
