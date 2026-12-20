# A sharp width threshold for uniform proper learning

**Related result.** [Molei Wang, Theorem 1.1 and Appendix B](https://github.com/Lixiaoyiao/learning-theory-lean/blob/cb1a551860214020d9894b7d89ecf31aeef668ca/papers/09_cost_of_returning_decision_tree.pdf) gives a conditional barrier for the general learning problem. See the [proof comparison and Lean replay](../prior/).

[Paper](quadratic.pdf) · [Standalone LaTeX](quadratic.tex) · [arXiv source bundle](quadratic.tar.gz) · [Code](code/) · [Verification, sources and contributions](verification.md)

**The threshold is $\sqrt{\log_2 n}$ for unambiguous DNF width.** An unambiguous DNF has at most one satisfied term at each input. Its width is the largest number of literals in one term. A target need only admit such a formula. The positive result works when the formula is hidden.

| Promise | Result |
| --- | --- |
| Width at most $C\sqrt{\log n}$ for any fixed $C$ | An unconditional deterministic algorithm recovers an exact ordinary tree in polynomial time from nonadaptive membership queries. The polynomial can depend on $C$. |
| Width at most $g(n)\sqrt{\log n}$ for any $g(n)\to\infty$ | Under [Li’s Hypothesis 2.14](https://hexagonmath.org/pdf/2610.00613v2#page=11) at $C=3/4$, no randomized polynomial-time learner achieves uniform error $1/n$ even for balanced targets of depth at most $\log_2 n$. |
| Width $w$ on the schedules of Theorem 1.4 | At error $2^{-w}$ the upper and conditional lower bounds have matching quadratic exponents in $w$. The schedules are $w=A\lceil\sqrt{\log n}\,\lceil\log(\log n+1)\rceil^\gamma\rceil$ for fixed rational $0<\gamma\le1/8$ and a sufficiently large absolute $A$. |

The lower bound allows fully adaptive queries and every explicit output tree within the clock. It even allows a listed partition of the cube into graphs of arbitrary functions, each labeled by a bit and specifying its dependent coordinates. The learner may also receive a disjoint DNF, the full Walsh spectrum, and the real and binary multilinear polynomials together.

## Consequence for the original question

A randomized polynomial-time solution to [Blanc, Lange, Qiao and Tan’s Open Problem 1](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf) implies one-sided search for satisfying assignments of $m$-variable 3-CNF formulas $F$ in

$$
2^{O(m/\log m)}\operatorname{poly}(|F|)
$$

time. The solver checks every returned assignment against $F$. This implication is unconditional. Only the exclusion of such a learner uses the length-based SAT hypothesis. Neither classical ETH nor a Label Cover conjecture is needed.

This construction fixes $n=s$, $\varepsilon=1/n$ and success probability at least $2/3$. The original learner could ignore all extra descriptions and run on the constructed instances. The [direct reduction](../direct/) supplied a public oracle and recovery of assignments from covers. The [first logarithmic-depth proof](../log-depth/) used three rounds and affine restrictions. Here two levels and a bound on the total probability of exceptional inputs suffice, even when the part containing a point has nonlinear dependencies.

## How the learner works

The [deterministic implementation](code/nonadaptive.py) chooses the queries before receiving any labels. Recovering a sparse spectrum and identifying the relevant coordinates use prior techniques. To compile the result, expand it into the binary multilinear polynomial. Choose a maximal monomial and branch on all its variables. Every still-possible term of the hidden formula meets that set. This reduces the width by at least one on every branch. The depth is at most $w(w+1)/2$.

The [adaptive implementation](code/learner.py) needs only binary differences. It also works under bounds $d$ on binary degree and $b$ on the smaller one-sided block sensitivity. It returns a tree of depth at most $db$, exact with probability at least $3/4$. The [Lean statement](../barrier/lean/LearnAcceptance.lean) includes a worst-case query budget for every random tape.

## Where the lower bound comes from

A short certificate at one bucket asks for many cyclic starting positions with few zeros in every prefix. One bucket can tolerate a few arbitrary changes, while ruling out a competing position usually needs few reads. The [cyclic test](code/cyclic.py) counts distinct reads across overlapping intervals. The [two levels](code/levels.py) first eliminate candidates by comparisons using data the tree already knows. The last test can leave at most one owner, so only one full early test remains to be performed.

For general balanced width-$w$ formulas on $\Theta(w^2)$ bits, the paper gives a separate **unconditional** family requiring $2^{\Omega(w^2)}$ labeled graph parts at uniform error $2^{-w}$. The [finite separation in Lean](../barrier/lean/WindowAcceptance.lean) proves the graph bound and the rarity of short zero certificates. In the SAT application a small ordinary tree is guaranteed when the formula is satisfiable. The difficulty there is finding a sufficiently accurate tree.

No lower bound here excludes polynomial time for unrestricted learning at a fixed constant error. The constructed targets are close to one public bit. The paper also gives an unconditional query lower bound at constant error for oracle-only learners, which is compatible with polynomial time.

## Reproduction

Run the following from this directory with Python 3.10 or newer. The tests use the standard library, the adjacent direct reduction, and the signed rankings from the logarithmic-depth paper.

~~~sh
python3 -BO code/test_learning.py
python3 -BO code/test_nonadaptive.py
python3 -BO code/audit.py
python3 -B package_preprint.py
~~~

The three certificate commands compare the results with checked JSON. The final command compiles two separate extractions (both by the author) of the source archive with pdfLaTeX and requires identical clean PDFs. It makes no submission. The [verification record](verification.md) describes the checks, precise scope and prerequisites.
