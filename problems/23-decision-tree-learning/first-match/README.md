# First matches in decision lists and the limits of decoding from a tree path

[Paper](matches.pdf) · [LaTeX](matches.tex) · [arXiv source bundle](matches.tar.gz) · [Verification and contributions](verification.md) · [Linux replay](https://github.com/nazeeh111/open-mathematics/actions/runs/50605253325/job/156149019556)

A decision list stops at the first rule that matches the input. If we can keep only $t$ stopping indices, which list makes it hardest to preserve the original match on a uniform input?

**Theorem 1.1 gives one answer for every budget.** Scan until the $d$-th one. Report the positions of those $d$ ones, or all the ones if fewer occur. This list spreads the first matches most evenly among all lists whose tests are conjunctions of at most $d$ positive or negative literals. Individual output labels can coincide. Preserving an index and predicting a Boolean label are separate tasks.

For instance, with four bits and width two the ordered cell sizes are $4,2,2,1,1,1,1,1,1,1,1$. Every such list can keep at least eight of the sixteen points with its three most common indices. No larger guarantee holds even with full knowledge of the list.

## What the paper proves

* **Exact concentration.** The sum of the $t$ largest cell counts is always at least that of the scan. The same bound holds for tests of whether a polynomial of degree at most $d$ is nonzero, over **one common field** of any characteristic. A signed matrix construction handles the general case.
* **Completing faces.** If a face of codimension $d$ can be filled when at most $m$ vertices are missing, Corollary 2.4 determines the minimum number of starting vertices for every $m$.
* **Compression.** Section 4 gives the exact first-match budget, the exponential rate for Boolean labels, and a binomial bound on the expected uncovered mass when each fresh input can return just one certificate.
* **Decoding from a path.** Sections 5 and 6 bound how much an assignment can be compressed in reductions with common test coordinates and candidates chosen before the original constraints are checked. For $q$ variables over $[Q]$, $Q\ge q$, the order $q\log Q/\log q$ is optimal in the stated range. Theorem 5.1 also allows small errors on the pins of assignments satisfying each constraint.

## How this relates to the original question

[Molei Wang](https://github.com/Lixiaoyiao/learning-theory-lean/blob/cb1a551860214020d9894b7d89ecf31aeef668ca/papers/09_cost_of_returning_decision_tree.pdf) gives the conditional uniform-query barrier in Theorem 1.1 and Appendix B. His Appendix U.2 already proves the sharp fractional-moment inequality and gives the asymptotic example. The new finite inequalities compare the sums at **every cutoff**, including intermediate integer caps. This is a result about first matches and the scope of a decoding method. Other reductions may use several paths or let the original constraints change the candidate generator. The fixed-error question under exact randomized grid-clique hardness remains open here.

[Return to problem 23](../) · [Prior-work audit](../prior/) · [Lean theorem statements](../barrier/lean/FirstAcceptance.lean)
