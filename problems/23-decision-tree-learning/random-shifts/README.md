# Random shifts of decision trees and the cost of splitting by monomial counts

[Paper](shifts.pdf) · [LaTeX](shifts.tex) · [arXiv source bundle](shifts.tar.gz) · [Verification and contributions](verification.md) · [Lean statements](../barrier/lean/AnchorAcceptance.lean) · [Finite checks](code/)

Which bits should a decision tree read after a random shift of its inputs? The order matters. A learner sees the shift before choosing an index and can systematically replace zeros while leaving ones alone. Independent fair answers can therefore produce a biased completion.

## Two probabilities

For a Boolean tree with at most $s$ leaves, take a uniform bit string $A$ and write $T_A(y)=f(A\oplus y)$. Consider either of two experiments.

* Choose fresh indices using the shift and the past. Give each a fair bit as its value. Ask whether the remaining function ever needs at least $d$ zero pins to certify its value at zero.
* Delete monomials of degree at least $d$ from the multilinear polynomial of $T_A$. Ask whether that changes the value at an independent uniform point.

**Theorem 1.1** determines both worst probabilities up to absolute factors. For $s\ge2d$ their common order is $\min\{1,s(2/3)^d/\sqrt d\}$. The full finite-size expression holds even for $s$ just above $d$. One construction gives the two lower bounds. A single path has a leading constant that depends on the field in the second experiment.

**Proposition 2.1** gives a 27-leaf counterexample to [Bshouty and Haddad-Zaknoon, Lemma 13](https://doi.org/10.4230/LIPIcs.STACS.2022.17). Even five indices chosen before the first answer suffice. The exact lower probability $65780/2^{31}$ exceeds the stated upper bound $55296/2^{31}$. The paper separately checks the placement of the final test in Algorithm 1, with the exact coefficient list supplied. It gives a proof of a modified tester at the same order of size relaxation.

## What the learner returns

**Theorem 1.2** gives a single batch of membership queries, followed by polynomial-time processing. The resulting program evaluates one fixed tree using $O(\log^2(2s/\epsilon))$ input probes and no further target calls. The integer coefficient list can be recovered at a fresh uniform shift after the batch. Validation and a random reduction of the number of variables give a nonadaptive tester whose query count is independent of $n$.

**Theorem 8.1** gives a matching quadratic obstruction for two ways to select a variable by monomial counts. Even on ordinary depth-$D$ inputs some functions leave every leaf of depth below $c D^2$ exactly balanced. This holds for the smallest eligible index in a prescribed order, and for any fixed-factor approximate maximizer. In the latter case the choice can use a different field, Boolean shift or mixture of scores at each node.

The lower bound is specific to these rules. An implicit tree of quadratic depth in $\log s$ can have superpolynomially many leaves. For the original question about polynomial-time **explicit** tree output, see [Wang’s conditional result and the prior-work audit](../prior/).

## Reproduction

From this directory with Python 3.10 or newer and pdfLaTeX installed, run

~~~sh
set -e
for tool in paths tails hunt walk batch tester counts
do
    python3 -BO "code/$tool.py" | cmp - "code/$tool.json"
done
python3 -B package_preprint.py
~~~

The [verification record](verification.md) gives the kernel replay, controls and the limits of each check. The source bundle contains only `shifts.tex` with the bibliography inside. The paper is an unrefereed preprint.
