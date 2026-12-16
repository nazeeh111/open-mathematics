# From uniform proper learning of decision trees to exact satisfiability

**Related result.** [Molei Wang, Theorem 1.1 and Appendix B](https://github.com/Lixiaoyiao/learning-theory-lean/blob/cb1a551860214020d9894b7d89ecf31aeef668ca/papers/09_cost_of_returning_decision_tree.pdf) gives a conditional barrier for the general learning problem. See the [proof comparison and Lean replay](../prior/).

[Paper](direct-sat.pdf) · [LaTeX](direct-sat.tex) · [arXiv source bundle](direct-sat.tar.gz) · [Verification](verification.md) · [Literature check](literature.md) · [Mixed-depth audit](mixed-depth.md)

**A direct conditional barrier.** A randomized polynomial-time solution to [Blanc, Lange, Qiao and Tan’s Open Problem 1](https://proceedings.mlr.press/v178/open-problem-blanc22a/open-problem-blanc22a.pdf) would find a satisfying assignment to any satisfiable 3-CNF $F$ on $m$ variables in time

$$
2^{O(m/\log m)}\operatorname{poly}(|F|).
$$

The probability of success is at least $2/3$. The search checks every candidate against the input formula. This implication is unconditional.

The negative conclusion uses one conjecture, [Xiaoyu Li’s Hypothesis 2.14](https://hexagonmath.org/pdf/2610.00613v2#page=11) at $C=3/4$. It excludes randomized SAT decision with error at most one third in time $2^{L/(\log L)^{3/4}}$ on every sufficiently large length $L$, counted in literal occurrences. The argument dispenses with the linear-size Label Cover conjecture used in the [previous proof](../barrier/). The classical Exponential Time Hypothesis is unnecessary.

## The exact model

Error is measured on $n$ independent uniform bits. The learner may make arbitrary adaptive membership queries. A satisfiable formula gives one balanced Boolean target computable by an ordinary tree of at most $s=n$ leaves. The requested error is $1/n$. The output can be any explicit decision tree within the time bound. Under the hypothesis the paper excludes even time $n^{\eta(\log\log n)^{1/4}}$ for some constant $\eta>0$.

## How the reduction works

1. [Encode the message](code/erasure.py) by binary linear forms. Every variable can still be recovered by reading a small set of surviving positions after a fixed fraction of erasures. Sample blocks of positions and use one common random table to encode their words as short symbol strings.
2. In [the Set Cover instance](code/local_tests.py), each row selects a symbol at one position in one block. A test specifies allowed symbols and a few clauses. An element is created if no single message meets all those requirements. A row covers an element by violating one of its masks.
3. In most blocks, a small selection of rows leaves only a short list of possible words. Equal columns in the list force equal code bits. [Short paths](code/witness.py) identify most code positions with a few representatives. Erasure recovery writes each SAT variable as a linear form in their values. Clause failures become cubic polynomials. If no representative assignment works, a basis of those polynomials supplies a local contradiction.
4. [The public oracle](code/pointers.py) gives each row a pointer to an element and compares rows in clusters. A known cover permits a small exact tree. Conversely, the fixed bits of a shallow zero leaf can exclude only elements met by the rows they charge. [Scan the learner’s actual tree](code/extraction.py), extract a cover and check the resulting assignments. The oracle can answer every query without knowing a witness.

## What else follows

* A gap tester faces the same conditional lower bound for distinguishing exact $n$-leaf targets from functions more than $256/n$ away from every tree of size at most $n^{c\log\log n}$ for some $c>0$.
* The [signed construction](code/signed.py) supplies the complete Walsh expansion, real multilinear polynomial and binary multilinear polynomial together in $n^{o(1)}$ bits. It permits output partitions into graphs of arbitrary functions of the free coordinates, including affine partitions. An alternative version supplies a short exact DNF.
* [Two rounds of comparisons](code/depth.py) yield the barrier for targets of depth at most $\omega(n)\log n$ for **any** factor tending to infinity. For each fixed integer $t\ge1$, the proof gives depth at most $3t\log n$ with an output allowance of $n^{t/32768}$ parts.
* The paper also treats tests that compute Boolean functions of several parities and proves the sharp constant mean-depth threshold for every fixed nontrivial dyadic bias. At balance this threshold is three.
* Section 9 gives a barrier for some accuracies with $1/\varepsilon=n^{o(1)}$. Corollary 9.4 relates the required accuracy to the assumed SAT rate. The endpoint at rate $1/2$ needs a stronger hypothesis than the main result.
* The [companion paper](../profile/) embeds arbitrary targets into balanced trees that resist approximation simultaneously by XORs on disjoint variable sets. It gives sharp bounds on the best possible resistance and an independent Lean proof of the finite learning transfer.

The constant-error case remains open. In the signed construction, predicting just the tie bit already has vanishing error. There is a further obstacle. With the public incidence information on the satisfiable instances of the reduction, a [greedy algorithm](code/public_cover.py) can cover most reported successes and compile an ordinary tree in polynomial time at fixed error in the padded dimension. An arbitrary membership oracle need not supply these witnesses.

For general nonlinear graph output, the depth tradeoff here bounds the output exponent. The [subsequent paper](../log-depth/) handles all polynomial-size output trees and affine partitions at depth $\log_2 n$. It also supplies a short exact unambiguous DNF and the three expansions together. The [sharp width theorem](../quadratic/) also handles nonlinear graph partitions at this depth. The [counterexample to the published greedy guarantee](mixed-depth.md) is separate from all these reductions.

## Reproduction

Use Python 3.10 or newer from this directory. The mathematical checks use only the standard library.

~~~sh
python3 -B code/mixed_depth.py
python3 -B code/replay.py
python3 -B code/independent.py
python3 -B code/joint_audit.py
python3 -B -m unittest discover -s code -p 'test_*.py' -v
python3 -B code/scales.py
python3 -B code/multiplicity.py
~~~

The [replay](code/replay.py) reconstructs the [checked packet](code/certificates.json). The [separate verifier (by the author)](code/independent.py) imports no construction code. The [verification record](verification.md) details the finite ranges, the Lean 4 commands, the scope of the proofs and the contributions.

The [archive](direct-sat.tar.gz) contains a standalone amsart source with its bibliography. Extract it into a new directory and run pdfLaTeX three times. The [packager](package_preprint.py) compiles two separate extractions (both by the author), checks the logs and compares both PDFs byte for byte. Run <code>python3 -B package_preprint.py</code> with pdfLaTeX on the path. Use <code>--keep PATH</code> for a new directory of build logs.
