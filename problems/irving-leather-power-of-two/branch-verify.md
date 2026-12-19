# Branching on initial swaps

The [paper](branching/paper.pdf) gives the bound $M(n)<(103/40)^n$ for complete strict preferences and $n\ge1$. It also gives $195\,472\le M(16)\le775\,491$. The upper bound at sixteen uses a separate certificate. [Atashbar, version 1.3](https://github.com/tatashbar/cost-of-a-missing-stable-pair/tree/09cdbffff201fe9959c7af30f0f8e4e099321213) reports the stronger bound 476,139 by a different method. It does not assume full layers or saturation. Neither estimate settles the conjectured maxima at all powers of two.

[Atashbar, version 1.7](https://github.com/tatashbar/cost-of-a-missing-stable-pair/tree/fd49202220486f0ab53c4bd7c5f66478db7ed565) has since combined this branching method with further estimates, reporting $M(n)<2.475842407^n$ and a separate bound of 445,299 at sixteen. The original bound and all the verification commands below remain valid.

## Exact replay

Run in this directory with Python 3.10 or later and a C++17 compiler. The paper contains all numerical inputs, ranges and reductions to finite comparisons.

~~~sh
set -eu
python3 branch-check.py > branch-result.local
diff -u branch-result.txt branch-result.local
c++ -std=c++17 -O3 -Wall -Wextra -pedantic branch-histories.cpp -o branch-histories.local
./branch-histories.local > branch-histories.local.txt
diff -u branch-histories.txt branch-histories.local.txt
~~~

[branch-weights.txt](branch-weights.txt) gives 38 rows of $h,g,b,\rho_i$ in trillionths and an integer threshold $k_i$. The final line is $C$ in trillionths. In [branch-sixteen.txt](branch-sixteen.txt), each row gives $h_i,g_i,b_i$ followed by the increments $r_{ij}$ for $j=5,\ldots,16$ in trillionths. This second file includes the zero entries suppressed in the typeset table.

The sequence search used linear programming with successive tangents to the convex function $L$. [The checker](branch-check.py) works directly from the resulting integers. Its rational comparisons include the graph constants, the two types of support reserve, the comparisons for parents and singleton groups, and the hypotheses of the analytic estimates past the cutoffs. It uses a degree-64 Taylor lower bound rounded down at each Horner step for positive arguments and a degree-19 Taylor lower bound for negative arguments. The sign of the Taylor remainder is used in each case. The [results](branch-result.txt) distinguish the separate finite certificate from the weaker direct specialization of the infinite sequence.

## Comparing with strict rankings

[branch-histories.cpp](branch-histories.cpp) enumerates exchange histories through five couples. It starts at the identity, lists each directed cycle with the least index first and rejects any return to an earlier partner. At each node the remaining group of simultaneous relabelings fixes every earlier cycle as a cyclic order. The program takes the least next cycle in each orbit under that group, then retains just the elements fixing the chosen cycle. This is complete by induction on the word length. Orbit sizes recover the labeled counts, including the empty history.

For each representative it tests the support and visibility inequalities in both time directions and checks the assignments at support four. It also constructs strict rankings for both sides. Each man ranks visited partners in chronological order, each woman in reverse order. All unvisited partners follow in index order. The program tries every bijection and tests every possible blocking pair until a blocker is found or all tests pass. It checks that this count equals the ideal count and that reversing the history preserves that count.

The [output](branch-histories.txt) at size five gives 58,464 representatives for 7,011,835 labeled words. It checks 7,015,680 assignments on the representative profiles. A run with undefined-behavior sanitization also passed. These examples test the interpretation of the proof. The theorem for arbitrary orders does not use the enumeration.

## Lean 4

Install the versions specified in the [Lean index](lean/README.md). Run in this directory.

~~~sh
set -eu
cd lean
lake env lean -j1 -s 65536 -DwarningAsError=true NeighborBranch.lean
lake env lean -j1 -s 65536 -DwarningAsError=true Meeting.lean
lean +leanprover/lean4:v4.33.1 -j1 -s 65536 -DwarningAsError=true Marked/BranchTable.lean
lean +leanprover/lean4:v4.33.1 -j1 -s 65536 -DwarningAsError=true Marked/BranchSixteen.lean
~~~

[NeighborBranch.lean](lean/NeighborBranch.lean) under Lean and mathlib 4.19.0 proves the product inequalities from the two- and three-vertex branch inequalities, the symmetrization at fixed product, the quadratic used for the single-parent payment and the sum of the vertex charges. The axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. [Meeting.lean](lean/Meeting.lean) from the [previous paper](delay-verify.md) covers the original meeting inequality for permutation sequences.

[BranchTable.lean](lean/Marked/BranchTable.lean) and [BranchSixteen.lean](lean/Marked/BranchSixteen.lean) use Lean 4.33.1 and Std. The kernel checks the finite tables for the infinite and finite estimates respectively, including the integer comparisons for the final bounds. The graph tests are in the second file. For positive exponentials the Lean tests round down at a scale of $10^{18}$, first dividing the argument by 256, then using degree eight and squaring eight times. The common denominator in the first file is a multiple of every required tail denominator. Divisibility of the entries is checked directly. Where a nonnegative input to a logarithmic test is rounded down, this only strengthens the comparison. All printed axiom lists are empty or contain only `propext`.

The formal proofs have no admissions, problem-specific axioms or native decision procedure. The structural link arguments, realization of the branching costs, analytic tail and Taylor estimates and final induction remain written proofs. There is no end-to-end Lean verification of the numerical theorem.

## Review and credit

Two independent Codex reviews used separately frozen inputs and fresh contexts. The structural review found that the strict inequality for the first omitted swap requires a nonempty list. The text now imposes this condition. All uses already involved nonempty lists. The review tested all five-couple histories up to simultaneous relabeling and 9,021 ordered-list loss tests on larger samples. The second review read the typeset source, reconstructed the tables before consulting the checker, and independently obtained the same 3,588 support tests and two sets of 4,884 logarithmic tests, as well as 117, 196 and 91 comparisons for the finite table. It checked the tail, the 9,555 finite sorting inequalities and the application to histories. These are project reviews. External peer review remains outstanding.

Nazeeh Abdul-Hadi chose the problem, directed the unrestricted investigation and its continuation beyond order eight, and specified the audit, formalization and publication requirements. OpenAI Codex developed the branching and support arguments, searched for the weights, wrote the verification code and Lean files and drafted the paper. The degree method is due to [Ghorbani and Mnich](https://arxiv.org/abs/2611.06494). The argument builds on the project's [meeting-time bound](delay/paper.pdf). The lower-bound family and rotation representation are due to [Irving and Leather](https://doi.org/10.1137/0215048).

The December 17 search checked [Kawarabayashi, Wada and Yoneda](https://arxiv.org/abs/2611.06604), Ghorbani and Mnich, [the formal question](https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/Paper/IrvingLeatherStableMatchings.lean), [the public lower-bound proof](https://github.com/lefttosolve2/open-math-agents/pull/19547), [the open upper-bound step](https://lefttosolve.com/p/IrvingLeather.irving_leather_pow_two.R2.H2), [the public discussion](https://qedmarket.com/problems/1135?comment=9f94604f-d540-4e27-8be6-08b311ee1313) and searches by recurrence and count. The comment asserting verification through $k=4$ supplies no unrestricted proof at sixteen. A wider search located the earlier exact proof at eight by Johnson and the parallel bound $2.586559^n$ of Atashbar, who uses charges for early arrivals. See the [prior-work audit](prior-work.md). I found no solution of the full conjecture.
