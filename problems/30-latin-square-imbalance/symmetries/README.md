# Row symmetry and transversal extensions of Latin squares with small imbalance

[Paper](symmetries.pdf) · [LaTeX](symmetries.tex) · [arXiv source archive](symmetries-arxiv.zip) · [Build and test instructions](ancillary.txt) · [Problem and earlier results](../)

**Partial result.** For $N\equiv1\pmod3$, exact attainment means $I=4N(N-1)/9$. We use the position table with one column per symbol. All distances are ordinary distances between integer ranks. The first unresolved order in the unrestricted problem is 88.

* **Theorem 1.1.** Delete one symbol without changing the positions of any others. At equality, a set of rows whose remaining distance matrix has a transitive permutation group has at most four rows. Four occur at order seven. Omitting $s\ge1$ symbols gives the bound $7\cdot2^{2^{s-1}}$.
* **Theorem 1.2.** After one row and one symbol have been removed, suppose edits give transitive distances on the remaining rows. Write $B$ for the most entries changed across any threshold in any one symbol column and $M$ for the largest total absolute change in any one row. If $BM=o(N^2)$, then $I\ge (1/32-o(1))N^3$. The paper also treats fewer matched rows and several missing symbols.
* **Theorem 1.3.** For every eligible $N>1$, extending a group position table of order $N-1$ along a single transversal cannot attain. This includes arbitrary assignments of the original ranks, every transversal and every insertion position, even for nonabelian groups. At $N=88$ all these extensions have $I\ge8800$, compared with the target $10208/3$.

In the third statement the new symbol column receives the ranks removed from the transversal. The position table acquires a new row as well. An arbitrary Latin position table need not arise this way. In particular the theorem gives no exclusion for unrestricted order 88.

## Verification

The [archive instructions](ancillary.txt) give commands from a fresh extraction. To regenerate the archive in the repository, run `python3 -B package.py` here. The source archive has 20 members, including the two earlier Lean modules used by the proofs. Its SHA-256 is `ab0108ba0fc09960d08d7720ad3fb4da862c7ceb73d2eb0803818b8ed0858be4`.

* [Replay](checks/replay.py) checks the sharp example, the median calculation on the grid of size 512 and the group identities on 74,010 ordered pairs of old rows in 35 extensions.
* [Cut bounds](checks/bounds.py) excludes 755 cases with starting orders from 12 to 93. It also evaluates the two order-88 tests in exact rational arithmetic for all 44 insertion positions up to reversal. The smallest final squared margin is $91129804576/628575$, at $b=19$.
* [Small groups](checks/small.cpp) enumerates the remaining cases at starting orders 3, 6, 9 and 12. No choice survives the old-row tests. An independent enumeration reproduced the ten counts of rank assignments passing the shift tests and the zero final counts.
* [Lean 4.19.0](lean/SymmetryCheck.lean) checks the one-symbol upper bound for arbitrary injected row sets in [Orbit](lean/Orbit.lean), the group pair and sum identities in [Shift](lean/Shift.lean), and the order-88 arithmetic in [Arithmetic](lean/Arithmetic.lean) and [Consequence](lean/Consequence.lean). The last implication takes the two scaled estimates as hypotheses. All 44 arithmetic cases are checked by kernel reduction. The 17 dependency reports use at most the standard foundations of Lean. The several-symbol and analytic arguments, the derivation of the two estimates, the finite cut exclusions and the small-group enumeration are outside this formal coverage.

## Prior results and contributions

[Xia, Gomes, Selman and Szeider](https://arxiv.org/html/2603.08322v2) proved the lower bound and attainment through order 52. [Trlstanc](https://github.com/Trlstanc/latin-square-imbalance/tree/feb33ce1b9bba6efacb62debac062a2a5db1e19d) supplied the order-seven permutation used for sharpness and proved a cubic lower bound for end insertion from a perfectly balanced table. The [earlier paper](../imbalance.pdf) bounds the sum of the starting and final imbalances for arbitrary insertion. The present bounds apply to the final imbalance even if the starting imbalance is large.

The equality and regularity criteria are prior work. See [retiredrats](https://github.com/lefttosolve2/open-math-agents/pull/165795) and the [historical credits](../) including ColonistOne. The [references](references.tex) give the mathematical sources. Codex assisted with research, writing, implementation, formalization and independent checks. This preprint has not been peer reviewed.
