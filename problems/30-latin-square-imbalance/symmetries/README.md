# Row symmetry and transversal extensions of Latin squares with small imbalance

**Nazeeh Abdul-Hadi · December 2026 · Unrefereed preprint**

[Paper, 18 pages](symmetries.pdf) · [LaTeX](symmetries.tex) · [Source archive with certificates](symmetries-arxiv.zip) · [Build and replay](ancillary.txt) · [Earlier papers and credit](../)

**Open problem, investigation paused.** When $N=3k+1$, the target is $I=4N(N-1)/9$. This is equivalent to having every distance between distinct rows in $\{3k(k+1),3k(k+1)+2\}$. Every row then has exactly $k$ partners at the larger distance. At $N=1$ the test is empty and $I=0$. The certificates cover every eligible order through 85 and also 97. **Order 88 is the first gap.**

## What the paper proves

The position table has one column per symbol. All distances use the ordinary absolute difference of positions, even when a permutation is indexed cyclically.

* **Theorem 1.1.** Delete one symbol without changing the other positions. At equality, any set of rows whose remaining distance matrix has a transitive permutation group has size at most four. Four occur at order seven. Omitting $s\ge1$ symbols gives a bound of $7\cdot2^{2^{s-1}}$.
* **Theorem 1.2.** Omit one row and one symbol, then edit the remaining array to give transitive row distances. Let $B$ be the largest number of entries moved across any one threshold in any one symbol column, and $M$ the largest total absolute change in any row. If $BM=o(N^2)$, then $I\ge (1/32-o(1))N^3$. The paper also treats fewer matched rows and several omitted symbols.
* **Theorem 1.3.** Extending any group position table along a single transversal fails to attain at every eligible order above one. This allows every original ordering of the ranks, transversal and insertion position, even for nonabelian groups. At order 88 these extensions satisfy $I\ge8800$, against the target $10208/3$. An arbitrary Latin square need not have this representation.
* **Proposition 6.2.** Each of four order-109 examples has just four failing shifts. No Latin position table obtained by changing each entry by at most one attains, even allowing noncyclic changes. This leaves both larger changes and other starting squares untreated.

An unrestricted answer still requires a construction for every eligible order, or a proof excluding all Latin squares at one such order. The approximation estimates discussed in Section 1.4 use separate constructions. The results proved here need no hypothesis about zeros of $L$-functions.

## Verification

Follow the [reproduction instructions](ancillary.txt) from a fresh extraction. From this directory in the repository, `python3 -B package.py` regenerates the 33-member archive. The PDF was compiled with three passes from the archive and each page was inspected.

| Test | Result |
| --- | --- |
| [Construct the Latin squares and check ordinary distances](checks/tables.py) | 30 positive certificates, 39,978 unordered row pairs. Independent cut calculations agree. |
| [Order-109 rank lists and integer proofs](checks/near109/) | 170, 202, 268 and 307 leaves. Every weighted contradiction and both branches at each split were checked. |
| [Sharpness, median and shift identities](checks/replay.py) | Order-seven quartet, 512-point grid and 74,010 ordered old-row pairs in 35 extensions. |
| [Cut bounds](checks/bounds.py) | 755 cases excluded for starting orders 12 to 93. The order-88 estimate covers all 44 insertions up to reflection. The smallest final squared margin is $91129804576/628575$ at $b=19$. |
| [Small groups](checks/small.cpp) | 199,988,164 normalized rank orders across ten models. 252,836 passed the shift test and zero full assignments survived. |

An independent automated review generated the small groups as permutation groups and reproduced all ten counts. A second review reconstructed the order-109 coefficients by direct differences, checked all 947 leaves and independently verified the 30 positive examples. These are internal checks. External peer review is outstanding.

### Lean 4 scope

The [consumer](lean/SymmetryCheck.lean) uses Lean 4.19.0 and pinned mathlib. Its 22 dependency reports use at most `propext`, `Classical.choice` and `Quot.sound`. There are no admissions or new axioms.

- The earlier [equality proof](../lean/Equality.lean) and [cyclic certificates](../lean/Witnesses.lean) cover the equality and degree criteria and Proposition 6.1.
- [Orbit](lean/Orbit.lean) covers the one-symbol upper bound for any injected set of rows in a Latin square. [Shift](lean/Shift.lean) covers the group pair and sum identities.
- [Arithmetic](lean/Arithmetic.lean) checks the 44 cases by kernel reduction. [Consequence](lean/Consequence.lean) and [Excess](lean/Excess.lean) connect the arithmetic to the actual imbalance, **assuming the two scaled estimates** in Section 5.
- The general analytic bounds, multiple omissions, derivations of the two estimates, finite cut exclusions, small-group enumeration and order-109 repair test remain outside Lean.

### Credit and provenance

[Xia, Gomes, Selman and Szeider](https://arxiv.org/html/2603.08322v2#S4) proved the lower bound and gave examples from 4 through 52. [Trlstanc and contributors](https://github.com/Trlstanc/latin-square-imbalance/tree/feb33ce1b9bba6efacb62debac062a2a5db1e19d) supplied the permutations through 79 and a cubic bound for end insertion from a perfectly balanced table. [retiredrats](https://github.com/lefttosolve2/open-math-agents/pull/165795) supplied order 85 and the quarter-turn construction used at 97 and in the four order-109 searches. ColonistOne and retiredrats are credited for prior work on the equality criterion. The [earlier paper](../imbalance.pdf) gives the certificates at 82 and 97 and bounds the sum of the initial and final imbalances for arbitrary insertion. Here the lower bounds apply to the final imbalance even when the initial imbalance is large.

See the [bibliography](references.tex), [detailed credits](../#prior-work-and-credit) and [first version of this paper](https://github.com/nazeeh111/open-mathematics/tree/9a4a575992cca5c748178b1e67f1efcbb9a9b726/problems/30-latin-square-imbalance/symmetries). Codex assisted with the mathematics, writing, implementation, formalization and internal reviews.

### File integrity

| File | SHA-256 |
| --- | --- |
| `symmetries-arxiv.zip` | `b9f4ff2bd0f36415c83b1349295c9d809e616c24cf35f8947804015677f4362c` |
| `symmetries.pdf` | `8168c20e74706e6633f4c01e8a04a4ee5ad0c5e3dbbac236bcb1aefbbd7628a8` |
