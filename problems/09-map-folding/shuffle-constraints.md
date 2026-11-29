# Merging arbitrary prescribed strip orders

Fix two valid strip orders with the same middle subsequence. Write $X_{ab}$ when the upper-row cell $a$ lies below the lower-row cell $b$. Comparisons of cells in distinct middle gaps are constants. The remaining comparisons determine a shuffle exactly when they are monotone along both chains: if $a$ precedes $a'$ then $X_{a'b}$ implies $X_{ab}$, and if $b$ precedes $b'$ then $X_{ab}$ implies $X_{ab'}$. It suffices to impose the adjacent implications. For each upper cell, the true comparisons form a suffix of lower cells. Insert that upper cell immediately before the suffix, or after all lower cells for an empty suffix. Upper cells tied at a cut are inserted in their prescribed order. Monotonicity and the constant comparisons give the required shuffle separately in each gap.

Only a same-side pair of upper and lower longitudinal hinges needs an additional test. For directed endpoints $a<a'$ on the upper row and $b<b'$ on the lower row, the two disallowed alternations give clauses

$$
(\neg X_{ab}\lor X_{a'b}\lor\neg X_{a'b'}),\qquad
(X_{ab}\lor\neg X_{ab'}\lor X_{a'b'}).
$$

These clauses and the monotone comparisons characterize all valid merges. A clause retaining three variables after substitution involves four endpoints in a single gap: the three comparisons in either clause connect all four endpoints, and every variable compares cells of one gap. If for each side and gap at most one row has an internal hinge, the resulting formula is 2-CNF and has size $O(n^2)$. The [implementation](strip_merge.py) also tests what happens when ternary clauses are simply dropped.

At six columns, consider the following pair, written bottom to top:

~~~text
upper  1  7  6  8  2  3  9  0 10  4  5 11
lower 13  7  6 12  8 14 15  9 10 11 17 16
~~~

The binary clauses force $1<13$ to avoid crossing $(13,12)$ with $(1,0)$. They then force $14<2$ from $(1,2),(13,14)$, and $2<15$ from $(1,2),(15,16)$. Finally $(3,4),(15,16)$ forces $15<3$, since $4<16$ in every merge. Consequently $14<2<15<3$, a crossing of the internal hinges $(14,15),(2,3)$. Yet the following shuffle satisfies every binary clause and has precisely that crossing.

~~~text
1 13 7 6 12 8 14 2 15 3 9 0 10 4 5 11 17 16
~~~

The associated label string `111101110110101110111011011` is foldable with different strip orders. For this reason this example obstructs the proposed fixed-witness merge rule only. A separate [construction](gap_switches.md) forces unbounded alternation between rows even in one gap of a feasible fixed-witness instance.

A further unrestricted relaxation works with one comparison bit per unordered pair of cells. For two hinges $(a,b),(c,d)$ the XOR of the four mixed comparisons $[a<c],[a<d],[b<c],[b<d]$ is 1 exactly when the endpoints alternate in a total order: each of $c,d$ contributes 1 precisely when it lies between $a,b$. Gaussian elimination can enforce all zero-parity equations simultaneously. Iteratively alternate this step with transitive and four-endpoint propagation, adding any single comparison fixed throughout the affine solution set. Every inference holds in every folding. The [reference computation](affine.py) shows that even this test accepts the known unfoldable six-column propagation fixture. Supplying its actual compatible strip orders does suffice for rejection on that fixture. The two finite checks are reproduced by `python3 strip_merge.py 1 2 3 4` and `python3 affine.py`.
