# A midpoint column cut can force linearly many runs in every fold

Cut the grid just after a designated column. Color each cell by whether its column is on the left or the right of the cut. A **run** is a maximal consecutive block of one color in the bottom-to-top layer order.

**Theorem.** For arbitrarily large $n$, there are foldable, fully mountain–valley labeled $3\times n$ grids with a designated column cut at which every valid layer order has $\Omega(n)$ runs. In the family below the cut depends only on $n$. Among its $2^m$ foldable diagonal inputs of width $n=4m+4$, all but a $2^{-\Omega(m)}$ fraction have this property with the same absolute linear lower bound. One horizontal seam is uniform throughout this family.

The labels alone are the input. The minimum here ranges over *all* valid folds. The upper bound of $3n$ runs makes the worst-case growth linear. This precludes algorithms that require a sublinear run bound at every column cut. The uniform-seam family itself has polynomial-time recognition by reduction to two rows. [Static folding model](https://erikdemaine.org/theses/tmorgan.pdf) · [Uniform-seam reduction](hardness.md#adding-an-outer-row-preserves-the-answer)

## A short description of a gluing

Take any full order formed by interleaving two locally valid submap orders. A hinge internal to a submap is *private*. The three hinges between submaps are the *joining* hinges. Use the four original folded sides as page names in both submaps, retaining the global column parity. Hinges on a given page form a matching. Crossing on a page means strict alternation of layer endpoints.

Suppose the order has $k$ runs. Split its runs so each of the six joining-hinge endpoints occupies its own singleton block. Each isolation adds at most two blocks, giving $q\le k+12$ ordered nonempty blocks. Record the following data.

1. For each block, record its submap and, for a marked singleton, its seam endpoint's row. The submap and row together identify the endpoint.
2. For each submap and page, record a simple graph on its ordered blocks. A private hinge with endpoints in distinct blocks contributes the unordered pair of their block indices. Discard duplicates and same-block pairs.

The number of possible records for at most $k$ runs is at most $2^{C(k+1)}$ for an absolute constant $C$, independently of grid length. Here is an encoding that avoids a logarithmic factor per edge. A graph on $s$ blocks recorded for one submap and page has no two edges with four strictly alternating indices. Such a pair would already have crossed in the locally valid order. Place the vertices in order around a circle and draw the straight chords. They form a simple outerplanar graph with at most $2s-3$ edges for $s\ge2$, by triangulating the polygon (the bound at $s=2$ is one). Encode the edges as parentheses, with a delimiter for each vertex. At a vertex close all arriving edges before opening departing ones. Close later starts first and open later ends first. Stack matching then recovers every pair: edges with four different endpoints nest or are disjoint, and the ordering conventions resolve shared endpoints. The string has $O(s)$ symbols from a fixed alphabet. Eight such strings, the block labels and delimiters give the claimed count.

## Why the record suffices

Two private hinges of the same submap are already checked in its local order, which gluing preserves. For a pair of private hinges from opposite submaps, their endpoint blocks lie on opposite sides. If both hinges span distinct blocks, strict alternation is determined by their four distinct block indices. If either hinge lies in a single block, it cannot alternate with the other. Thus dropping duplicates and same-block pairs loses no mixed crossing.

For a joining hinge and a same-page private hinge, neither marked endpoint can also be an endpoint of that private hinge, since the page is a matching. The marked blocks are singletons. A private hinge contained in one block cannot cross the joining hinge, and otherwise the four distinct block indices again decide crossing. Pairs of joining hinges have four different marked blocks. Each joining hinge's direction is determined by its two marked positions. All private directions are checked locally.

Consequently two full witnesses for the same dimensions and cut with the same record can exchange right submaps. Use the left blocks of the first witness and the right blocks of the second in the recorded block sequence, preserving each block internally. This uses every cell exactly once. The private tests still pass, and all mixed crossing tests have the same answers. The three joining directions still pass if their labels come from the second input, because its marked positions are the same. Block lengths may differ between the two witnesses.

## Applying the equality family

Use the [equality construction and its proof](streaming.md#encoding-equality-and-set-disjointness). For $x,y\in\{N,S\}^m$, take Justin word $x\,E\,\operatorname{rev}(y)\,W\,N^{2m+1}$ and pad the resulting two-row map by one row. Its $4m+4$ columns fold exactly when $x=y$. In column-record order, cut after the initial column and the $m$ letters of $x$. The prefix labels depend only on $x$, and the suffix, including the three joining labels, depends only on $y$. Indeed all $N,S$ prefix steps preserve the seam label. The initial seam and cut parity are fixed for each $m$. [Label encoder](equality_stream.py)

For every diagonal input $(x,x)$ admitting a fold with at most $k$ runs, choose one such witness and its record. If two distinct strings $x,y$ produced the same record, exchanging the right blocks would give a valid witness for $(x,y)$, contradicting the equality criterion. Thus at most $2^{C(k+1)}$ of the $2^m$ diagonal inputs admit *any* such fold. Taking $k=\lfloor m/(4C)\rfloor$ gives an exceptional fraction at most $2^{-m/2}$ for all sufficiently large $m$. Every remaining diagonal input is foldable and all its witnesses exceed that run bound.

The count proves existence and density within the specified family. It gives no hardness classification for unrestricted recognition and does not establish the same bound at every cut of a single input.

## Forcing the obstruction at the midpoint

The cut can be exactly the physical midpoint. Before adding the uniform third row, extend each two-row equality instance by $2m+2$ columns on the left. For each extension, apply the [boundary padding lemma](hardness.md#adding-an-outer-row-preserves-the-answer) after rotating the grid so its left boundary is the row to be copied. Each addition preserves feasibility and retains all old labels. Now append the third row using the original uniform-seam construction. On the original columns its labels agree with the previous three-row equality instance, since the rule copies the bottom row's complementary along-row labels and uses mountains all along the seam.

The padded width is $N=6m+6$. The former cut is after $3m+3=N/2$ columns. Delete the left padding from any valid three-row order. The remaining order passes the original internal hinge tests and has the same left/right colors there. Taking a subsequence cannot increase the number of runs. Consequently every midpoint stack for each hard diagonal input still has $\Omega(N)$ runs. The padding establishes a lower bound for witnesses even when a proposed divide-and-conquer algorithm always bisects the input exactly.

Moving a column cut by one changes the colors of just three cells. Each recoloring changes the number of adjacent unequal colors by at most two. Thus for each of these instances, every cut within a sufficiently small constant times $N$ of the midpoint also needs linearly many runs in every valid stack.

## Reproducibility and verification scope

Run `python3 run_gluing.py` to compare the description-based crossing and direction checks with a direct four-page stack check on every shuffle of two locally valid orders for the two- and three-column grids. At width two the sole cut has 60 valid and 660 invalid shuffles. At width three each cut has 1,368 valid and 28,872 invalid shuffles. The command `python3 run_gluing.py 4 --cut 1 --max-runs 2` checks another 361,152 shuffles with up to two runs per half, exercising private/private, private/joining and joining/joining crossings. [Checker](run_gluing.py)

Run `python3 equality_stream.py --midpoint NS SN` for an 18-column midpoint example. With CaDiCaL available, `python3 equality_stream.py --midpoint --check /path/to/cadical --max-length 2` checks the midpoint construction against the direct layer-order SAT encoding on all pairs through two symbols. These finite tests check the implementation. The counting argument gives the asymptotic conclusion.

Lean 4.19 verifies the alternation lemmas for monotone run indices and the abstract injection from diagonal inputs into compatible witness descriptions under a sound gluing rule. The construction and size bound for the records, sound gluing on the grid, the equality construction, and the asymptotic run lower bound are proved in the written arguments. [Lean lemmas](lean/RunGluing.lean)
