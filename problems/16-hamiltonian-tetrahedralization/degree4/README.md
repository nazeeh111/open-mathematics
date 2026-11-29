# A degree-four insertion that forces a change outside both old supporting cells

**Partial result.** There is a nine-vertex example in strict general position where the old tetrahedralization has a Hamiltonian dual path, but no Hamiltonian tetrahedralization after a degree-four insertion preserves all the old tetrahedra outside the two supporting cells. Exactly two of the five old tetrahedra must be discarded at minimum. The table and path below concern this particular old tetrahedralization.

## Coordinates and old path

| Label | x | y | z |
|---|---:|---:|---:|
| a | 0 | 0 | 6 |
| c | 0 | 0 | −6 |
| b | 3 | −6 | 1 |
| p | 6 | −3 | 0 |
| q | 6 | 3 | 1 |
| d | 3 | 6 | −1 |
| h | 3 | −5 | 2 |
| k | 2 | 2 | 4 |
| x | −2 | 3 | 0 |

Use the first eight vertices for the old polytope. Its following tetrahedra, in order, tile it and form a dual Hamiltonian path:

```text
abph   abcp   acpq   acdq   adqk
```

Insert $x$. The visible old facets are exactly $abc,acd$. The neighbors of the new vertex are $a,b,c,d$, and the old supporting cells are $A=abcp$ and $B=acdq$. Freeze the three remaining cells $L=abph$, $M=acpq$ and $R=adqk$. In the normalized volume convention (six times ordinary volume), the hull volume changes from 1113 to 1401.

## Complete list of replacements with the three outside cells fixed

Only seven additional tetrahedra are individually compatible with all three frozen cells:

```text
abcp   abcx   acdq   acdx   acqx   adqx   cdqx
```

Among their 128 subsets, exactly two supply a compatible completion with the correct total volume:

| Completion | Additional tetrahedra |
|---|---|
| 1 | abcp, abcx, acdq, acdx |
| 2 | abcp, abcx, acqx, adqx, cdqx |

In both duals $L$ and $R$ are leaves, so the two endpoints of any Hamiltonian path are fixed. Both $M$ and $abcx$ have degree two, and both have $A$ as a neighbor. The path must therefore use $L A$, $M A$ and $(abcx) A$. Three incident path edges at $A$ are impossible. This excludes all vertex-only retriangulations of the four-cell region while the three outside cells remain fixed, even if the path is allowed to change arbitrarily.

## Exact minimum change and a repair

Freeze all the old cells, or allow just one named cell to be discarded. The complete counts are as follows. The middle column counts individually compatible additional tetrahedra, including the old cell when it is allowed to change.

| Old cell allowed to change | Candidates | Complete tilings | With a spanning path |
|---|---:|---:|---:|
| None | 2 | 1 | 0 |
| abph | 3 | 1 | 0 |
| abcp | 3 | 1 | 0 |
| acpq | 3 | 1 | 0 |
| acdq | 6 | 2 | 0 |
| adqk | 3 | 1 | 0 |

Allowing $M$ and $B$ to change suffices. The following path lists every tetrahedron in a verified tiling of the enlarged hull:

```text
abph   abcp   abcx   acpx   apqx   cpqx   cdqx   adqx   adqk
```

Thus the minimum number of old tetrahedra discarded is two. Among the three originally frozen outside cells only $M$ must be changed in this repair. An alternative eight-cell repair follows from flipping an old interior face. [Interior-face flip argument](peeling.md)

## Verification

Run `python3 verify.py` here, without Python's optimization flags. The script uses integers and the standard library. It verifies all 126 four-point determinants are nonzero, checks extremality and computes supporting facets by plane-side signs. It obtains normalized hull volume by coning the boundary facets from $a$. For each prescribed family of frozen cells it enumerates every one of the 126 tetrahedra, eliminates any incompatible with a frozen cell, then tests all subsets of the survivors for compatibility and volume. Every compatible selection lies inside the hull; full volume forces coverage because a proper closed subset misses a relatively open set of positive volume. Consecutive tetrahedra are adjacent exactly when their labels have three vertices in common.

For the compatibility predicate each five-subset has a unique affine dependence, whose coefficients are its alternating four-point determinants. A pair of tetrahedra conflicts precisely when the positive support lies in one and the negative support in the other. Such a dependence gives intersecting convex hulls of disjoint vertex sets by dividing the positive and negative coefficients by their common total absolute weight on each side. Conversely an intersection outside the shared face gives two barycentric descriptions whose difference is a dependence of these signs after cancellation. Choose a dependence with inclusion-minimal support and the same allowed signs. A second independent null vector on this support would allow a perturbation to a first zero coefficient, keeping the other signs and contradicting minimality. An affine circuit in rank four uses at most five points. General position forces every such circuit here to use exactly five. This proves the finite conflict tests exhaustive. The old and repaired paths are checked by the same tiling predicate, volume test, and direct checks for shared triangles and distinct cells. [General rational enumerator](../obstruction/README.md)

The positive result for two supports with the same fourth vertex gives a different behavior under an explicit geometric hypothesis. [Shared fourth vertex](same-tip.md)


The [low-degree reduction](low-degree.md) gives a sufficient condition through degree five and restrictions on a smallest counterexample. The [angular flip test](peeling.md) gives two eight-cell repairs for the table above. In the [degree-five common-tip case](pentagon.md), all 44 possible local path-contact patterns lift when the common tip projects into the middle visible triangle. The two terminal-triangle positions each leave one exceptional pattern.
