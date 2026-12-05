# Two disjoint punctures without a common direct flip apex

There is a simplicial convex 3-polytope with two vertex-disjoint triangular facets F,G for which each omitted facet has three distinct opposite tips offering a legal flip, yet no vertex can serve as a simultaneous direct flip apex. Even if the cone apex belongs to one of the facets and thereby makes its cell disappear, it cannot absorb the other facet by a direct flip. A 14-vertex extension has a cone whose remaining cells form a single Hamiltonian path after both punctures, with all six candidate flips strictly blocked. Both examples have explicit general-position realizations.

## Opposite facets of a 12-vertex hull

Take vertices 0,…,5 to be

```text
(0,0,101)  (1,0,101)  (0,1,101)  (5,-3,100)  (-1,5,100)  (-3,-1,100)
```

For 0≤i<6 use the negative of vertex i for vertex i+6. Put F={0,1,2} and G={6,7,8}. The top facets are 012,013,025,035,124,134,245. Their negatives give the bottom facets. The six lateral facets are {3,4,11}, {3,5,10}, {3,10,11}, {4,5,9}, {4,9,11}, {5,9,10}. Each is strictly supporting, as checked by determinants against every other point. These 20 triangles contain every vertex and attain the planar upper bound.

For a side ab of F write c for the remaining corner and d for the opposite tip of the neighboring facet abd. For a prospective apex q outside F with q≠d, the owner cells qabc and qabd share the triangle qab. Their replacement by three tetrahedra about cd is strict exactly when cd meets the open triangle qab. The tips c,d lie on opposite sides of the seam plane, since the two positive-volume cone cells share that internal face. The crossing is strictly inside its boundary precisely when the three determinants on (c,d,q,a), (c,d,a,b), (c,d,b,q) have the same strict sign. Apply the same test to G. When q=d the neighboring facet is incident to the cone apex and provides no cell to flip.

| Puncture | All apices at which a direct flip exists | Opposite corner of its unique flippable side, in the same order |
| --- | --- | --- |
| F | 3, 4, 5 | 1, 2, 0 |
| G | 9, 10, 11 | 7, 8, 6 |

Every failed test at a genuine pair of cells has both a positive and a negative determinant. The table covers every candidate, including apices other than the three adjacent tips. Its disjoint sets prove the geometric obstruction. The full boundary with F and G removed admits a spanning triangle path. In this 12-vertex hull, for apices outside both holes the additional removal of the apex star destroys that path property, regardless of the triangle order.

## A 19-cell path before absorption

Scale all twelve coordinates by 900 and add vertices 12=(2101,901,30001) and 13=(1301,2101,10001). These operations stack on {3,4,11}, then on {4,11,12}. The neighboring facets of F and G persist. The two additional vertices give strictly mixed signs on every candidate side of both F and G, so the complete flip table stays the same.

At the new apex 13, the 19 cone tetrahedra left after deleting its cells on F and G admit a spanning face-adjacent path. The checker constructs it and verifies every step. Thus the 14-vertex obstruction applies even when such a punctured cone path is supplied. Either hull already admits a Hamiltonian unpunctured cone at vertex 0. Changes to the chosen holes, flips of other cells, and sequences that first alter the proposed host cells can have different outcomes.

For each of the two examples separately the checker gives a general-position realization. Replace each vertex pᵢ by

> 10⁸ pᵢ + (i+1,(i+1)²,(i+1)³).

It verifies nonzero determinants for every four-point subset, the same strict supporting facets, the identical table of legal flips and the strict mixed signs for all other actual pairs. Run `python3 descent/common-tip-obstruction.py` from the problem folder. [Integer certificates and path search](common-tip-obstruction.py)

## Number of common opposite tips

A complementary positive case follows from the [two-tip comparison](facet-neighbor-flips.md). Suppose two vertex-disjoint punctures share the same three distinct opposite tips, in general position, and each of those three cones supplies a spanning path after both holes are deleted. For each puncture at most one of the three tips has no strictly flippable side, so at least one tip has a legal side at both holes. The two selected neighboring host triangles must be distinct: one triangle cannot contain a whole side of each of two vertex-disjoint triangular facets. The two strict replacements then restore a spanning path.

Three pairwise vertex-disjoint punctures cannot share three distinct opposite tips. Each of the three tips is outside every puncture and has a true edge to each. Contract each triangular puncture to a vertex in the planar primal graph. After deleting surplus edges, the three contracted vertices and the three tips give a K₃,₃ minor, impossible in a planar graph. This bound concerns the common *opposite tips*. More distant vertices can still offer legal flips, as the determinant test applies at every prospective apex.

Nazeeh Abdul-Hadi specified the universal vertex-only question and required any counterexample to exclude every tetrahedralization. OpenAI Codex constructed the two local obstructions, checked their strict and general-position realizations, and derived the common-tip bound. These conclusions are outside Lean and leave the universal problem open.
