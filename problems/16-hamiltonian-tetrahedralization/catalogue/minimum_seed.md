# The unique minimum mesh on record 132

In every convex realization of the 23-vertex seed, the only tetrahedralization with seven interior edges is the 27-cell cone from vertex 7. Its dual admits no Hamiltonian path. No tetrahedralization uses fewer edges by the [six-edge exclusion](five-budget.md). Labels refer to record 132 (one-based) in McKay's order-42 catalogue, with zero-based vertex and facet labels from the [seed checker](seven_edges.py).

The hull has 63 edges among its 23 vertices. Exactly one seven-element set of missing edges completes every boundary triangle to a four-clique.

```
(0,7) (2,7) (5,7) (7,10) (7,19) (7,20) (7,22)
```

The augmented graph has exactly 27 four-cliques, all containing 7. These are precisely the cones over the 27 boundary facets missing the apex. Each such facet must occur in some cell, hence its unique four-clique is forced. Coning realizes the entire list in every convex realization.

In the cone dual, delete nodes 12 and 23, numbering each cell by its base facet. The four connected components have node sets

```
0 1 2 3 4 6 7 8 9 14 15
18
19 24
27 30 31 32 35 36 37 38 39 40 41
```

Deleting two nodes from a spanning path leaves at most three nonempty components. This proves the obstruction for the unique minimum mesh.

## The next cell count

| Interior-edge budget (exact) | Distinct sets covering all facets | Sets supporting a binary filling | Fillings counted per set | Distinct fillings using exactly the selected edges and required cell count | With Hamiltonian cell path |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 7 | 1 | 1 | 1 | 1 | 0 |
| 8 | 254 | 254 | 287 | 104 | 4 |

Every geometric mesh on eight interior edges is among the 104 candidates. The four with spanning paths have simple descriptions relative to the minimum cone. Two exchange the two cells incident to $(7,10,12)$ or $(7,8,10)$ for three cells around the opposite diagonal. The other two replace the five cells at edge $(7,10)$ with six tetrahedra formed by coning a fan of the rim pentagon $(4,8,12,15,13)$ from both 7 and 10. The fan center is 4 or 15. The checker prints the changed cells and a spanning path for all four. The binary calculation concerns candidate cell sets. Its constraints alone certify neither positive volume nor a geometric mesh. The [pentagonal repair](seed-repair.md) realizes a Hamiltonian 28-cell mesh in every realization and makes 28 the exact optimum.

## Exhaustive calculation

A candidate tetrahedron extending a boundary facet needs the missing spokes from its apex to that facet. Starting with no selected edges, branch on an uncovered facet and try every apex that fits the remaining budget. Every completed cover contains all spokes of at least one such option. At the first fully covered state, enumerate *all* combinations of further edges taking the total to the exact target. This last step includes covers containing a smaller feasible cover. Repeated selected-edge sets can be memoized because uncovered facets and feasible apex choices depend only on the selected set.

The implementation keeps four bit sets for the (facet, apex) choices still missing zero, one, two or three spokes. Adding a spoke moves precisely the affected choices down one level. These levels index the deterministic exhaustive search and have no implication for geometric realizability.

For each completed cover, enumerate every four-clique $T$ of the augmented graph. Form its column of four incident triangles over $\mathbb F_2$. In any geometric mesh the boundary of its tetrahedron chain is the sum of the boundary facets. Gaussian elimination on the columns tests this equation. Each dependent column gives a kernel relation whose last nonzero coefficient is the current column, so the relations are independent and span the kernel. Enumerating their subsets added to one particular solution therefore gives *every* binary filling. Finally check the necessary ball count $t=23-3+i$ and that the used interior edges are precisely the selected ones. To test for a spanning path in a candidate's dual, begin from every possible cell and extend over every unvisited face neighbor. Memoization on the last cell and unvisited set preserves the exhaustive test.

Run from this directory with Python 3. The program verifies the input file's SHA-256 digest and the identity of the labeled seed.

```sh
python3 minimum_seed.py /path/to/nonham42m4.pc 7 8
```

## Lean replay

From the problem directory use Lean 4.19.0 with `lean` on PATH.

```sh
build=$(mktemp -d)
lean -o "$build/FacetBudget.olean" lean/FacetBudget.lean
LEAN_PATH="$build" lean lean/SeedCover.lean
```

The kernel proves `SeedCover.unique_cover` and `required_covers` for the explicit boundary triangles. The axioms reported for uniqueness are `propext`, `Classical.choice`, and `Quot.sound`. [Lean source](../lean/SeedCover.lean) · [Optional certificate regeneration](seed_cover_cert.py). File decoding, geometric realization, the 28-cell construction and the extension to all family sizes are outside these Lean theorems.
