# Joining cycles in a convex fan

This folder accompanies [Joining cycles in a convex fan by at most five tetrahedral flips](../local-mergers.pdf). The [LaTeX source](../local-mergers.tex) contains the proof for arbitrary length and the determinant formulas.

A fan is a row of tetrahedra about one edge. Each passage of a spanning 2-factor in the fan has two marked contacts with the exterior. All contacts must remain marked, including those at exterior paths that could instead be endpoints of a Hamiltonian path. For a convex simplicial fan with unmarked end triangles and no coplanar consecutive rim quartet, at least three passages in at least two cycles allow one join. Five consecutive old sectors and five forward flips suffice. Both bounds are necessary in the twelve-point example.

## Replay

Run these commands in this directory with Python 3.10 or later, standard library only. Keep assertions enabled.

```sh
python3 -B cases.py
python3 -B routes.py
python3 -B example.py
python3 -B schedule.py
```

- `cases.py` constructs coordinates for every consecutive rim sign list through six sectors. It enumerates all two- and three-passage inputs with at least two cycles, then finds replacements by computing five-point circuits and solving the face degree equations. It uses only the pole signs and consecutive rim determinants. Among 24,303 abstract inputs the three exceptions are the two singletons and the two pole choices for the rigid four-sector case. The reported costs are for the first successes in this restricted search.
- `routes.py` checks all individual paths in the three-sector display and in formula (4), including the choice of contact where the last passage continues into an untouched sector. The five cases in (4) give 24, 48, 8, 4 and 24 checks, with all relevant exterior alternatives tested within each check.
- `example.py` reconstructs the twelve points in homogeneous coordinates. It checks the 495 nonzero determinants, successive supporting facets, visible faces, volumes and actual exterior paths. It obtains the same 914 fillings from exhaustive oriented boundary cancellation and from flips in both directions. A search for cycles preserving the three exterior intervals finds 17 successful meshes. Two attain loss five and distance five at once. A loss counts absent original cells. Distance counts strict flips in either direction confined to the fan.
- `schedule.py` tests the adaptive scheduling algorithm on all 1,437 nonempty multisets of up to four subsets of size at least two on two through four labeled cycles. It compares with exhaustive partition ranks and tries every local choice of a pair of distinct cycles when a fan is selected. It also tests an example on seven cycles.

The last three programs can be inspected separately. Only the route and point checks import helpers from `cases.py`. The numerical tests complement the direct proofs. They are neither a formalization nor a decision procedure for TOPP 29. The supplied fans must be geometrically valid, and the scheduling theorem requires pairwise disjoint sets of old cells.
