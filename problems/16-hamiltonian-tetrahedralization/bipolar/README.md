# Bipolar orientations and geometric repairs

[Paper](../bipolar-cuts.pdf) · [LaTeX source](../bipolar-cuts.tex)

The programs check the algorithms and examples for the marked cone problem. They use Python 3.10 or newer with assertions enabled. No external data, imports beyond the standard library, network access or random search for certificates are needed.

Run from this directory.

~~~sh
python3 -B check_orders.py
python3 -B check_transfer.py
python3 -B geometry.py
python3 -B hubs.py
python3 -B motion.py
python3 -B triples.py
~~~

## Inputs and outputs

In [orders.py](orders.py), a disk is constructed as `Disk(P, F, T)`. The pairs in `P` are integer or rational planar sites indexed from zero. The ordered rim `F=(x,y,z)` fixes the red sites `x,z` and the blue site `y`, and `T` includes the cap. A side is a sorted pair of indices. The supplied triangles must give a straight triangular disk before capping. A red set is a set of indices.

* `d.order(sequence, G)` checks bipolarity on the specified spanning subgraph with the prescribed poles. It returns a table of ranks or `None`. The default graph is the triangulation.
* For a bipolar order on `G`, `d.core(rank, G)` gives the binary clauses of Theorem 1.2. Call `solve(d.n, clauses)` for a red set, or `None` on failure. Retain every mixed edge in addition to `G` to obtain the convex subdivision. [optimal.py](optimal.py) implements `optimize(d, rank, G, weights)` for nonnegative triangle weights with zero on the cap. It returns the minimum omitted weight and a red set, or `None`.
* For an order on the triangulation, [completion.py](completion.py) implements `complete(d, rank, G)` with the degree bounds in the paper. The graph must contain `d.protected()`, the nonfree sides and the full stars at nonsaturated interior sites. The result gives the cost pair, the red set and the retained sides, or `None`. The cost pair counts omissions first and additional sides second.
* For an order on the triangulation, `d.direct(rank, incident=True)`, `d.isolated(rank)` and `d.fans(rank)` are binary formulas. The unrestricted `d.direct(rank)` can have three literals per clause. Evaluate it by `accepts(clauses, red)` on a candidate coloring. The replay enumerates all assignments in small examples. An integer literal with absolute value `v+1` is positive for red at site `v` and negative for blue.

## Independent comparisons

[check_orders.py](check_orders.py) checks the five drawings of [Saturated projections](../saturated.pdf). It compares formulas with direct neighbor checks and strict polygon tests. Its completion oracle enumerates subsets of optional edges and tests the monochromatic forest and the convex hull at every interior site. The order counts use permutations beginning with the two red rim sites and ending with the blue site. All six ordered rim choices are included. Distinct topological orders may induce the same orientation.

| Drawing | Orders on the triangulation | Direct colorings | Colorings with a completion | Also connected in the protected graph |
| --- | ---: | ---: | ---: | ---: |
| Prism | 24 | 24 | 24 | 12 |
| Run | 240 | 34 | 38 | 4 |
| Source | 750 | 48 | 58 | 4 |
| Straight angle | 560 | 54 | 28 | 4 |
| Change | 64 | 24 | 26 | 8 |

The direct column permits any free side. In the two completion columns every side at a nonsaturated interior site must be retained. The printed `successful` field counts orders accepted by the tree calculation. The `extra` field, when present, counts additional tests on the graph of nonfree edges without forcing the full nonsaturated stars.

[check_transfer.py](check_transfer.py) checks the optimizer on two long directed paths, including lengths 2 through 128 at the listed sample values. It compares 3,000 generated transfer tables with direct evaluation for every pair of states, using a fixed seed. The long-path drawings use two parabolic arcs between fixed endpoints. The comparison includes zero weights, unattainable states and empty intervals.

## Three outgoing edges

[triples.py](triples.py) uses the two slot matchings to construct a three-orientation from a connected coloring. It solves the resulting sign system by rational elimination followed by testing the signs of the free coordinates. On the five small drawings with the displayed rim order and on the ten-site example of [Corner assignments](../corner-assignments.pdf), it enumerates every three-orientation and compares the local assignment test with the full list of connected colorings. It also checks the single-cycle property for the symmetric difference of two Hamiltonian cycles obtained from one three-orientation at different turns. The final four rows check the family with growing real nullity and one sign solution.

## Geometric examples

[geometry.py](geometry.py) verifies the four-connected majority counterexample, with nine compatible direct colorings and one compatible incident coloring. It checks all three prescribed host lists. It also constructs the parabolic double wheels at lengths 9, 10, 11, 16, 32 and 64, verifies the upper supports and the perspective images, and checks the affine fan repairs and the orders without omissions.

[hubs.py](hubs.py) tests the two square colorings, all selections of one blocking witness per sector in every patch, the complete disk, the lifted polytope, the three marked Hamiltonian orders and a compatible bipolar orientation at each turn. For one, two, three and five bands it obtains 80, 152, 224 and 368 sites. The finite checks use the particular small positive coefficient in the paper. The unbounded construction uses the strict inequalities for sufficiently small coefficients.

[motion.py](motion.py) uses homogeneous triples from the first three entries of the site rows in [Corner assignments](../corners/splices.json), first serial position. It increments the first coordinate of site 13 by zero, one or two. The apex is at the origin. The program independently enumerates all connected colorings with a convex completion for the three projections. There are none in the first two positions and 90 in the last. Among the latter, 20 already connect both colors in the graph of blocked sides. The other 70 require one to four additional sides for that connectivity.

These tests concern the stated repair constructions. The proofs for arbitrary sizes and the passage from a completion to tetrahedra are in the paper. The unrestricted existence question remains open.
