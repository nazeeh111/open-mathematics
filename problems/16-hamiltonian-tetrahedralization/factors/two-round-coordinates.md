# Integer coordinates for the two-round example

The [coordinate generator](two-round-coordinates.py) realizes the [351-vertex certificate](two-parallel-rounds.json) in general position with integer coordinates of at most 46 bits in magnitude. From the problem folder, run `python3 factors/two-round-coordinates.py --json coordinates.json`. The [saved output](two-round-points.json) is a JSON array of triples in vertex-label order. The program uses Python 3.10 or later and its standard library. The SHA-256 of the compact coordinate JSON, including its final newline, is `fcd53f75141d0edc42c7995298d5d8a0190b0e1e91402b3d08c44afd8bc08fe8`.

The program fixes the first listed triangle on the standard unit triangle, solves the neighbor-average equations for all other planar vertices by fraction-free elimination, then propagates lifted facet planes using unit interior edge stresses. It reuses the [exact rational drawing and lifting routines](../hard-instance/generate.py). Multiplying the three lifted coordinates by $10^{11}$ and rounding to nearest integers gives triples $P_i$.

To put the result in general position, set

$$
X_i=353P_i+\bigl(i,\ i^2\bmod 353,\ i^3\bmod 353\bigr),\qquad 0\le i\le350.
$$

Modulo the prime 353 the affine determinant of any four $X_i$ is a Vandermonde determinant on four distinct residues, hence nonzero. To check the real geometry after rounding and residue adjustment, the verifier takes the cross product on each listed triangle and tests all 348 other vertices strictly on one side. All 351 vertices occur. The 698 distinct strict supporting triangles attain the maximal facet count $2\cdot351-4$ and therefore give the entire hull.

For each of the eight flips the verifier computes the signed five-point affine dependence. Its two tip coefficients are strictly positive and its three shared-face coefficients strictly negative after common orientation. The coordinate sums certify that, on normalization, both convex combinations represent the same point. Thus the open tip segment crosses the relative interior of the shared triangle at each move. Finally it rebuilds the 686-cell pulling mesh from the facets, applies the two rounds, checks their disjoint inputs and compares the resulting cells with the full 694-cell Hamiltonian path.

The coordinates and their checks support the explicit [two-round depth theorem](two-parallel-rounds.md). OpenAI Codex generated and verified the realization for the vertex-only problem selected by Nazeeh Abdul-Hadi.
