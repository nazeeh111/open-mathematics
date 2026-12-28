# Cycle covers after vertex insertion

[Paper](../two-apices.pdf) · [Standalone TeX source](../two-apices.tex)

The old mesh is a pull from vertex 6. Vertex 7 is inserted. A conical insertion may discard any old cells, but every cell it adds must contain 7. On these examples this is equivalent to requiring every cell to contain 6 or 7. A free traversal already exists after placing 7. The obstruction concerns a spanning cycle cover and a cover by a path between the two marked owners together with disjoint cycles.

## Reproduce the checks

Run these commands from this directory with Node.js 24 and Python 3.10 or newer. They use standard libraries and make no network requests. The Python checker requires assertions enabled.

```sh
node twin8.mjs
node extensions.mjs
node extensions.mjs --json | python3 check.py
```

Run `node extensions.mjs --json` by itself to see the full integer representatives, both hull boundaries, old and repaired orders and every increasing link. All inputs are in the source files. An assertion failure produces a nonzero exit status.

## Eight vertices

`twin8.mjs` checks all 70 orientation determinants and the visible facets, then enumerates meshes by filling one open triangle at a time. Signed five-point circuits test compatibility. The script verifies boundary, opposite sides at internal faces, exact volume, the seven independent sets in the ladder proof and the strict flip.

It finds 128 meshes with at most 13 cells each. All have a traversal, 68 have a Hamiltonian cycle and 24 have a traversal between the owners of 235 and 345. The minimum old cells lost for either connected requirement is two. The seven conical insertions fail both degree prescriptions even if disconnected components are allowed.

`check.py` independently works in affine integer coordinates. It tests weak separation by planes through triples, enumerates maximal compatible sets and checks the exact volume. Of 214 maximal sets, 128 fill the hull. A second path algorithm tracks every possible start for each visited set and current node, and checks the entire census table.

## Ladder and expansion inputs

The parameter `r` counts interior vertices in the initial disk and `k` counts nested octahedral expansions. A link is the sequence of edges opposite 67 in the cells containing 67. The theorem counts all increasing links for this family. The last two rows change the expansion and provide additional tests outside that formula.

| Vertices | r | Expansion | Old cells | After flip | Links |
|---:|---:|:---|---:|---:|---:|
| 8 | 2 | k = 0 | 6 | 9 | 7 |
| 10 | 4 | k = 0 | 10 | 13 | 11 |
| 11 | 2 | k = 1 | 12 | 15 | 16 |
| 12 | 6 | k = 0 | 14 | 17 | 15 |
| 13 | 4 | k = 1 | 16 | 19 | 20 |
| 14 | 2 | k = 2 | 18 | 21 | 43 |
| 14 | 8 | k = 0 | 18 | 21 | 19 |
| 15 | 6 | k = 1 | 20 | 23 | 24 |
| 16 | 4 | k = 2 | 22 | 25 | 47 |
| 17 | 2 | k = 3 | 24 | 27 | 124 |
| 18 | 6 | k = 2 | 26 | 29 | 51 |
| 13 | 2 | Hexagonal bipyramid | 16 | 19 | 27 |
| 14 | 2 | Second octahedron on a different face | 18 | 21 | 38 |

For the two additional tests, the hexagonal bipyramid replaces 034, and the other two-step expansion uses 10, 4, 8 for the second face in place of 8, 4, 3. The order of the three labels specifies the opposite pairs.

For a representative (U, V, Z, W), divide (U, V, W) by Z + 10W to obtain affine coordinates. The angular coordinate is U/W away from the poles. The eight-vertex input is the coordinate table in the paper. The larger ladders use epsilon = 1/1000. For each octahedron the interior point has barycentric weights (20, 2, 2)/24, with M = 24 and coefficients (1, 1, 1/2). The height parameters for expansions of the eight-vertex input are 10^(-2), 10^(-8) and 10^(-16) in order. Expansions on larger ladders start with 10^(-8), followed by 10^(-16). The function `example` specifies every integer perturbation and the hexagonal input. All expanded inputs and larger ladders use H = 10^180.

`extensions.mjs` derives the facets and checks both hulls, the angular order, the flip and both Hamiltonian cycles. For each of the 442 links across all thirteen examples it reconstructs the mesh, verifies face incidences and volume, then branches over all neighbor choices to reject both degree prescriptions. The Python checker counts the links by angular order and recovers each filling independently by separating planes. Only the eight-vertex census considers all unrestricted meshes. The general proofs are in the paper.
