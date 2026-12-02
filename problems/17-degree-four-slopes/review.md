# Independent checks

A separate Codex reviewer reconstructed the pentagon enumeration from the graph and drawing conventions without reading the discovery program. Its first implementation used only two of the three common neighbors to construct the next point. That could miss a legal position lying between those two neighbors on their common line. The revised implementation takes the union over all three pairs. It retains 1,528 direction-compatible arrangements before testing edge interiors and finds zero proper drawings. The independent count gives the same obstruction as the discovery program, which checks incidences incrementally.

A second review checked the proof and the ordered-field reformulation against the pinned project files. It also reproduced the six-slope coordinate witness and the determinant residue for the double-cover obstruction. The reviewed packet ID was `a134bdc924917ced66eb969cc0c09bbc78a1a6a130b1c513f2ade3111b35bc5a`. Its mathematical inputs are available in this directory. The independent implementation can be run with Python's standard library.

The reviews used AI agents. No independent human referee report or historical priority determination is recorded.

## Growth, common palettes, and local length ratios

An independent Codex reviewer checked the grid projection, the count of displacement vectors up to sign (orienting once by increasing color), and the four-coordinate torus folding. Exact lattice replays included a union of 118 vertices and 220 edges and a separate check of 385 lattice presentations. Review of the frame argument distinguished right multiplication of the averaging distribution from left multiplication of vertex frames, and checked the support bound after collisions. The revised proof factors each transition into at most two dilations and a translation. The five-slope prism family was checked separately against both geometric legality and edge expansion. The Lean files verify the coefficient encoding and the finite coarea step at the scopes in their README.

## Finite covers

A separate Codex reviewer checked the projection and matching argument, girth doubling, and the matching and affine-averaging issues in descending to the quotient. For the expansion result the audit checked that the cited theorem uses edge expansion, hence allows bipartite Cayley graphs; the finite group is the actual congruence image. For the common cover the reviewer checked left translation of edges inside the parity-mask group law, inverse row labels for right Cayley steps, and preservation of the bipartition sign. The expansion constant is uniform for each fixed list of base graphs. The numerical replays check finite examples and their drawings.

## Matching reduction and clique circulations

An independent Codex review initially found a clearance gap in a proposed construction using narrow angular corridors. The final proof uses independently chosen connector directions for a finite collection of pieces and a local test at every substitution. The reviewer checked the same-color socket incidences, the cactus path substitutions, subdivision of parallel paths, articulation rotations, Tutte's matching cases and the lone odd-component repair. Replays include the 22-vertex example where removing two vertices leaves four odd components.

For the clique expansion, independent review checked the circulation separation, the degree-two polynomial exclusions, and the count of auxiliary directions. Each expanded port has only one external incidence, so a single socket color per parameter set reduces the general thirty-direction allowance to six here. The full finite-parameter choices and decompositions are in the written arguments.

The fixed-direction lower-bound test used separate checks of the affine terminal relations and of segment legality. Two translated layers of diamonds share a translation and have independent scales. The exact chain calculation checks a nonsingular three-row system at each join and a modular certificate for the long matching edges. The result concerns edge-wise direction labels. A fold of the block order gives an ordinary bounded-bandwidth drawing class for the reversing example.

The spaced-permutation redraw was checked against fixed points, transpositions, overlapping endpoint blocks and intervening chain tracks. A transposition needs two distinct slots on opposite tangent lines. The terminal-dimension proof was independently checked allowing collinear incident edges, zero stress coefficients, and internal motions invisible at the terminals. The bound counts boundary loads, so stresses supported entirely in the interior need no rigidity assumption.

For the connected palette pin, independent reconstruction found the collinear drawing of the punctured clique. Its palette and that of the noncollinear six-direction completion have rationally equivalent five-element restrictions. Removing edge 56 from the seven-vertex obstruction still excludes the pentagon directions. The proposed connected graph obtained by adding both connecting edges has a proper five-slope drawing, verified by exact incidence tests. Deleting one connector leaves two spare ports for the pinning argument. The rational search through anchored graph orders uses a restricted generation rule and gives no general upper bound.
