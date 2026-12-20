# Reading the finite certificates

The argument for the Petersen contraction and the classification of the failures of the two-layer criterion are mathematical proofs. Each row of equation (1) is a constructive colouring. The final use of the separating-triples theorem for ordinary cycle decompositions relies on the earlier computer-assisted result described below.

## Direct check

Use Python 3.11 or later with assertions enabled. Run these commands in the folder containing this directory. In the source package that folder is `anc/flows`.

```sh
python3 -B checks/replay.py
python3 -B checks/expand.py .build/generated
python3 -B checks/replay.py .build/generated
cmp checks/witness/petersen-85.json .build/generated/petersen-85.json
cmp checks/witness/petersen-86.json .build/generated/petersen-86.json
```

The producer expands the six displayed pentagons with the printed path choices. It records the edge multiset from those cycles and the ten private cycles. It writes each file atomically and reuses it only if it is identical.

The reader imports no code from the producer. It constructs the Petersen graph from the ten printed two-element sets by disjointness and checks its two pentagons and five spokes. For each row of the four-flow table it creates the surviving graph after deletion and any cut edge, adds the boundary incidences and checks the three different colours at each remaining vertex. It tests all required boundary assignments after colour permutations. The four cases have 18, 42, 9 and 72 ordered assignments. Positive extensions alone are used.

The example reader extracts the two private path templates, six pentagons and turn indices from the TeX. It checks all turns and parities. It constructs the private graphs by subdividing edges, then builds the full graph from the incidence rule. Private vertices are consecutive in Petersen vertex order, with the larger piece first at order 86. The last fifteen vertices are contacts in lexicographic order of the underlying edge. Each JSON file must have the exact resulting edge list and exactly sixteen cycles. A cycle is a vertex list with the closing edge implicit. The reader checks distinct vertices, positive even lengths of at least four and edge multiplicities over the whole partition. No upper bound on cycle length or count is used to exclude any partition.

## Cuts and controls

The reader tests simplicity, all degrees, common neighbours of adjacent vertices and connectivity after every deletion of zero, one or two vertices. For a second check of the cut condition, choose any five distinct edges. For each one and every other edge with disjoint ends, the reader sends six units of flow from the first pair of ends to the second. It uses unit capacities in both directions and the usual reverse residual arcs. Every cut separating the pairs must then have at least six edges. A nontrivial cut of fewer than six edges in a quartic graph would have at most four by parity. At least one chosen edge would have both ends on the same side. The opposite side contains an edge since an independent set of at least two vertices has at least eight outgoing edges. This gives a tested pair, a contradiction.

Expected totals are 154 local vertex tests on 18 colouring rows, 30 turns, 32 cycles, 7,398 deletion tests and 1,640 six-unit flow tests. The reader must reject an altered colour, an altered turn and a repeated vertex in each partition.

## Earlier computation

Theorem 7.1 uses the separating-triples theorem from [the pinned paper and programs](https://github.com/nazeeh111/open-mathematics/tree/4d0fd7ac368a05bdb1de25c71ebb4278bce44e94/problems/37-even-cycle-decompositions/separators). The proof in Section 4 of that paper gives the catalogue mass test, a complete encoding by the three possible transitions at each internal vertex, and the reduction to switching classes. The separate reader reconstructs the roots, follows transitions, checks that the resulting paths and cycles are simple, then verifies the required parities and routing choices. This is a positive certificate. It does not infer any obstruction from a search timeout or a failure to find a word.

Its [full replay instructions](https://github.com/nazeeh111/open-mathematics/blob/4d0fd7ac368a05bdb1de25c71ebb4278bce44e94/problems/37-even-cycle-decompositions/separators/checks/README.md) distinguish regeneration, replay of existing streams and checks of recorded digests. The earlier source package has its own inputs and programs. The full list of word streams is regenerated locally. The new archive does not duplicate that computation.
