# Independent checks for prescribed pairings and four-edge cuts

Run from this directory with Python 3.12 or later and assertions enabled. No packages or network access are needed.

```sh
python3 -B spaces.py
python3 -B lists.py
python3 -B payments.py
python3 -B local.py
python3 -B cuts.py
python3 -B turns.py
python3 -B tables.py
python3 -B construct.py
python3 -B replay.py
python3 -B contacts.py
```

These are small tests of the argument and a positive certificate. No finite search decides the main theorems. The hypotheses in the proof are proved mathematically.

## Affine equations and prescribed pairings

* `spaces.py` uses two bits per coordinate for one four-site space and one six-site space. It computes the two lists directly. For every subset and every coset it compares the functional image with the radical test, testing every functional on the given space. The support and noncoincidence conclusions at the end of Lemma 2.3 assume failure of the affine condition. The script includes an example showing the importance of that qualification.
* `lists.py` uses direct substitution on two more spaces with four and five sites. It compares the two spanning lists and the affine criterion against 64 pairs of a functional and a coset. A failure of this sufficient criterion alone settles no graph question.
* `payments.py` enumerates the small self-dual binary spaces used for reservations in Appendix B. A self-dual space contains the all-one word by even weight. Starting with it and any required indicator, adjoining each possible orthogonal vector outside the current span and keeping all distinct larger spans therefore reaches all such spaces. There are 1, 3 and 15 in lengths 2, 4 and 6, and 135 in length 10 containing the fixed four-position indicator. The script also checks the arithmetic of the positive component contributions.
* `local.py` uses simple quartic atoms on 9 and 12 vertices having triangles through the deleted vertex. It tests every signing of the edges of the deletion up to switching. A spanning tree can be made zero by propagating a vertex bit from its root. Further switches preserving its zero entries are constant, so the non-tree bits give exactly one representative per class. Port weights do not affect cycles off the deleted vertex. For each pairing an integer bit set records all weightings having a suitable partition. The search extends simple paths, allowing closure only at the initial vertex. A cycle starting at its least vertex is generated in both directions and stored by its edge mask. The first four edges meet the root. A partition has a unique cycle on the first remaining edge, so branching on it and recursing after removal covers exactly the possibilities. Intersecting the admissible weighting sets along a branch and taking their union across branches implements simultaneous balance. All three pairings are available for the 128 and 1,024 classes respectively. The script also counts independent four-site sets by kernel parity at order nine.

## Contraction and the two-copy construction

`cuts.py` computes local-value spaces from binary dependencies of the incidence columns. Each dependent column contributes an independent relation with that column last. Pivot columns alone are independent, so these relations span the kernel. Doubling the list by each relation enumerates the whole cycle space. Local values are the two differences in Section 3. The test for a defining set of sites at odd order is a kernel of size two, which gives surjectivity by dimension.

The nine-vertex input comprises a complete graph on four vertices on the even shore and a complete graph on five vertices with edges 01 and 02 removed on the odd shore. The four cut ends on the odd shore are 0, 0, 1, 2. The graph has triangles and is used only for Theorem 4.4. The script checks 40 kernel lifts, the repeated end, all three pairings on the closure of the odd shore and 112 gluings using another prescribed partition.

The small cycle tests distinguish every edge by index. In a loopless graph a simple cycle is exactly a nonempty connected 2-regular edge set, including a pair of parallel edges in an auxiliary graph. Thus testing edge subsets of size two through the order, using degrees and connectivity, enumerates every simple cycle. Exact cover branches on one uncovered edge at a time as in the local test. A balanced cycle has an even number of selected unit edges. The script checks the obstruction on the complete graph on five vertices, every even-total signing of its smoothing, and the nine pairings of the four terminals on each of two sides taken together. In the last test each odd path has been replaced by an edge. The parity argument in Proposition 4.5 works directly on the original paths, including when they intersect.

`turns.py` independently checks those three small cycle tests without generating any cycle list. At each vertex pair its first incidence with each possible partner and pair the other two if present. All degrees are two or four. A choice at every vertex partitions the edge set into closed trails by following partners at both ends of each edge. Repetition of a vertex before the trail closes at its starting incidence precludes simplicity. Conversely, every simple cycle partition pairs the two incidences of each visit and is recovered by following its choices, so this checks the entire space. These small tests, including the parallel-edge convention on auxiliary graphs, are independent of the full graph example.

## Responses, splices and contacts

* `tables.py` checks all 64 triples of subsets of two bits and all 16 changes of port weights. For the two-atom argument it ranges over disjointness subsets, keeping only responses meeting the necessary conditions. The resulting 227 abstract responses are tested in all 51,529 ordered pairs. They need not all come from graphs. The script checks placements of smoothing edges and counts connected small shores up to translation in four toroidal grids.
* `construct.py` implements Section 6. Each row has six retained vertices numbered consecutively from 0 through 47 across the eight rows. The remaining vertices have labels `48 + 41*r + u` in row `r`, with `u = 5*i + j` for private vertices. The eleven surviving contacts use local numbers 30 through 40 in lexicographic order of unordered pairs. A second run compares with `cycles.json` byte for byte. Each list in that file gives one cycle, closing from last to first.
* `replay.py` independently constructs neighbours using the three nonedges of the six-vertex base and the residues of directed differences. It checks simplicity, degree, triangles, the eight connected shores, and connectivity with no articulation vertex after each single deletion. It removes exactly one copy of every edge from a set, rejecting repeated vertices and odd or short cycles. Five damaged certificates test these rejection paths.
* `contacts.py` builds all ten private paths per copy, records their owners and substitutes the endpoints of every torus edge. It compares the edge multiset and prescribed long cycles with the certificate and checks connectivity after every pair of deletions independently. For base orders 6, 8, 10, 16 and 30 it computes the ranks in Proposition 6.1 from fundamental triangles and binary elimination. For 6 and 8 it also counts the cuts of size at most six by private colours and the two choices of colour at each contact. Two mixed copies already contribute at least eight, as proved in the text.
