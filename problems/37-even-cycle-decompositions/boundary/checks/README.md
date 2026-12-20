# Independent checks

No graph census or negative computational result is needed for the theorems. The [order-33 example](graph33.json) illustrates the case in which the numerical bound is attained. The vertices are numbered from zero. Edges are unordered pairs with smaller end first. Each layer lists simple cycles in cyclic order, omitting the repetition of the initial vertex.

From this directory, run the following commands with Python 3.11 or later.

```sh
python3 -B replay.py
python3 -B example.py | cmp - graph33.json
```

The first command checks the stored certificate without importing the producer. The second reproduces the positive certificate by sampling from a fixed binary fundamental cycle basis. Each chord is added to its unique tree path. Every sampled edge set has even degrees, and these vectors span the cycle space since the non-tree edges determine each vector. Only the one explicit success is used. The reader checks it directly, without relying on completeness of the sample or on that basis.

The reader tests simplicity, degree, triangle-freeness, connectedness after each deletion of up to three vertices and both layers. It checks every walk closes into a simple even cycle with existing edges, every edge occurs exactly once, and both graphs are bipartite. It tests connectivity of the complement of the square and each deletion of one further vertex. The cycle rank is 26. The two disjoint sets each have four edges to the square and outside cost two, giving total weight four.

## Cut check

Every cut has size at least four. In fact the graph is connected after deleting at most three vertices. A cut of size at most three cannot have a side of size at most three, by the degrees and simplicity. Otherwise deleting its endpoints on one side contradicts connectivity. Thus a cut of size below eight with at least three vertices on each side must have both sides connected, since two components on the same side would already contribute eight edges.

Each such side contains a tree on three vertices. For every disjoint pair of these trees the reader verifies an eight-unit flow from one triple to the other. It maintains signed unit capacities on the undirected edges. Each augmentation uses a residual path, cancelling an opposite flow if present. Only the checked final edge set matters. The reader verifies capacity, conservation off the triples and total divergence eight at the first triple and minus eight at the second. Summing divergence on a side containing the first triple and disjoint from the second proves the cut bound. Thus no cut below the threshold is missed.

The certificate passed 6,018 deletion tests and 15,518 flow checks. The ten cycle lengths are 12, 8, 6, 14, 6, 4, 4, 4, 4 and 4. Controls reject a duplicate edge, intersecting sets, a repeated cycle vertex, a missing cycle and a graph with two triples separated by a bridge.

## Enumerating the small cuts independently

Run `python3 -B tree.py ../example.tex` in the repository or `python3 -B tree.py ../../../example.tex` in the extracted archive. The second reader starts from the displayed cycles in the paper and compares them with the JSON and its full edge list. It builds a spanning tree in that order, independently of the previous tests.

Choose a side for vertex zero. A subset of tree edges determines exactly one cut, by changing sides along precisely these tree edges. The two masks for the cut are obtained by adding the corresponding fundamental cuts modulo two, one mask on vertices and the other on all edges. Each cut of size less than eight uses at most six tree edges because every cut is even. The 1,149,017 subsets of size at most six gave only the empty cut, 33 cuts of size four isolating a vertex, and 66 cuts of size six isolating adjacent pairs among the cuts below eight. A changed printed cycle is rejected.
