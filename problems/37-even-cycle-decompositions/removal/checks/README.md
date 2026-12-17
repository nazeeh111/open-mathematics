# Checks for Removing balanced cycles from quartic graphs

Run from this directory with Python 3.10 or later. C++17 is used for the two small-graph readers and the optional catalogue audit. The source bundle puts this directory at `anc/removal/checks/`. No network or Python packages are required. All of the general results are proved in the paper independently of the finite tests.

## The family and the cycle that cannot be used

```sh
python3 -B verify_columns.py <prime13.json
python3 -B columns.py 17 | python3 -B verify_columns.py
python3 -B columns.py 23 | python3 -B verify_columns.py
python3 -B skeleton.py <../family.tex
```

For the last command in the extracted archive use `<../../../family.tex`. The file [prime13.json](prime13.json) includes an edge list, the designated cycle and an explicit partition of the original graph. Vertex labels for column j start at `j*(2*p+1)`. Offsets 0 and 1 denote its two attachments. Point i has offset i+1 for i from 1 through p−1. Line i has offset p+1+i for i from 0 through p−1. The five column marks follow the old vertices and the final vertex is the mark on a horizontal edge. Lists of cycle vertices close at the initial vertex.

[columns.py](columns.py) constructs the graph, expands the five cycles in the proof and takes simple cycles off the remaining bipartite edge set. [verify_columns.py](verify_columns.py) imports no producer code. It verifies the prime, exact modular incidences and subdivisions, both graphs' simplicity and degrees, and the actual partition. Adjacency of vertices with a common neighbour detects triangles. Two distinct common neighbours detect squares. After deleting every set of zero, one or two vertices, it traverses the remaining graph. For the cut checks it sends four units from vertex zero to every other vertex on unit undirected edges. In the original graph it then sends six units between each pair consisting of an edge at zero and a disjoint edge. This suffices because both shores of a cut of size four are connected once the lower bound four is known. A nontrivial cut of size four has such an edge on each shore. Each unit along a path uses a free edge or cancels a reverse unit, so a successful computation certifies the required cut bound.

**Why every partition after the specified deletion is covered.** In each column there are just two attachment vertices and each has two external incidences. The internal edge count after subdivision is odd. An even partition would have to use a cycle containing internal and external edges. Simplicity forces a traversal between the two attachments, and the remaining external incidences force a second one on another cycle. Consequently every cycle leaving the columns projects, after suppressing the horizontal mark, to a simple alternating cycle on the five column labels. There can be no repeated label since a traversal already uses both attachments. Purely internal cycles make no contribution to this projection. It would partition the ten edges of the two pentagons.

The reader enumerates all sequences of three, four and five distinct column labels, tests alternation including closure, and keeps the distinct edge sets. Exact cover branches on one uncovered edge and tries every eligible set containing it and contained in the remainder. This is exhaustive by considering the unique cycle covering that edge in a putative partition. An independent test chooses each of the two bijections of red and blue incidences in each column, for 32 choices. Pairing the labels of the ten edges gives components whose projected edges must form connected graphs of degree two at every used vertex. Conversely such components are simple cycles. Both checks fail to find a projected partition. They use no bound on the number of internal cycles. The full graphs **do** have decompositions, as the positive edge lists attest.

[skeleton.py](skeleton.py) independently reads the cyclic order, paths and five cycles from the LaTeX. It checks the expansion and remaining even degrees, the small base cuts and the modular graph at p=13. It also tests all 32 forced pairings and permits same-pentagon pairs as a positive control.

## The signed example

```sh
python3 -B pairs.py
```

[pairs.py](pairs.py) gives every edge a separate label. Its first method checks all cuts up to complementation and extends simple paths from their least vertex. It closes at the start through any unused edge, so both directions, all parallel-edge choices and two-edge cycles are covered. It deduplicates by label set and searches exact cover on the balanced sets as above.

Its second method constructs four incident slots at each vertex and checks every nonempty subset of the 20 labels for degrees zero or two and edge connectivity within the subset. It compares the entire cycle-to-weight dictionary with the first result. Finally it tries each of the three pairings at each of ten vertices. A pairing system joins the edge labels into components. Every partition into simple cycles induces one such system. In the reverse direction every component must itself be in the independently checked balanced cycle list. Thus the test rejects closed trails revisiting a vertex. The ten-vertex graph is a signed multigraph and is outside the class in the question.

## Square certificates

```sh
python3 -B verify.py --last 9 --regenerate --mass
python3 -B verify.py
```

The first command is a short installation test. The second replays all [witnesses](endcycles.txt.gz) against [totals.txt](totals.txt). Add `--mass` to recheck the shared catalogue and `--regenerate` to rerun the producer. The default full replay consumes positive witnesses only. Completed orders are cached in the build directory using digests of reader binary, graph records and certificates. Use a fresh extraction for an uncached replay. The producer accepts inclusive lower and upper orders, enabling separate order runs.

Inputs are graph6 records from `../../checks/data/quartic.g6.gz`, also in the archive. The companion `../../checks/catalogue.cpp` tests canonical distinctness and the labelled mass. It refines ordered cells, individualizes all choices in a nonsingleton cell and counts the orders giving the least code. Those orders correspond bijectively to automorphisms by comparison with any one of them. The sum of factorial of the order divided by automorphism count must match a separate labelled degree-sequence recursion. Removing a fixed vertex branches on the numbers of neighbours chosen from each degree class, with binomial factors for the label choices, then reduces their degrees. These disjoint branches count precisely all labelled graphs. Thus exact mass and distinctness certify catalogue coverage independently of its generator.

For each graph the cases have a specified vertex whose deletion leaves no triangle, or no specified vertex for triangle-free graphs above order eight. The graph must be an atom. A record is the graph6 word, the specified label (order for none) and a cycle in consecutive lower-case letters beginning at label zero for a. [choose.cpp](choose.cpp) visits simple paths with the least vertex first and keeps one orientation by comparing the two neighbours of that vertex. It tries lengths from four to the largest even number leaving at least two vertices. It tests the desired suppression by tracing the paths and enumerating cuts. Every successful case here has a four-cycle.

[replay.cpp](replay.cpp) independently parses the graph, tests all triangle triples, and checks internal edge counts on every possible nontrivial shore avoiding vertex zero. A shore of size t has boundary at least six exactly when it spans at most 2t−3 edges. The reader demands the next witness for each qualifying case and rejects extra entries. It verifies the actual distinct cycle vertices and edges, boundary, disjointness of chord ends and chord count. This leaves no component consisting solely of degree-two vertices. Four units of flow from one old vertex to each other certify the residual cut condition. Boolean elimination of cycle vertices tests adjacency in the suppression without using the producer's path traversal. A loop would contradict the cut bound at its old vertex. All four-subsets of the relevant old vertices are checked for cliques. With a square the length bounds follow from absence of chords, and a mixed pair off the protected vertex would require an original triangle there. The replay deliberately rejects a missing record, a duplicate, a repeated cycle vertex and a cycle meeting its specified vertex.

## Additional independent tests

```sh
python3 -B flow.py
python3 -B chords.py 10
python3 -B cliques.py
python3 -B replacement.py
python3 -B twins.py
```

* [flow.py](flow.py) enumerates small labelled loopless multigraphs by multiplicities and simple quartic graphs by labelled neighbour choices. It checks all signs in parallel with integer bit sets, tests every separating cut, and enumerates simple cycles by permutations and edge copies. It also tests both possible prescribed parities for paths with an edge-disjoint companion.
* [chords.py](chords.py) and [graphs.py](graphs.py) independently generate representatives, construct old-vertex classes by cuts, normalize weights to zero on a spanning tree, and test shortest choices including ties. Adding endpoint bits preserves all cycle weights and every weighting can be normalized in this way.
* [cliques.py](cliques.py) tests marked clique counts and reconnections. [replacement.py](replacement.py) checks a specific order-16 replacement. [twins.py](twins.py) records why merely forbidding triangles outside an arbitrary protected set would not justify the negative-twin inference in the proof. The paper also requires minimum degree two there.

The tests are supplementary. See the [formal coverage](../lean/README.md) for the exact Lean statements.
