# Constructing and checking the examples

The main theorem is analytic. These two finite examples supply positive certificates. Run from the article directory or from `anc/splits` in the extracted bundle with Python 3.12 or newer and assertions enabled. The scripts use only the standard library.

```sh
python3 -B checks/replay.py
python3 -B checks/construct.py .build/regenerated
diff -r checks/witness .build/regenerated
python3 -B checks/construct.py .build/regenerated
```

The second construction invocation checks the stored source digest and example name at each checkpoint before reusing it. Use a fresh destination if the program changes. Check the files themselves with the independent reader. It accepts an optional directory of certificates. A source digest alone does not attest to correctness.

## The two constructions

* `ring8.json` uses eight cubes, with labels `8i` through `8i+7` at vertex `i`. The contacts for the links from `i` to `i+1` and `i+2` have numbers `64+2i` and `65+2i`. The four slots at a vertex are the two forward links followed by the two backward links in step order. In each part of the private bipartition group the vertices in consecutive pairs. The two diagonal rectangles use the marked edges and become six-cycles. Their contacts have opposite colours under the global colouring by step, so these cycles give a bipartite layer. The other two rectangles give a second layer of squares.
* `petersen.json` uses vertices 0 through 4 for the outer pentagon, 5 through 9 for the inner step-two pentagon, and spokes between equal residues modulo five. Private vertices 0 through 12 replace vertex 0. Blocks of eight beginning at 13 replace vertices 1 through 9. Contacts 85 through 89 correspond to step-one links by start index, 90 through 94 to step-two links, and 95 through 99 to spokes. Contacts at each piece are in increasing numerical order. The cover consists of the inner pentagon and five pentagons each using two consecutive outer edges. A rooted tree on the six indices chooses path parities using the turns. The three bits in `turns`, least significant first, are indexed by the contact omitted. The last six simple cycles in the certificate are in cover order.

Each cycle closes from its last listed vertex to its first. The reader reconstructs the graphs separately, compares edge multiplicities, checks all cycles for distinct vertices and even length, and checks the claimed bipartitions or the cycle double cover and its lifts. It also deliberately repeats a vertex in each example in memory and requires rejection.

## Why the finite graph tests suffice

The reader checks simplicity, degrees and triangles directly. It performs a connectivity test after each deletion of zero through three vertices. Any shore in the paper is a connected component after deletion of its three exterior neighbours. The reader finds every disconnecting triple, checks that there are exactly two components there, and tests both. The ten Petersen private sets occur among the shores and are pairwise disjoint. Every reported shore contains one of these private sets, giving the matching upper bound on the packing size.

To exclude a nontrivial edge cut of size at most four it suffices to start with **any five distinct edges**. At least one lies in a shore of such a cut. The other shore must contain an edge, since at least two independent vertices of degree four would have at least eight leaving edges. For each of the five edges and each edge disjoint from it, the reader augments a flow six times from the first pair of ends to the second in the bidirected unit network. Each augmentation adds one unit and adds the opposite residual capacity. Every separating cut has one forward arc per crossing undirected edge. Hence the six units certify a cut size of at least six. This argument does not require finding a cut from a failed search.

The independent table check reads `examples.tex` itself, rebuilding each private graph and the three subdivisions. It checks all endpoints, omitted contacts, distinctness, parity and exact equality of edge multisets, including the closing edges in the final column.

| Example | Vertices | Edges | Cycles | Deletion sets | Six-unit flow tests | Separating triples | Shores |
|---|---:|---:|---:|---:|---:|---:|---:|
| Ring | 80 | 160 | 32 | 85,401 | 765 | 0 | 0 |
| Petersen | 100 | 200 | 26 | 166,751 | 965 | 10 | 20 |

The proof that the second example has no two-layer partition uses the even factor obstruction in the paper. Neither case is a computational exclusion of even-cycle decompositions.
