# Replaying the examples and local checks

The graph theorems use mathematical proofs. These programs test the calculations and supply positive examples. They do not rule out graphs or claim coverage of an order. Only the Python standard library is used. Run from the article directory, or from `anc/distant` in the unpacked source bundle.

```sh
python3 -B checks/local.py
python3 -B checks/replay.py
python3 -B checks/construct.py .build/networks
python3 -B checks/replay.py .build/networks
```

The two replay commands read the supplied and regenerated witnesses respectively. For a byte comparison after construction, use

```sh
diff -r checks/witness .build/networks
```

Construction uses one atomic checkpoint per example with a hash of the constructor. A repeated invocation with the same parameters and script skips completed examples. Use a fresh output folder when changing the script. The checker rejects version mismatches and checks the mathematical contents independently.

## Recorded inputs

| Parts | Second step | Pieces | Weighting | Vertices | Edges | Independent sites | Deficiency | Cycles | Vertex deletion sets |
|---:|---:|---|---|---:|---:|---:|---:|---:|---:|
| 8 | 3 | Pentagons | Unit | 60 | 120 | 29 | 2 | 16 | 1,831 |
| 12 | 5 | Mixed | Unit | 98 | 196 | 47 | 4 | 22 | 4,852 |
| 16 | 3 | Sevens | Unit | 152 | 304 | 73 | 6 | 32 | 11,629 |
| 32 | 3 | Sevens | Signed | 304 | 608 | 145 | 14 | 48 | 46,361 |

In each row, on the residues modulo the number of parts, take step one, the indicated second step and the opposite matching. The two steps give disjoint Hamilton cycles, so every cut has at least four edges. In order, list each step cycle by traversing it from zero and list the matching by increasing smaller endpoint. Delete the closing edge of each cycle to obtain the two trees. The remaining links receive distinct owners from among their endpoints.

The private graphs are the two choices of the five-incidence corollary. In the mixed case use the seven-vertex graph just at indices divisible by three. Within part $i$ sort incident links by index. Selected edge $j$, numbered from zero, goes to position $(i+2j)\bmod 5$ in this list. Number the private vertices consecutively by part, then the contacts in link order. Sort graph edges lexicographically with the smaller end first. In the last example the edge of index $e$ has weight one when $(e^2+11e+31)\bmod 43<19$, with the first bit then toggled if needed to obtain even total.

Each [witness](witness/) contains the actual edge list, a bit mask of the weights, the pivot choices, adjusted links, pivot columns and independent local and global site lists, one of the two layers as a bit mask, and all cycles in vertex order without a repeated last entry. Mask bit zero refers to the first edge or coordinate.

## What is verified

[construct.py](construct.py) constructs a basis of pivot columns by successive replacements. It solves the local parity conditions, then uses elimination on edge coordinates to represent the weight functional and construct two layers. A trail in each remaining layer stops at a repeated vertex, yielding a simple cycle. Deleting that cycle preserves even degrees.

[replay.py](replay.py) shares no implementation with the builder. It reads the builder only as bytes for its hash. It reconstructs both steps, the matching and the vertex substitutions. It checks the four neighbours at each vertex, simplicity, all adjacencies for triangles, and connectivity after every deletion of zero, one or two vertices. It checks the boundary scores on all private sets. Each cycle must have at least three distinct vertices, no vertex repetition, genuine edges and zero weight. The multiset of all consecutive pairs including closing edges must be the exact edge multiset. The two supplied layers are also checked by degree and independent vertex potential equations.

The checker recomputes the contact columns from local unicyclic complements and tests the adjusted weights. Its global rank calculation instead uses components. Let $I$ be the selected vertices and $T$ the remainder. In a kernel vector, one bit is common to all incident edges of each component in $I$. For every component in $T$, the cross bits sum to zero. This condition is sufficient since even boundary data can be filled on a spanning tree. The matrix $M$ of these conditions has the cross-edge parities between components. Choices inside $T$ then form a translate of its cycle space. Thus the kernel dimension modulo global complementation is

$$c(I)-\operatorname{rank}(M)+|E(T)|-|T|+c(T)-1.$$

Equality to $|V|-2|I|$ verifies independence. The analytic upper bound on the maximum comes from the subspace in the contact theorem. To check the functional, first solve for a switching that makes every edge of $T$ zero. The remaining coefficient of each $I$-component bit sums the switched weights on its incident edges, counting internal edges once. The checker requires this vector to be in the row span of $M$. All weightings here have even total.

## Local tests

[local.py](local.py) checks the depth, size and probability comparisons with integers and rational numbers. At four clean targets, each of the four competitor lists has a private name and three remaining entries. Every other name has a nonempty occurrence mask on four lists. Enumerating multisets of these masks in increasing order until each list has three entries covers all overlaps, up to renaming. Inclusion-exclusion checks the probability of a first place in at least one list. It finds 862 patterns, including the exceptional pattern of three identical other names.

For the binary column lemmas start from the constant subspace, successively adjoin any allowed orthogonal word and deduplicate spans. Every tested subspace is reached since a basis extending the constants can be adjoined in this order. The ten-position test requires even parity separately on the first six and last four positions and rank three on the last four. The counts of spaces at lengths two, four, six and ten are 1, 4, 31 and 1,410. The script also tests the rank-four projection example from the independent review.

The shared-endpoint regression enumerates simple cycles in a cycle with two extra paths of length one or two. Each cycle is visited starting at its least vertex, extending along unused vertices, closing at the start, and keeping the orientation with the smaller second vertex. These conditions remove rotation and reversal exactly. For chords from 0 to 64 and 256 on a 320-cycle the sole simple cycle using both chords has length 194. This is why the proof treats a shared endpoint separately from interlacing ends.
