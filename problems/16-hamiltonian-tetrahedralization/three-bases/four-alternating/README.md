# Four covering facets with alternating arms on a tetrahedral junction graph

**Theorem.** Let four pairwise disjoint facets $A_0,A_1,A_2,A_3$ of a convex 3-polytope contain all its vertices. Form the graph of its remaining facets by adjacency across edges whose endpoints belong to different designated facets. Suppose this graph is a subdivision of $K_4$ with the following labeling.

* Junction $J_i$ is a triangular facet, missing $A_i$ and touching each of the other three bases at one corner.
* An arm from $J_i$ to $J_j$ can be a direct adjacency. Otherwise its intervening facets are triangles that advance alternately on the two bases indexed by the complement of $\{i,j\}$. An advance means sharing an edge with that base. Either base may advance first on a nonempty arm.

Then the polytope admits a tetrahedralization using only its vertices whose face-adjacency dual has a Hamiltonian path. Arm lengths are unbounded. The theorem covers the indicated class of four-facet configurations.

## Recovering the facet graph

Assign graph nodes to the four junctions, the intermediate triangles on each of the six arms, and the four bases. The lateral adjacencies follow the arms. A triangular arm facet belongs to two bases at its vertices. It shares an edge with precisely the base that advances there. The triangular junctions share no base edges. Consequently the entire true-facet dual is determined by the six lengths and the six starting labels. Every true base is a polygon with at least three distinct sides, so its node has degree at least three in the actual facet dual.

The witness is a closed walk in this graph which visits all facets, uses no edge twice, and visits each facet other than one chosen base $Q$ exactly once. Consecutive returns to $Q$ separate disjoint paths through all exterior facets. Their endpoints are assigned distinct sides of $Q$ by the walk. These paths embed disjointly on the exterior disk, since each exterior face occurs once and each path can traverse a facet by an arc between its two used sides. The [mixed-facet criterion](../../specialization/mixed-facets.md) supplies a vertex-only Hamiltonian tetrahedralization.

## Compression and sound refinements

An empty arm gives a direct junction adjacency. A representative length zero, one or two means that exact length. Three represents any odd length at least three, and four any even length at least four. Keep the first advancing base unchanged when shortening. To lift a witness through a growing arm, pick three consecutive triangular nodes. Their middle node occurs once in the closed walk and has only one base neighbor, so it must use at least one of its two lateral edges. Insert two alternating triangles on such a used edge. The shortened arm word now grows by two, with both old endpoint labels and the old advances at all retained nodes unchanged. Replace the single used edge in the walk by the chain of three lateral edges. This preserves every visit, edge, and terminal condition. Repeating on each arm transfers the witness to any actual lengths represented.

Some short representatives have a base of degree below three, including when their long realizations have perfectly valid bases. The checker keeps these cases. A branch is impossible only if a base still has degree below three and no incident arm can increase. Here an arm is incident to a base if its *advancing labels* include that base. A witness on an abstract low-degree graph is valid evidence by the same lifting argument.

If a coarse case plausibly grows to valid degrees and the witness search fails, choose one of its deficient bases having the fewest growable incident arms. Choose one such arm of current representative length $m$. The two exhaustive subcases fix that length at $m$, or represent every larger same-parity length by $m+2$ with growth still permitted. Every step in the latter branch adds one advance on each of that arm's two bases. Thus the total degree deficit $\sum_b\max(0,3-\deg A_b)$ strictly decreases. An exact branch decreases the number of growable arms. The recursion terminates lexicographically. When no deficient base remains, a witness is required. This argument imposes no assumption that the intermediate graphs can themselves be realized as convex polytopes.

## Finite verification

The [checker](check.cpp) enumerates the $9^6$ patterns (one empty choice and eight nonempty choices per arm) of initial lengths and starting labels. Simultaneous permutations of the four junctions and the four corresponding bases give explicit symmetries. When a permutation reverses the endpoint order of an arm of even length, its first advancing label becomes its last, interchanging the two choices. An odd-length reversal retains the same first label. Canonicalization uses only these 24 relabelings.

For every tested graph, try each base as the repeated node $Q$. The search follows adjacent unused exterior nodes and permits a return to $Q$ between paths. Returning immediately after departing $Q$ along the same edge is forbidden. An unvisited exterior node must have at least two potential remaining contacts. A separate verification pass validates adjacency, edge uniqueness and all facet visit counts on the returned walk. Memoized walk states keep the unused-node set, head, and whether the last step left $Q$. Earlier used hub edges have used exterior endpoints and cannot be used again. Refinement memoization uses the entire vector of six current codes and the set of growable arms.

| Coarse result | Labeled patterns | Relabeling classes |
|---|---:|---:|
| All four base degrees at least three, witness found | 194,926 | 8,326 |
| Deficient but potentially viable, witness found | 109,990 | 4,637 |
| Deficient but potentially viable, needs refinement | 20,684 | 874 |
| A permanently deficient base, witness found | 90,280 | 3,808 |
| A permanently deficient base, no witness | 115,561 | 4,891 |

All 874 classes requiring refinement passed. There were 1,138 split states, 874 additional witness states, and 1,138 permanently impossible states. The earlier check restricted to six nonempty arms is included in these counts. The counts of refined states refer to distinct memoized states.

Run the checker from this directory with a C++20 compiler.

```sh
c++ -O3 -std=c++20 check.cpp -o /tmp/four-alternating-check
/tmp/four-alternating-check
```

## Size bound for a fixed number of disjoint bases

The [three-base degree-three deletion](../README.md#reduction-and-the-finite-set-of-lengths) also applies with $k\ge3$ disjoint covering facets. Delete true degree-three corners only while their base has at least four corners, preserving all $k$ bases. A remaining lateral facet touching $t$ bases has $t$ cross edges, since it meets each base in at most a single side or corner. The lateral graph is connected by the connectedness of the complementary surface. Euler's formula as in the three-base proof yields
$$\sum_{t\ge3}(t-2)n_t=2k-4,$$
where $n_t$ counts lateral facets touching $t$ bases. The graph has $B=\sum_{t\ge3} n_t\le 2k-4$ branch nodes. Suppressing all runs of degree-two nodes gives $B+k-2\le3k-6$ links, including direct branch adjacencies.

Each run uses the same two advancing labels throughout. If both bases are nontriangular, consecutive advances on the same base would give a degree-three corner, so any run of length at least two alternates between the two singleton labels. If either base is triangular, the run already has length at most seven by the advance count. A long alternating run can thus be shortened to six or seven by parity. In a mixed-facet witness with a base as the repeated node it can be re-expanded as above. The resulting finite *sufficient test* has at most $k+B+7(3k-6)\le24k-46$ nodes. Each compressed base retains at least three advances from an incident shortened arm or all of its original advances. The bound gives a finite family to test at each fixed $k$; no claim of success for all such families follows. The calculation above deals only with the specified four-base family. Allowing junctions to advance on bases can defeat the one-hub test even for an integer-coordinate polytope admitting a Hamiltonian cone. [Four-base obstruction](../four-general-obstruction/README.md)

Nazeeh Abdul-Hadi selected the universal problem and its all-mesh exclusion criterion. OpenAI Codex developed the four-base case calculation and finite witness checker. The geometric argument and the exhaustive searches here are outside the current Lean verification.
