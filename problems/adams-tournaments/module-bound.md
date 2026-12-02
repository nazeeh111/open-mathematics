# Modules through order nine

Let a module be a vertex set whose vertices have the same relation to each vertex outside the set. If a tournament has a nontransitive module of order at most nine, one reversal within the module strictly decreases the number of triangles and weakly decreases the count at each other cycle length.

Choose a cyclic strong component of the module. It is itself a module of the ambient tournament. Within the original module, each other strong component lies wholly before it or wholly after it in the condensation order. Write H for the chosen component. A shortcut-free arc on a triangle in H remains shortcut-free in the ambient tournament since an outside vertex has uniform incidence with H. The [edge injection](structure.md) therefore proves the conclusion in that case.

For the remaining cases, let P(s,k) count ordered tuples of k disjoint nonempty directed paths using s vertices of H altogether. Singletons count as paths. The checker seeks a single reversal with all the following properties.

- The triangle count of H drops strictly.
- No internal simple cycle length count increases.
- No P(s,k) increases.

To see why this suffices, classify each cycle meeting both H and its complement by its cyclic list of external vertices, rooted at its least external vertex, and the gaps in this list occupied by maximal runs of internal vertices. Fix the number s of internal vertices and let k be the number of occupied gaps. Uniform incidence makes the external adjacencies and gap boundaries independent of the internal vertices chosen. Thus each valid specification gives exactly P(s,k) cycles, by reading the internal paths in gap order starting from the root. A cycle with just one external vertex is included by this description (its two boundary requirements cannot both hold for a module). Cycles confined to H satisfy the internal checks directly. All counts therefore weakly decrease, with a strict decrease for triangles.

## Exhaustion

In a strongly connected tournament a vertex of indegree at most two gives a shortcut-free arc on a triangle by the [indegree argument](feedback.md#extension-to-three-deleted-vertices). Edge duality gives the analogous reduction for small outdegree. Hence candidate H has all degrees in each direction at least three. Choose a minimum-outdegree vertex 0, whose outdegree d lies between 3 and floor((n−1)/2). List its out-neighbors first, then its in-neighbors, ordering each group along a directed Hamilton path. Such an ordering exists by inserting each next vertex immediately before the first vertex it beats, or at the end. The program fixes precisely the forced edges from this description, flips all other edges in Gray order, then filters degrees and the shortcut criterion. Every remaining rooted tournament has an encoding. The filters may retain tournaments outside the required class, which is harmless.

Before a profile test, the checker removes duplicate rooted encodings by grouping the non-root vertices by degree and relation to the root, then minimizing the adjacency word over all permutations within each group. Equal words give an explicit rooted isomorphism by identifying positions. All tests are invariant under it.

For each nonempty subset S and endpoint v, the number of directed paths using precisely S and ending at v is the sum over valid penultimate vertices on S minus v, with one for a singleton. Summing over endpoints gives the number h(S) of paths using S. The ordered tuple count on S with k paths is the sum of h(B) times the count on S minus B with k−1 paths, over all nonempty B contained in S. This singles out the first path. The empty tuple has one realization on the empty set. Summing over subsets of size s yields P(s,k). Independent cyclic counts root each cycle at its least vertex. Signed 64-bit integers suffice since any tuple is encoded by a permutation of at most nine distinct vertices and its cut positions; the count for fixed s and k is at most 9! times 256.

Compile and replay in this directory.

```sh
c++ -std=c++17 -O3 module_bound.cpp -o module-check
./module-check 9 > module-replay.local
diff -u module-bound.txt module-replay.local
```

The [transcript](module-bound.txt) records surviving encodings and distinct rooted adjacency words. A failing representative instead prints its outgoing masks to standard error and terminates with exit code one.
