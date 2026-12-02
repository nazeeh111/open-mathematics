# Cyclic Cayley tournaments

**Partial computational result.** Every cyclic Cayley tournament of odd order 3 through 19 has an edge reversal strictly reducing its total number of simple directed cycles. The one-vertex tournament is transitive. Even order is impossible because the element of order two would require both orientations or neither.

Write the vertices as residues modulo `n`. Choose a step set containing exactly one of each pair `{d,-d}`. Orient `x → x+d` for every chosen step. These choices exhaust the cyclic Cayley model. Multiplication by a unit gives an isomorphism, so only the least step-set mask in each unit orbit needs testing. No classification of all isomorphisms is needed.

Let P(d) count nonempty simple paths from 0 to d. For the arc 0 → d, the cycles lost are in bijection with paths from d to 0. Translation gives P(−d) such paths. Newly gained cycles correspond to paths from 0 to d avoiding that arc. Exactly one simple path counted by P(d) uses it, the direct one. Deleting or inserting the distinguished arc has no multiplicity even for a cycle counted up to rotation. Thus the signed change in the total is P(d)−1−P(−d). Translations account for every remaining arc.

For each subset S of nonzero residues and each v in S, count paths starting at zero, visiting precisely S thereafter and ending at v. For a singleton, the count is the indicator of 0 → v. Otherwise sum the counts at predecessors u in S minus v for which u → v, on that smaller subset. Deleting the unique last arc proves the recurrence. Summing over S gives P(v). A single endpoint total is bounded by the number of ordered subsets of the other n−2 vertices, at most e(n−2)!, within signed 64-bit range for n ≤ 19.

In the output, the fifth column maximizes over all step sets the minimum signed change among their arcs. A strictly negative value certifies the stated family exclusion. The last column counts unit-orbit representatives admitting a single arc strictly decreasing each cycle count separately, at every length from 3 through n. All representatives pass. The implementation retains the subset cardinality k when summing paths. A path with k vertices after its initial vertex produces a cycle of length k+1, and skipping k=1 omits the direct arc. Compile and replay in this directory with a C++17 compiler.

```sh
c++ -std=c++17 -O3 circulant.cpp -o circulant-run
./circulant-run 19
```

The full output is in [circulant-results.txt](circulant-results.txt).

## Looking for a conflict between lengths

The separate [seeded search](length_obstruction_search.cpp) tests arbitrary labeled tournaments. It enumerates simple paths recursively, retaining the initial vertex, final vertex and path length. It looks for a tournament admitting total descent in which every arc either increases at least one length count or leaves all length counts unchanged. Compile with `c++ -std=c++17 -O3 length_obstruction_search.cpp -o length-search` and run `./length-search`. The [transcript](length-samples.txt) records completed batches. The finite samples give no general lengthwise comparison theorem.
