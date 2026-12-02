# Double vertex extension

Every nontransitive tournament of order at most eleven has a strictly cycle-reducing reversal. The [through-ten result](order-ten.md) leaves only a smallest counterexample of order eleven to exclude. The unconditional [order-eleven transcript](eleven-degree-full.txt) records 30,061,247 candidate encodings after the structural filters. Every one had a strictly decreasing reversal incident to the last inserted vertex. The [order-ten control](eleven-degree-ten-control.txt) and [central score-range check](eleven-degree-central.txt) provide additional reproductions at related inputs.

The checker tests potential counterexamples by inserting two distinguished vertices. Its coverage uses the shortcut-free triangle and transitive-neighborhood arguments in [feedback.md](feedback.md).

Work in a minimal counterexample and hence in a strongly connected tournament T. Each vertex has cyclic in- and out-neighborhoods, by the transitive-neighborhood criterion and its dual. Thus every indegree and outdegree is at least three. Let x have minimum outdegree in T, let y have minimum outdegree after deleting x, and delete y as well. The remaining base has n−2 vertices. Single-vertex extension and the [canonical adjacency word](tournament_canonical.hpp) exhaust its isomorphism classes.

Inserting y amounts to specifying its out-neighbor mask. Its outdegree dᵧ lies between two and floor((n−2)/2), since deleting x loses at most one outgoing edge and this degree is minimum in the middle tournament B. Each degree in B is at least dᵧ and at most n−4. Inserting x with out-neighbor set X then gives it degree dₓ from three to the smaller of floor((n−1)/2) and dᵧ+1. A vertex of degree dₓ−1 in B must beat x. A vertex of degree n−4 in B must lose to x. The latter condition preserves minimum indegree three. These restrictions also accommodate a minimum-degree vertex x strictly below every other degree in T.

Three necessary conditions reduce the list of X further.

1. If u → v in B lacks a two-edge shortcut but belongs to a triangle, that triangle persists. The arc must acquire the shortcut u → x → v.
2. If v has transitive out-neighborhood in B it must beat x, and if it has transitive in-neighborhood in B it must lose to x. Otherwise the same neighborhood would remain transitive in T.
3. Both X and its complement in B must induce a directed cycle, since they are the two neighborhoods of x.

For each surviving X, let pᵢⱼ count positive-length simple paths from i to j in B and set the diagonal to zero. The number of cycles through x equals the sum of pᵢⱼ over i in X and j outside X. Hence the change when adding i to X is the sum of row i minus the sum of pᵢⱼ+pⱼᵢ over j in X. When removing i the change has the opposite sign. Any negative change certifies a reducing edge incident to x. Otherwise the program recursively enumerates paths in the full tournament and checks all arcs directly.

## Reusing paths across extensions

Write G for the n−2 vertex base and Y for the out-neighbors of y in G. First compute all endpoint counts of paths starting from each vertex j inside each subset S, including the singleton at j. Choose the first step and recurse in S minus j. Then enumerate each directed path P in G with initial vertex u and last vertex i. On the complement of its vertices, the subset table supplies counts of paths Q from j to v. Adding these counts gives the four-index table K(i,j,u,v) of ordered disjoint pairs P,Q, allowing either path to be a singleton. A prefix P using all vertices contributes zero and may be omitted.

A path from u to v in B that goes through y has the unique decomposition P,y,Q, with i outside Y and j inside Y. Thus the change in that entry of the path matrix on adding y is the sum of the corresponding K(i,j,u,v). Paths beginning at y use a first vertex in Y, and paths ending at y use a last vertex outside Y. These two cases only need the single-path table. The full positive-length path matrix has zero diagonal. All counts fit in signed 32-bit integers: even the number of simple paths from a given vertex in a complete bidirected graph on ten vertices including its singleton is at most 986410, and any K entry counts pairs that concatenate to a distinct ordered list with a distinguished cut at i. With u,i,j,v fixed, the cut is determined by i's position.

Build with `c++ -O3 -std=c++17 eleven-degree-full.cpp -o full`. Run `./full 10 4` or `./full 11 4` for full coverage with four workers. Optional third and fourth integer arguments specify a base stride and whether to compare every used middle path matrix with a separate direct depth-first enumeration. A stride of one gives full coverage. The atomic cursor assigns each selected base to one worker. The summed totals are independent of scheduling.

The fifth integer argument enables a focused order-eleven test. Run `./full 11 4 1 0 1` to enumerate the score range [4,6] with minimum exactly four. In that mode, each eligible base has degrees in [2,6], each middle tournament has degrees in [3,6], and a degree-six vertex in the middle tournament must lose to x. The mask has exactly four vertices, so its complement is automatically of size six. Its old vertices of degree three must all beat x to reach four. Together with the exhaustive regular check, this covers every tournament of order eleven whose in- and outdegrees are at least four.
