# A minimum-outdegree vertex can have no decreasing reversal

Take three nonempty tournaments A, B, C and direct all cross-edges A → B → C → A. Add x with x → A and B,C → x. The following choices obstruct a proof requiring a decreasing edge at a vertex of positive minimum outdegree. Each example still satisfies Ádám's tournament conjecture.

* At order 20, take A to be the clockwise tournament on seven residues with steps 1,2,3. Take B and C transitive of sizes four and eight. The pivot x has degree seven, the minimum. Reversing any of its 19 incident edges preserves or increases the total. The tournament has 297,337,289,140 cycles. Of its 190 edges, 73 decrease the count, 11 preserve it, and 106 increase it. Reversing 10 → 11 removes 58,077,675,467 cycles. Labels list A, B, C, x in this order and use the forward order inside each transitive block. [Every reversal, up to the stated symmetries](min-pivot-search-20.txt)
* At order 22, take A to be three directed triangles themselves joined cyclically. Take B and C to be clockwise tournaments on five and seven residues. The minimum degree is nine, attained at x and throughout A. **Every** incident reversal at x strictly increases the count. The 147 decreasing edges comprise all internal edges and all edges from A to B and B to C. The 84 increasing edges are exactly C → A, B → x, C → x and x → A. [Full recount](min-pivot-search-recount.txt)
* At order 35, take A to be clockwise on 13 vertices, and B to be the first eight vertices of the clockwise tournament on nine. Let C consist of a transitive sequence of ten vertices all beating the three vertices of a directed triangle. Now x is the **unique** minimum-outdegree vertex, of degree 13. Every incident reversal strictly increases the total. The smallest increase, attained on each edge x → A, is 10,263,909,720,616,104,693,702,270 cycles. A consecutive arc of A has no two-edge shortcut in A, hence none outside A by homogeneity. It lies on a triangle, so the [shortcut injection](structure.md) supplies a decreasing reversal elsewhere. [Exact incident changes](min-pivot-search-cert.txt)

The 20- and 22-vertex examples have acyclic subgraphs of nondecreasing arcs. The [audit](min-pivot-search-audit.py) expands each orbit row, checks its multiplicity, and topologically sorts this subgraph. Thus the minimum-degree and acyclic-ordering questions can be distinguished by testing the same fixtures.

## Counting

The [direct cycle checker](min-pivot-search-recount.cpp) recomputes the entire cycle count on the original tournament and each representative reversed tournament of orders 20 and 22. Its path states retain the least cycle vertex r, the higher vertices already visited and the current endpoint. The count on any set of size at least two above r sums over its admissible penultimate vertices. Singleton states are weighted by the arc out of r. A closing arc to r contributes exactly once per cycle. For these orders every partial count fits in signed 64-bit arithmetic. A path with fixed endpoints and fixed support has at most 20! orders. At cycle length k, at most (22)ₖ/(k·2^⌊k/2⌋) cycles are possible, because independently exchanging the two vertices in each of the first ⌊k/2⌋ disjoint consecutive pairs allows only one orientation per pair. Summing the integer bounds gives 131,665,761,938,795,861.

Cyclic shifts of a clockwise block identify its edges at each fixed step. In the nine-vertex block of the second example, cyclic shifts within each triangle and rotation of the three triangles identify all internal edges of each of its two types. Independent block automorphisms identify the cross-edges with the same endpoint types. Transitive-block vertices remain separately labeled in the census. The audit checks that the stated orbit sizes sum to all unordered pairs.

For the [second implementation](min-pivot-search-cert.py), let h_D(k) count ordered tuples of k disjoint nonempty paths in block D. Put h_D(0)=1 and h_D(k)=0 for k>|D|. Paths in the tournament with x deleted follow a sequence of maximal block runs advancing cyclically. A particular run sequence with visit counts i,j,k admits h_A(i)h_B(j)h_C(k) expansions. To pin the initial vertex v, use the number of path tuples in its block with the first path starting at v. For a pinned final vertex, use tuples whose last path ends at v. The code computes these profiles by subset recursion, pinning one path and summing all tuples on subsets of its complement. Single-vertex paths are removed from endpoint totals with identical initial and final vertices. The [pivot cut identity](pivot-cut.md) then gives every reversal change at x. This computation agrees with the direct census for every pivot edge of the order-20 example.

## Infinitely many unique minimum-degree obstructions

Keep A and B from the 35-vertex example fixed, with a=13 and b=8, and allow an arbitrary sufficiently large block C. The conclusion holds for every such C with minimum internal outdegree at least one. For unrestricted C all incident changes are nonnegative. The minimum vertex remains unique: the degrees in A are 14, those in B grow with |C|, and every vertex of C beats A and x.

To prove the sign, abbreviate h_A(i),h_B(i),h_C(i) by Aᵢ,Bᵢ,Cᵢ. The total change over all a edges x → A is the number of paths with both endpoints in A minus the number from A to B or C, calculated in the tournament with x deleted. Sorting paths by their starting block, ending block and number of runs gives

$$-a+\sum_{k\ge0} \left(A_{k+1}B_kC_k - A_{k+1}B_{k+1}C_k - A_{k+1}B_{k+1}C_{k+1}\right).$$

The first term subtracts the a singleton paths. The coefficient of C_b in this expression is B_b(A_(b+1)−A_b). All other terms involve only C_j for j<b, or the fixed constant. Here B_b=b!, A₈=379,174,199,040 and A₉=385,697,894,400. In particular, the coefficient is strictly positive. The [splitting inequality](transitive-substitution.md#an-arbitrarily-oriented-large-module) gives C_(j+1)/C_j ≥ (|C|−j)/(j+1). Hence C_j/C_b tends to zero for each fixed j<b, uniformly in the internal orientations of C. For large enough C the sum is positive, and cyclic symmetry of A gives the same sign for every x → A edge.

For a fixed vertex v in B, deleting x shows that the lost cycles on reversing v → x are counted by paths from A to v. Each such path makes at most b−1 visits to C, since it ends in B. The count is bounded by a fixed constant times the sum of C_j for j<b. Gained cycles include all paths from v to C making b visits to C. Select the b singleton visits to B starting with v, order the others in (b−1)! ways, and choose the b−1 disjoint return runs through A. These paths alone contribute (b−1)! A_(b−1) C_b. The latter dominates the loss.

Finally, C together with x is a module in which x is a sink. For any v in C, a destroyed cycle containing v → x maps to a gained cycle by exchanging the consecutive vertices v,x. Its predecessor beats x and its successor is in A, hence is beaten by v. A newly gained triangle internal to this module is missed by the injection whenever v has an out-neighbor in C. This proves the asserted weak and strict versions.

If C is a sufficiently large regular tournament, x also uniquely minimizes the smaller of indegree and outdegree. Its outdegree is 13. Every vertex of B receives 13 arcs from A and at least three from B. Every vertex of A receives all arcs from C, and a vertex of C receives at least (|C|−1)/2 internal arcs. These indegrees, as well as the other outdegrees established above, exceed 13 for sufficiently large |C|. Thus selecting the least degree across both orientations still need not give an incident descent.

## Reproduction

Run in this folder.

```sh
c++ -O3 -std=c++17 min-pivot-search-recount.cpp -o min-pivot-search-recount.local
./min-pivot-search-recount.local 20 | diff - min-pivot-search-20.txt
./min-pivot-search-recount.local | diff - min-pivot-search-recount.txt
python3 min-pivot-search-audit.py
python3 min-pivot-search-cert.py | diff - min-pivot-search-cert.txt
```

A separate bounded annealing run fixed the pivot and its outdegree, varying one arc or reversing a directed triangle of the remaining tournament. Every accepted orientation obeyed the minimum-degree inequalities. Its [transcript](min-pivot-search.txt) records order, degree, eligible evaluations, the best minimum relative change, the number of descending incident edges there, and outgoing masks. The block construction above supplied the obstructions. To replay row n,d, compile [the search](min-pivot-search.cpp) with C++17 and optimization and run it with arguments n, d, 5, 400, 169901.
