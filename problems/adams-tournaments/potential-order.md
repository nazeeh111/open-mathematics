# Acyclicity of the arcs with nondecreasing reversal cost

For an arc u → v, call its change the total simple directed cycle count after reversal minus its original value. Let W contain exactly the arcs with change at least zero. A strict vertex ordering agreeing with all arcs of W exists if and only if W is acyclic. Equivalently, every directed cycle of the original tournament contains a strictly decreasing arc. This is a sufficient condition for Ádám's tournament conjecture. The arguments below verify it in a class of unbounded order and in several finite searches. Subsequent [counterexamples](score-basin-harden.md) disprove the ordering property, even in prime, 3-strong tournaments where every arc has a shortcut. The unrestricted Ádám conjecture remains open.

## One vertex away from a transitive tournament

**Theorem.** If deleting a vertex x leaves a transitive tournament, W is acyclic. Thus one can order all vertices so that reversing any backward arc strictly decreases the total.

Write 1,…,m for the remaining vertices in transitive order. Put O = {i : x → i} and I = {i : i → x}. Define

$$A_i=\sum_{h<i,\ h\in O}2^{i-h-1},\qquad B_i=\sum_{j>i,\ j\in I}2^{j-i-1}.$$

An indirect simple path from x to i starts by visiting h in O, then any increasing subsequence of the vertices strictly between h and i, then i. This gives exactly Aᵢ paths. In the opposite direction the last vertex before x belongs to I, giving Bᵢ paths. A cycle involving the reversed pair has a unique representation starting just after that arc. All other cycles cancel. Thus the change at x → i equals Aᵢ − Bᵢ, and the change at i → x equals Bᵢ − Aᵢ.

The sequences satisfy

$$A_{i+1}=2A_i+\mathbf{1}_{i\in O},\qquad B_i=2B_{i+1}+\mathbf{1}_{i+1\in I}.$$

Suppose both x → i and j → x belong to W with i < j. Then Aⱼ > Aᵢ since i belongs to O. Monotonicity gives Bᵢ ≥ Bⱼ. The required signs give Aᵢ ≥ Bᵢ and Bⱼ ≥ Aⱼ, a contradiction. Therefore every weakly nondecreasing arc entering x comes from a lower index than every weakly nondecreasing arc leaving x. Insert x between these two sets (allow either set to be empty), keeping the chain in its original order. Every arc of W now points forward. This proof also gives the exact sign of each incident reversal using two linear passes and integer arithmetic.

## General small tournaments

[The order checker](potential_order.cpp) takes one representative of each type on n−1 vertices and appends a vertex with each possible out-neighbor set. Every n-vertex tournament appears by this procedure up to relabeling. For a chosen minimum-outdegree root it orders the other vertices by their outdegree and their relation to that root, and minimizes the triangular adjacency word over permutations inside each tied cell. Taking the minimum over eligible roots gives an isomorphism invariant. Conversely equal words specify identical adjacency matrices in those orders, so distinct types cannot collide.

A depth-first enumeration counts all positive-length simple paths from each start to each end. For u → v, W contains that arc precisely if P(u,v) > P(v,u): the forward count includes the direct arc, and the change is P(u,v)−1−P(v,u). Repeatedly removing sinks checks acyclicity. An actual directed cycle survives every removal. A nonempty finite digraph without sinks has a directed cycle. The checker stops at the first failure and reports the tournament. The [saved counts](potential-order.txt) record the number of distinct isomorphism classes tested at each completed order.

## An automorphism of order three

Suppose an order-three automorphism acts in t triples covering all vertices. Each orbit is itself a directed triangle. If its internal arc had nonnegative change, the other two arcs of that triangle would have the same change. The [orbit checker](potential_triangle.cpp) examines a distinguished orbit in every such action through t = 4. It returns a strictly negative change in every model, with largest value −1. The [counts](potential-triangle.txt) distinguish canonical descriptions of the action with distinguished orbit, which can include several descriptions of the same underlying tournament.

Identify each orbit with residues modulo three so the automorphism adds one in each orbit. Choose the generator or its inverse so the distinguished orbit has forward arcs. For two distinct orbits all their incidences are determined by a three-bit set of offsets. Changing the origin in each remaining orbit rotates its offsets from the root orbit. Thus the root masks reduce to 0, 1, 3, 7. Sort the remaining orbits by this mask and their internal direction. Enumerating all remaining masks covers all possibilities. Additional permutations of equal types and shifts preserving their root masks are actual changes of labels, so retaining a least word under these operations loses no configuration.

On the distinguished orbit label its three vertices 0,1,2 with 0 → 1. Translation takes paths from 1 to 0 to paths from 0 to 2. Hence the change at 0 → 1 is P(0,1)−1−P(0,2). For each subset of nonzero vertices and final vertex in that subset, the code sums over allowed penultimate vertices on the smaller subset, starting with the direct singleton paths. At order 12 each endpoint count is bounded by the sum of ordered subsets of the other ten vertices, less than ten million.

## Nonabelian Cayley example family

Use the group of order 21 on pairs (i,j) in Z/7 × Z/3 with multiplication (i,j)(k,l) = (i+2ʲk,j+l). For each inverse pair choose one element for a step set S, giving 1,024 labeled Cayley models. Write g → gs for s in S. The transformations (i,j) ↦ (ri+(2ʲ−1)a,j), r nonzero modulo seven and a arbitrary modulo seven, preserve multiplication and are bijections. Enumerating one step set per orbit of these 42 transformations covers all 1,024 models.

The [Cayley checker](potential_cayley.cpp) sums paths from the identity to each endpoint by the same subset recurrence. For s in S, left translation by s⁻¹ shows that the reversal change at the identity arc with step s is P(s)−1−P(s⁻¹). All other arcs with that step are translates. The largest possible endpoint count is bounded by the sum of ordered subsets of 19 vertices, less than 2⁶³. Every arc in every model strictly decreases the total. The largest signed change over all steps and models is −354,433,962,607. [Results](potential-cayley.txt)

To replay from the problem directory:

```sh
c++ -O3 -std=c++17 potential_order.cpp -o potential-order.local
./potential-order.local 9 | diff - potential-order.txt
c++ -O3 -std=c++17 potential_triangle.cpp -o potential-triangle.local
./potential-triangle.local | diff - potential-triangle.txt
c++ -O3 -std=c++17 potential_cayley.cpp -o potential-cayley.local
./potential-cayley.local | diff - potential-cayley.txt
```
