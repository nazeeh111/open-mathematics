# Vertices covered by three facets

**Full result.** Any convex 3-polytope whose vertices lie in the union of at most three true facets has a vertex-only Hamiltonian tetrahedralization. When two of the facets meet, the [single-facet core argument](core.md) proves this directly. The disjoint case is established below. Consequently a counterexample must require at least four facets to cover its vertices.

**Theorem.** Let $A_0,A_1,A_2$ be pairwise disjoint facets of a convex 3-polytope $P$. If every vertex of $P$ belongs to one of them, $P$ has a vertex-only tetrahedralization whose face-adjacency dual has a Hamiltonian path. The three planes may have arbitrary relative orientations. There is no bound on the lengths of the three polygon boundaries.

## The lateral faces

Call the three designated facets bases. Every other facet meets two or three bases. Indeed its vertices occur on the bases, its supporting plane differs from each base plane, and a facet requires three noncollinear vertices. On a given base it meets either one corner or one full side. The intersection is a face of each polygon. Thus, walking around a lateral facet, the vertices belonging to each base occur in one interval of length one or two. An interval of length two is an *advance* on that base. Between intervals lie the cross edges joining vertices of distinct bases.

The graph on lateral facets, joined at cross edges, is connected. Removing the three closed base disks from the sphere leaves a connected open surface. A path in it between interior points of two lateral facets can cross successive edges away from vertices. A facet meeting two bases has two cross edges, both joining the same pair of bases. A facet meeting three has three cross edges, one of each pair type. Write $s,j$ for the numbers of facets of these respective kinds, and $c$ for the number of cross edges. There are as many base edges as there are vertices. Euler's formula therefore gives $c=1+s+j$, while $2c=2s+3j$ by cross-edge incidence. Hence $j=2$.

Call these two lateral facets $U,V$. For each pair of bases $A_i,A_{i+1}$ (indices modulo three) the cross edges of that type form a path in the lateral graph from $U$ to $V$. Every intervening node has degree two, the only ends are the single incident edges at $U,V$, and a separate cycle would disconnect the lateral graph. Call this path an arm and encode its intervening facets in order by their nonempty subsets of advancing bases. The junction facets $U,V$ each have a label which may be any subset of the three bases, including the empty set. In the full facet dual a base is joined to exactly the nodes that advance on it. The two junctions cannot share two distinct true edges, so at most one arm can have zero intervening nodes.

## Reduction and the finite set of lengths

While a base with at least four corners has a vertex of true degree three, delete that vertex. Each step gives a convex 3-polytope whose vertices are still covered by the same three supporting planes. The altered base retains at least three noncollinear corners and the other two are untouched. A Hamiltonian mesh of the smaller hull lifts to the old hull by [degree-three restoration, including the coplanar case](../construction.md#restoring-a-degree-three-vertex-with-coplanar-facets-allowed). We henceforth consider the last hull in this process. Call its triangular bases small and its other bases large.

Across a cross edge, its two incident lateral facets cannot both advance on the same large base. If they did, their two edges on the base would meet at the base endpoint of this cross edge. The vertex link there would already close up with the base facet and the two incident lateral facets, showing degree three. This argument applies also at the ends of arms. Each small base has exactly three advances across the entire sphere.

An arm incident to a small base has at most seven intervening nodes. If both bases are small, at most six advances are available and each node needs one. If only one is small, two consecutive nodes cannot both advance on its large partner. In a word of length $m$, at least $\lfloor m/2\rfloor$ nodes must therefore advance on the small base. For an arm between two large bases with at least two intervening nodes, the word strictly alternates between the two singleton labels. A node with both labels would share a label with any neighbor inside that arm.

Keep all words of length at most seven. Replace a longer even word by six alternating nodes, and a longer odd word by seven, retaining its first and last labels. These changes concern only large bases. Any large base incident to a shortened word keeps at least three advances from that word alone, and any other base keeps all its advances. The ordered words, junction labels, and the graph definition above now give an abstract finite test. The finite test does not require every such shortened graph to be realizable.

## Checked witnesses

The [checker](check.cpp) enumerates $k=0,1,2,3$ small bases, placing them first by relabeling. It generates all words of lengths zero through seven over the three nonempty subsets of each pair. It enforces the consecutive-advance restriction within arms and at each junction, the at-most-one-empty-arm rule, and the advance totals (three for a small base, at least three for every other base after shortening). It does not impose cyclic symmetry to reduce the counts.

One further necessary incidence test is applied **only when all lengths must be exact**. If any arm between two large bases has length six or seven, the checker skips it. Otherwise reconstruct the corners incident to each facet. Around a base, follow one of its arms from $U$ to $V$ and the other back from $V$ to $U$, including each junction once. This is the cyclic order of lateral incidences around the base. One way to see the order is to take a small outer collar of the base on the polyhedral surface. Each cross edge with an endpoint on that base crosses the collar's outer circle once, and the intervening portions of the circle run through the indicated lateral faces. Consecutive advancing facets on this circle give successive edges of the base. Their common corner is incident with the base, both advancing facets and every intervening lateral facet. All vertices are recovered since they belong to exactly one base. Reject any model in which two different facets have more than two common corners or in which having exactly two common corners disagrees with sharing an edge. Both tests are necessary for true facets of a convex polytope.

The first witness sought is a Hamiltonian cycle of the entire facet dual. The second allows a designated base $Q$ to appear more than once in the closed walk, with every other facet visited once and all edges distinct. Removing the visits to $Q$ then gives disjoint paths covering all exterior facets, each endpoint assigned its incident distinct side on $Q$. Each exterior facet can be traversed by an arc between its two used sides. These arcs give a noncrossing pairing of terminals on the exterior disk. The [mixed-facet theorem](../specialization/mixed-facets.md) closes the paths by triangulating $Q$ and supplies a vertex-only Hamiltonian tetrahedralization of the actual hull. An ordinary facet cycle also suffices by the [facet-cycle criterion](../facet-path.md).

The depth-first search starts an ordinary cycle at $U$. For the second test it starts at each candidate $Q$ and permits intermediate returns there. Its search steps follow actual graph edges. It forbids returning to $Q$ immediately after departing it along the same edge. A separate pass checks each returned walk against the adjacency and edge multiplicities and checks the visit count at every required facet.

| Small bases | Exact incidence failures discarded | Ordinary cycles | Additional mixed witnesses |
|---:|---:|---:|---:|
| 0 | 0 | 6,679 | 399 |
| 1 | 448 | 5,686 | 270 |
| 2 | 2,848 | 6,204 | 90 |
| 3 | 20,768 | 16,528 | 0 |

These are labeled finite models. The checker found and verified a witness in all 35,856 models reaching the traversal test. Of those models, 759 used the second test.

## Returning to arbitrary lengths

Consider three consecutive intervening nodes in a shortened alternating arm. Its middle node is a triangle represented once in either witness. It has only one base-side adjacency and its two used edges are distinct. It must therefore use at least one of the two lateral adjacencies within this triple. At that used adjacency insert two new alternating nodes, retaining the labels of both old ends. Replace the one traversal edge by the resulting three consecutive lateral edges. This preserves all visits to old nodes, every terminal contact with a base, and the visit and edge multiplicities. The operation can be repeated on every shortened arm. Since the labels alternate and the first label and parity are fixed, the resulting words agree with the original ones. Thus the actual peeled polytope has a valid facet witness, regardless of whether any intermediate abstract shortening itself described a polytope. Reversing the degree-three deletions completes the proof.

To reproduce the enumeration, run the following commands from the problem directory with a C++20 compiler.

```sh
c++ -O3 -std=c++20 three-bases/check.cpp -o /tmp/three-base-check
/tmp/three-base-check
```

Nazeeh Abdul-Hadi selected the unrestricted existence question and the criterion that a counterexample must exclude every admissible mesh. OpenAI Codex developed this three-facet argument and the finite checker. The proof and enumeration here are outside the current Lean verification.

The [four-base calculation](four-alternating/README.md) extends the result to a tetrahedral arrangement of four disjoint bases with triangular junctions and alternating arms, including empty arms. It also gives a finite sufficient test on at most $24k-46$ nodes for each fixed number $k\ge3$ of disjoint covering facets. A [14-vertex integer example](four-general-obstruction/README.md) defeats the single-subdivided-facet test when junctions can advance on bases, and still has a 16-cell Hamiltonian cone. The general four-base case remains open here.

The [hinged-core extension](hinged-core.md) gives a further sufficient local condition using two adjacent faces containing the noncofacial vertices.
