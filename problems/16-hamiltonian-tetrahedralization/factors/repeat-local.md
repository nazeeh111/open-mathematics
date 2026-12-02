# Removing a repeated cell from a closed spanning trail

Let $H$ be the connected spanning even subgraph used by a closed trail in the face-adjacency dual of a vertex tetrahedralization with more than one cell. Every degree is two or four. In cyclic order an Euler circuit visits each degree-four cell twice and every other cell once. The [insertion theorem](collapsible.md) supplies such meshes in general position. This test determines exactly what a specified legal geometric flip can do with all selected adjacencies outside its region retained, including all transitions between the region and its exterior.

## A repeated cell beside a singly visited cell

Let $A,B$ be neighboring cells with used degrees four and two. Their common dual edge is used because all four faces of $A$ give used adjacencies. Suppose their common triangle permits a strict $2\to3$ flip. The three edges of that triangle label the new cells $1,2,3$, which are pairwise adjacent. An exterior transition of $A$ or $B$ transfers to the new cell labeled by the edge where its old contact face meets the flipped triangle. Write $A_i$ for each exterior contact of $A$. Name the labels so that $B_1$ is the sole exterior contact of $B$.

Delete $A,B$ and their incident edges from $H$. For each resulting connected component record its set of former contacts. These sets partition the four ports $A_1,A_2,A_3,B_1$. Each set is nonempty by connectivity of $H$, and has even size by summing the old degrees in the component. The four ports may terminate at fewer than four distinct exterior cells. They are counted as individual edges.

**Exact criterion.** A connected spanning even support with one fewer repeated visit and all exterior transitions as specified exists after the flip if and only if no exterior component has precisely $\{A_1,B_1\}$ as its contact set. Equivalently, the partition into exterior components differs from $\{\{A_1,B_1\},\{A_2,A_3\}\}$.

Indeed the new cells have exterior degrees $(2,1,1)$. To make all three final degrees two requires using just the internal edge $23$. Thus the first pair of ports joins at cell 1 and the other pair joins through cells 2 and 3. These two joins connect the exterior exactly unless its two components already pair these same ports. This proves both necessity and sufficiency. In the exceptional case the even-degree alternative uses $12,13$ and connects every port. It visits cell 1 twice, preserving the old number of repeated cells. These are the two possible spanning even fills with the prescribed exterior.

The argument uses components of the selected support. Extra dual adjacencies may permit other spanning trails. In particular the criterion can be applied after choosing a different Eulerian edge set. Changing the Euler circuit within the same edge set leaves the test unchanged.

## Two neighboring repeated cells

If $A,B$ both have used degree four, their six exterior ports are $A_i,B_i$ for $1\le i\le3$. All three new cells have exterior degree two. Parity permits either no internal edges or the entire internal triangle. Omitting them pairs $A_i$ with $B_i$ at cell $i$. This saves both repeat visits exactly when **no exterior component has precisely one such pair as its entire set of contacts**.

For necessity that component and its paired new cell would be isolated. For sufficiency, if the paired graph were disconnected, one component would use at most one of the three new cells. It must use a new cell because every exterior component has contacts. Its two ports then account for precisely one exterior component, since each nonempty contact set has even size. When this obstruction occurs, the unique connected even fill uses the full triangle and all three new cells have degree four. The fixed-exterior repeat count increases by one.

The reverse operation has a complementary sufficient test. If a strict $3\to2$ flip removes three degree-four cells, then both replacement cells have three used exterior ports. Select their joining edge. Each is now degree four, all exterior components are joined, and the repeat count decreases from three to two.

## From a closed trail to a Hamiltonian path

A connected spanning even support with exactly one repeated cell $A$ already contains a Hamiltonian path. Deleting $A$ leaves two disjoint paths. Traverse the first to $A$ and the second away from $A$, choosing the endpoints adjacent to $A$ at the joins.

With exactly two repeated cells $A,B$, the support itself contains a Hamiltonian path precisely when $AB$ is an edge. To see this, suppress the degree-two chains between visits to $A,B$. There are either four $A$–$B$ chains, or two $A$–$B$ chains and one closed chain based at each of $A,B$. Degree four, parity and connectivity give these two possibilities. The dual is a simple graph. Every closed chain has private vertices, and at most one $A$–$B$ chain has no private vertices. If $AB$ is absent, deleting $A,B$ leaves four nonempty components. A Hamiltonian path split at two vertices has at most three nonempty intervals. If $AB$ is present, omit that direct edge. In the four-chain case traverse the private vertices of the first remaining chain up to $A$, the whole second chain from $A$ to $B$, then the private vertices of the third away from $B$. In the two-chain case begin in the loop at $A$, traverse the nontrivial $A$–$B$ chain, and finish in the loop at $B$.

Consequently, if the two repeated cells have four nontrivial chains between them, **any strict forward flip incident to either repeated cell gives a Hamiltonian mesh**. Its neighbor is singly visited. The exterior in the four-port test is connected, since removing one repeated cell and the first neighbor on one of its chains leaves all surviving chain tails connected at the other repeated cell. The test eliminates one repeat, and the one-repeat argument supplies the Hamiltonian path. This uses the original vertices only. For an arbitrary closed trail there can be more repeats, and a strictly flippable incident face need not exist. The [forward-sink family](trail-sink.md) demonstrates the latter obstruction in general position.

There is a uniform geometric example where the fixed-exterior criterion precludes a decrease in a **closed** support yet the flipped dual admits a **Hamiltonian path**. Use the [eight strict-convex-position labels](trail-sink.json) with original cells
```text
0134  0135  0146  0234  0246  0267  1345  2467.
```
The full dual is even, with two nonadjacent degree-four cells 0134 and 0246. Flip 0246 with 0146 into 0124, 1246 and 0126. The exterior contacts at label 0124 terminate in 0134 and 0234, and these belong to the same exterior component, which has only those two contacts. Hence a connected closed support retaining all exterior transitions must still have a repeat locally. The following open order does visit every new cell once:
```text
0135  1345  0134  0234  0124  1246  2467  0267  0126.
```
The checker confirms membership of the initial mesh in exact unrestricted enumeration, strict flip legality and Hamiltonicity of the new dual.

Run `python3 repeat_local.py` in this directory. The checker generates every partition into nonempty even exterior contact sets and all eight internal edge selections. It compares their actual connectivity, parities and degree-four counts to the criteria above. Of the four possible four-port partitions, three admit the repeat-free local fill. Of the 31 six-port partitions, 21 do. These are counts of abstract exterior partitions; geometric flip legality is an input to the theorem.

Nazeeh Abdul-Hadi selected the unrestricted question and the original-vertex requirement. OpenAI Codex derived the local criteria and the finite checks. The universal existence problem remains open. [Open Problems Project](https://topp.openproblem.net/p29)
