# A nondecreasing triangle in prime tournaments where every arc has a shortcut

Even when every arc u → v has a two-edge shortcut u → w → v, the edges with nonnegative reversal change can contain a directed triangle. In a 27-vertex prime example, each edge of one triangle raises the total by **60,139,915** when reversed. The starting total is **190,993,844,628,354** cycles. Reversing 0 → 7 removes **44,295,382,748,387** cycles. Of the 351 edges, 84 decrease the count and 267 increase it. The distinguished triangle is the only nontrivial strongly connected component of the nondecreasing arcs. [Full orbit census](score-basin-harden-all.txt) · [Independent interval counts](score-basin-harden-check.txt)

## Construction

Use root vertices i modulo three with i → i+1. Outside the root, take a linearly ordered list of blocks and direct all cross-block edges forward. The list consists of a first six-vertex block, k ordinary three-vertex blocks, and a last six-vertex block. Within an ordinary block the residues form a forward directed triangle, and root i beats exactly residue i.

Each six-vertex block contains two triples, U and V. Orient U forward by one and V backward by one modulo three. In the first block root i beats residues i and i+1 in both triples. Direct Uᵣ → Vₛ exactly when s−r=1 modulo three. In the last block root i beats residue i only in each triple. Direct Uᵣ → Vₛ exactly when s−r belongs to {0,1}. In each case orient the remaining pairs oppositely. Simultaneous cyclic shifts of all residues preserve the tournament. The fixture uses k=4 and labels the root first, followed by the blocks in the order just given. Within each six-vertex block U precedes V.

**Claim.** At every k≥4 this tournament is prime, every arc has a two-edge shortcut, and reversing any one edge of the root triangle increases the total.

For k=1 the construction gives a finite 18-vertex base. The [checker](score-basin-harden.py) verifies a shortcut for every arc and closes every vertex pair under distinguishers. All pair closures give the full vertex set. Indeed, any module containing two vertices must include any vertex distinguishing them; when this closure terminates the resulting set is itself a module. For larger k, the subgraph consisting of the shared root and boundary blocks together with any one ordinary middle block is a copy of that base. Every edge lies in such a copy except those joining distinct middles. Those edges have shortcuts through an in-neighbor of their head in its own triangle. A module meeting any copy in two vertices must contain that entire copy and hence the entire shared part. It then contains every copy. The remaining possibility for a proper module of size at least two would put its vertices in distinct middle blocks. The cyclic successor of its earlier vertex distinguishes that vertex from the later one, forcing a second vertex in the earlier copy. This proves the structural assertions.

These examples also have vertex connectivity exactly three. Testing forward and reverse reachability shows the one-middle base stays strongly connected after any two or fewer vertex deletions. After the same deletions in a larger example, every surviving copy of that base is strongly connected and all copies still share vertices in the root and boundary blocks. Their union is strongly connected. Deleting the three root vertices leaves the exterior blocks in linear order, which separates them. For k=4, the audit checks that the root is the unique three-vertex separator. [Reachability and module audit](score-basin-harden-audit.txt)

The signed reversal change of each root arc is

$$\frac{645215+90k+(4277808k-14675630)10^k}{405}.$$

To count it, cut cycles at the distinguished arc and take the forward-minus-reverse number of simple paths between its endpoints, subtracting the forward direct arc. Paths either avoid the third root vertex or break there into two disjoint exterior path slots. For each slot, use statuses unused, open, finished, as in the [three-vertex boundary transfer](score-basin-W.md). Only the initialization and terminal evaluation change.

For the initial boundary enumerate all directed paths in its six vertices. A slot initially unused can stay unused via the empty choice. It can become open by taking a path whose first vertex is beaten by its root source and can finish immediately if the last vertex beats its root target. For the last boundary, a finished slot stays finished via the empty choice; an open slot needs a nonempty path ending at an eligible vertex; an unused slot needs both eligible endpoints or a direct root arc. For two slots impose disjointness of the chosen subsets. These are precisely the initial row and final column used in the [boundary calculation](score-basin-harden.py).

The middle transfer matrix stays fixed. As proved in the preceding transfer argument, after including the constant subtraction its characteristic polynomial is (z−1)¹³(z−10)¹⁰(z−31)². Thus the output sequence satisfies this order-25 recurrence, and so does the displayed expression, which is a linear combination of 1, k, 10ᵏ and k10ᵏ. The integer computation checks the identity on k=0,…,24. This establishes it for all k. Its two summands in the numerator are positive for k≥4.

## Recount and search scope

The [independent interval calculation](score-basin-harden-check.py) chooses the first and last occupied exterior block for each slot. A slot takes a nonempty path in each boundary of its interval, an optional path strictly inside the interval, and nothing elsewhere. Both endpoints are checked if they belong to the same block. Multiplying the numbers of disjoint choices within the blocks and summing over intervals gives the count. Cycles touching the root are anchored at their least root vertex, and cycles missing the root lie inside one exterior block. This gives the original total and directly verifies the changes on the root triangle and four incident exterior edges.

For every edge u → v, the [full endpoint calculation](score-basin-harden-all.cpp) enumerates the ordered subset of root vertices that a path visits between its endpoints. This leaves at most four exterior slots. An exterior endpoint pins the first or last exterior vertex of its slot. Within each block, a subset calculation counts all disjoint realizations for all slots consistent with their transitions. Threefold rotation identifies each output line with an orbit of three arcs. The output lists tail, head, forward paths including the direct edge, return paths, and the signed change. Signed 128-bit arithmetic suffices: an ordered tuple of at most four disjoint exterior paths is encoded by a word of distinct exterior vertices and at most three interior boundaries with possible empty slots. Even e·27!·28⁴ is below 2¹²⁷. The [audit](score-basin-harden-audit.py) expands the 117 rows, checks the reversal arithmetic, counts every edge's shortcuts, tests all pair closures, and computes the strongly connected components. All six vertices in the first block are sources of the nondecreasing graph. All six in the last block are sinks.

In the bounded search, each boundary consists of two triples with a common order-three symmetry. Enumerate the two directions on each internal triangle and all eight offset masks between the triples. For each root-to-triple mask choose 0, 1, 3 or 7, representatives up to independently rotating each triple's labels. Choices differing by other isomorphisms may occur. Filter boundary-internal modules and missing local shortcuts, retaining 72 templates per boundary. Test the whole tournament for every nonnegative root-edge candidate. With one, two or three ordinary middles there were no prime, all-shortcut candidates passing the root-edge test. Four middles gave 100 parameter pairs. In all 100, the nondecreasing graph has six sources, six sinks and largest strongly connected component size three. [Search transcript](score-basin-harden.txt) · [Neighborhood census](score-basin-harden-neighborhood.txt)

Run these commands from the problem directory.

```sh
python3 score-basin-harden.py cases.local | diff - score-basin-harden.txt
python3 score-basin-harden-check.py | diff - score-basin-harden-check.txt
c++ -std=c++17 -O3 score-basin-harden-all.cpp -o score-basin-harden-all.local
./score-basin-harden-all.local < score-basin-harden-check.txt | diff - score-basin-harden-all.txt
python3 score-basin-harden-audit.py | diff - score-basin-harden-audit.txt
python3 score-basin-harden-audit.py cases.local ./score-basin-harden-all.local | diff - score-basin-harden-neighborhood.txt
```
