# Four colors on subdivisions and six across a vertex partition

**Partial results, 3 December 2026.** Subdividing every edge of a nonempty simple cubic bipartite graph exactly once gives a graph of star chromatic index **exactly four**. The same proof allows distinct parallel edges whenever the cubic bipartite graph has a perfect matching whose complement has no two-cycle. Independently, four colors suffice when every edge of an arbitrary subcubic graph is replaced by a path of length at least three. These bounds yield sufficient six-color conditions on a subcubic multigraph itself, as described below.

The [problem record](https://lefttosolve.com/p/opg-star-chromatic-index-of-cubic-graphs) continues to list the universal conjecture as open. The [Halin paper](https://doi.org/10.3934/math.2026124) addresses a restricted family. Casselgren, Granholm and Raspaud give an upper bound of five for bipartite graphs with degree bounds two and three on the respective parts (Theorem 2.8). Our four-color construction adds a hypothesis on the graph obtained by suppressing the subdivision vertices. No priority claim is made. [Paper](https://arxiv.org/abs/1912.02467)

## One subdivision on each edge

Call the original vertices hubs. Each original edge uv has its own new subdivision vertex and two half-edges. Write A for the color at u and B for the color at v. The following conditions suffice.

1. At each hub the incident half-edge colors are distinct, and on each subdivided edge the two colors are different.
2. On each subdivided edge, either A is missing at v or B is missing at u.
3. At a hub, no two arms read (a,b) and (b,a) in the outward direction.

A four-edge window with a hub as its middle vertex is ruled out by condition 3. With a subdivision vertex in the middle it would require both endpoint hubs to have the other end's color, contrary to condition 2. This covers simple paths and four-cycles, including a square obtained by subdividing parallel edges.

Let the original cubic graph have bipartition U,V. Fix a perfect matching M with no two-cycle in its complement F. In the simple case a perfect matching exists by Hall's theorem, since the three edges at each vertex on one side can meet at most three times at each neighbor. Orient each F-cycle cyclically. Its vertices alternate between U and V. Give the V-vertices labels h from 0,1,2 with consecutive V-vertices around each cycle labeled differently. Projecting a cycle of length four yields just two V-vertices that must differ. Every longer cycle of V-vertices also admits this labeling.

For an oriented F-segment v,u,w with v,w in V, put a=h(v), b=h(w), and let c be the third label.

* At u give the two F-incidences toward v and w colors a and b. Give its M-incidence color c.
* At v give the outgoing F-incidence color c and the incoming F-incidence color b. Give its M-incidence color 3. Each v is the start of one such segment, so this assigns both its F-colors exactly once.

Every u sees 0,1,2, and every v sees the three colors other than h(v). On each F-edge the color at the U-end is missing at the V-end. On every M-edge color 3 at the V-end is missing at the U-end. This proves conditions 1 and 2. At v a reciprocal pair is impossible since each ordinary arm has far color h(v), absent at v, and there is only one matching arm. At u the matching arm has far color 3, absent at u. The other two arms start with a and b. The far color of the arm toward v is c, distinct from b, excluding reciprocity. This proves condition 3.

For the lower bound suppose only three colors were available. Take a subdivided edge between distinct cubic hubs and name its colors a,b in order. At its first hub there must be another half-edge of color b, and at its second hub another of color a. These four edges form an alternating path or a square if the two exterior subdivision vertices coincide. Thus four is sharp. A triple parallel edge shows why multiplicities matter: its once-subdivision is K₂,₃. With four colors the two cubic hubs each use three colors. For each of the three subdivided edges, the same lower-bound argument requires one of its half-edges to have the color missing at the opposite hub. Each hub can supply that color on at most one incidence, leaving at least one of the three edges unprotected.

The upper bound also holds for the once-subdivision of every **simple bipartite subcubic** graph by restriction. To complete to a simple cubic bipartite graph, take two copies with the sides swapped in the second copy. Join each deficient vertex to its own counterpart by one edge. The deficit of each deficient vertex drops by one. After at most three repetitions the graph is cubic and the original survives as a subgraph.

## Arbitrary thread lengths of at least three

A thread is a path replacing one edge, with new internal vertices of degree two. A thread may return to its starting hub with distinct end incidences. At each hub assign different first colors from 0,1,2 to its incidences. Orient each thread arbitrarily, write a,b for its first colors at the two ends and choose its word by length:

| Length | Word in the chosen orientation |
| --- | --- |
| 3 | a,3,b |
| 4 | a,3,(b+1 mod 3),b |
| 5 | a,3,x,3,b with x in 0,1,2 distinct from a,b |
| at least 6 | a,3, a prefix of 012012… of length L−4, 3,b |

Every word is proper and its internal four-edge windows use three or more colors. At a hub the second color of an arm with first color i is either 3 or i+1 modulo three. Reciprocal pairs cannot occur, since the successor permutation has no two-cycle. This checks windows using two edges on either side of a hub. For a window using one edge on one side and three on the other, the second color of the longer arm is normally 3 and differs from every first color at the hub. The only exception is the reverse of a length-four thread, whose first and third colors are b and 3 and therefore differ. No window can have two distinct internal hubs because each thread has length at least three. Threads with a free end can be padded to length three and then restricted.

## Mixing short and long threads

Four colors still suffice if every thread has length two or at least six, and the graph formed by just the length-two threads **after suppression** is simple and bipartite. Long threads can connect arbitrary pairs of hubs, including two incidences at the same hub.

Keep the hubs, including isolated ones, and complete the short-edge skeleton to a simple cubic bipartite graph as above. Use distinct completion incidences at each hub as stand-ins for its long threads. Color the once-subdivision of that completion. Each long thread now has a prescribed outward pair at each end. Preserve the pairs and choose a word with three different colors in each terminal triple and with every four-edge window star. All such boundary pairs can be joined at lengths 6, 7 and 8. For a finite check normalize the first pair to 01, try the twelve ordered distinct last pairs, and enumerate the two, three or four unspecified middle symbols. The replay checks all these cases. To add three to the length prepend a,b,x before a word starting a,b, with x distinct from a,b. The junction contains a,b,x,a,b followed by a symbol distinct from a,b, so the extended word again meets the conditions. Length five cannot support this unrestricted boundary rule: for boundary pairs 01 and 23 its middle symbol would have to avoid all four colors.

At a hub the unchanged pairs preserve both properness and all two-plus-two windows. A window with three edges of a long thread at one end is safe by its terminal triple. If a window crosses a short thread, the color on a neighboring long thread's first edge is exactly that of its stand-in. A window involving only short threads was already checked. These observations exhaust the windows, including two long end edges on opposite sides of a short thread.

## Consequence for the six-color conjecture

Partition the vertices of the original multigraph into two parts so that the edges with both ends in one part form a matching in their union. Consider the graph of edges crossing between parts. If its components with degree-three vertices have either of the two thread descriptions above, the original graph admits a star six-edge-coloring. The once-subdivision construction applies as well whenever its stated matching hypothesis holds. Components of crossing degree at most two are paths and even cycles, including parallel two-cycles, and take at most three colors. Give the internal matching edges a private color for each vertex part. In a mixed alternating four-edge window the two internal edges would have the same private color but be separated by an edge that crosses between parts. This is impossible. [Gluing lemma and even-cycle words](square-factor.md)

The Heawood graph illustrates the long-thread criterion. Label its parts 0,…,6 and 7,…,13 with incidences i to 7+(i+d mod 7) for d=0,1,3. Assign bits 00001110111100 in that vertex order. The six internal edges form a matching. In the crossing graph hubs 1 and 10 are joined by three length-three threads; the remaining component is a six-cycle. This recovers a known six-colorable example. The partition hypothesis itself is substantive. For K₃,₃, one original side has two vertices sharing a bit, forcing every vertex opposite to use the other bit. Then the first side is uniform too. Its crossing graph is all of K₃,₃ and fails the thread hypothesis.

## Verification

Run `python3 subdivision_threads.py` and `lean SubdivisionPorts.lean` in this directory. The Python constructors keep parallel copies separate and check their fixtures against two edge-coloring predicates. Lean verifies the general half-edge criteria and the three-color obstruction from explicit edge incidences, without placeholders or native evaluation. The construction of the cycle labels, the mixed-length gluing argument and the existence of a suitable partition for other graphs are outside the Lean proof. Independent Codex review checked the once-subdivision proof, the two four-edge window types and the lower bound. Nazeeh Abdul-Hadi specified the multigraph problem, evidence requirements and publication conditions. OpenAI Codex derived the constructions and produced the checks.
