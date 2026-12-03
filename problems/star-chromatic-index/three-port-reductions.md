# Two reducible configurations at a three-edge cut

**Partial result, 3 December 2026.** Delete one vertex of the Petersen graph or the Heawood graph. Each remaining graph has three vertices of degree two, called its ports. Neither fragment can occur as a subgraph of a minimum-order counterexample to the six-color conjecture. This applies to finite loopless multigraphs, including coincidences among the exterior neighbors of the ports.

There is also a sharp positive result. Start with any nonempty cubic loopless multigraph. Replace every vertex by either fragment and attach its three original incidences to the three ports in any order. The resulting cubic graph has star chromatic index **exactly five**, for every mixture of the two fragments.

The [problem record](https://lefttosolve.com/p/opg-star-chromatic-index-of-cubic-graphs) and the [2026 Halin graph paper](https://doi.org/10.3934/math.2026124) concern the open universal question. We use the characterization of four-colorable simple cubic graphs by cube covers in the [original paper](https://arxiv.org/abs/1011.3376). No priority claim is made for the restricted results here.

## The boundary count

Attach a distinct pendant edge at each port. A prescription is an ordered row (p,a,b) at each port, where p is the pendant color and a,b are the colors of the two internal arms. The three entries in each row are distinct. Colors may recur in other rows. There are 120³ labeled prescriptions with colors 0,…,5. Up to a common color renaming there are 2,700. To obtain these, fix the first row to 012, try both remaining rows among all 120 ordered triples, and rename colors in order of first occurrence.

More generally the counting principle works for any fixed boundary and any number q of colors. Partition the individual edge IDs into classes, forbidding incident IDs in the same class and forbidding both equalities across opposite positions of any four-edge window. If k distinct color names are prescribed, retain only partitions that identify prescribed IDs exactly when their names agree. A retained partition with r additional classes contributes (q−k)(q−k−1)⋯(q−k−r+1), or zero if r exceeds q−k. Every extension induces exactly one partition and one injection on its unnamed classes. This gives an exact zero criterion for a counterexample when the boundary is empty. As a check, K₃,₃ has respectively 24,60,18,1 admissible partitions into 6,7,8,9 classes and none into fewer. It therefore has 17,280 star colorings with six named colors. [Partition replay](pole_counts.py)

**Petersen.** Use the two-element subsets of {0,…,4} in lexicographic order, adjacent when disjoint, and delete ID 0. The ports 7,8,9 respectively have arm neighbors (3,6), (2,5), (1,4). The six remaining edges form a cycle with vertex order 1,5,3,4,2,6. Enumerate every proper star word on this cycle with six named colors. For a prescription, count the words that survive all incident-pair and opposite-pair tests involving the nine fixed incidences. The [exact counter](petersen_pole.py) stores a bit per cycle word and intersects the appropriate masks.

Of the 2,700 boundary types, 2,682 extend directly. For each of the other 18, swapping the two internal colors at one port suffices. Six of those types can be repaired at either of two ports, and twelve at any of the three. In particular one designated port can keep its orientation throughout. The 18 failures reduce to three representatives under pole symmetries and color renaming: 012012324, 012023045 and 012102324, written row by row. Independent enumeration checked the labeled total of 12,960 failures before swapping. The least positive direct count is one. When the best of the original and three single-swap choices is taken, the least count is two.

**Heawood.** View the Heawood graph as the point-line incidence graph of the Fano plane and delete one point. The four lines missing that point form the vertices of a K₄. Their six pairwise intersections are the middle vertices of its once-subdivided edges. Each of the three remaining lines through the deleted point joins the middle vertices on one pair of opposite edges. These lines are the three ports. This identifies the entire graph and its incidences.

Here all ordered boundary types extend directly. A single interior word suffices up to permutations of the four K₄ vertices and an injective relabeling of its five colors into the six-color palette. In lexicographic K₄ edge order, with the half at the smaller endpoint first, the word is **011223243431**. The [checker](heawood_pole.py) applies the 24 vertex orders, fits the labels to each boundary and validates every resulting coloring. Some prescription requires five colors on these twelve half-edges: all 83 normalized proper star patterns using at most four fail on 012034105. The opposite edge pairs, in lexicographic edge-index notation starting at zero, are (0,5), (1,4), (2,3).

## Reinsertion into a six-colored exterior

Cut the attachments and retain a separate pendant copy at each exterior end. Suppose this smaller graph has a star six-coloring. For a port with attachment color p, choose two different internal colors outside p and every other color at its exterior end. There are at least three choices from which to choose the pair. If several exterior ends coincide, the excluded colors include the other attachment colors there. For an absent attachment, use a temporary pendant at the port and discard it at the end.

If the copy is noninduced, only the three ports have degree available, so at most one extra edge joins two of them. Treat it as two stubs of one color p, and give their two ports disjoint pairs from the five colors other than p. The third port is unrestricted by these choices. The fragment has no adjacent ports. This covers all additional internal edges because every other vertex is saturated.

Apply the fragment result, allowing the Petersen swap to permute the chosen pair. Glue each pair of stubs into its final edge. At every join the palettes at its two ends intersect only in that edge's color. Properness follows. A forbidden alternating window could not contain a join internally, since the two flanks would then have equal colors. If the joins in a window are all terminal, replacing them with pendant copies gives a path of the same colors in an already checked piece, also when the original window was a square. This proves the extension. A minimum-order counterexample would color the exterior with its pendant copies, since deletion of 9 or 13 vertices adds at most three new leaves. Hence neither fragment occurs in it.

## Exactly five colors after replacing every vertex

Greedily give each original vertex v a label h(v) in {0,1,2,3} distinct from its neighbors' labels. For each edge uv partition those four labels into two complementary pairs, one containing h(u) at u and the other containing h(v) at v. The endpoint labels differ, so this is always possible independently at every edge. Give all joining edges color 4. At each port prescribe its assigned pair for its internal arms.

At each block all three pairs contain the same label h(v). Renaming h(v) to 0, the remaining labels have multiplicity pattern 111, 112 or 123 after a port permutation and color renaming. Every port permutation is realized by an automorphism: permute the three symbols outside the deleted Petersen pair, or permute the three opposite edge pairs of K₄ via its vertex permutations. Internal arms may exchange places. The following words give the corresponding five-color certificates. Each starts with the three ordered boundary rows and ends with the interior word in the order used above.

| Second labels | Petersen fragment | Heawood fragment |
| --- | --- | --- |
| 111 | 401401401232434 | 401401401122342403043 |
| 112 | 401401402231434 | 401401402132141044332 |
| 123 | 401402403141243 | 401402403123141143023 |

Opposite sides of every join have complementary pairs. The reinsertion argument gives a global star five-coloring. The [replay](pole_counts.py) validates the six certificates by two different graph predicates.

For sharpness, the resulting graph is simple and cubic even when the original had parallel edges: distinct joins use distinct ports. A component containing a Petersen fragment has an odd cycle (for instance vertex IDs 1,5,3,7,6 in cyclic order). It cannot cover the bipartite cube. A component containing a Heawood fragment has a thirteen-vertex shore with exactly three edges leaving it. Such a shore is also impossible in a cube cover, as follows.

For a shore S let nᵢ count its vertices above cube vertex i. Local bijectivity pairs the fibers above each cube edge ij in a matching. Thus the number of edges leaving S is at least the sum of |nᵢ−nⱼ| over cube edges. This sum equals the sum of the cube cut sizes of all positive level sets {i : nᵢ ≥ t}. Any nonempty proper cube cut has size at least three; equality requires a singleton shore or its complement. Indeed on a side of size two, three or four the induced edge count is at most one, two or four, respectively, by simplicity and bipartiteness. With a cut budget of three there can be at most one nonconstant level set, of size one or seven. Consequently |S| is 0,1 or 7 modulo eight. Thirteen is 5 modulo eight. The cube-cover characterization now excludes four colors, establishing the claimed exact index.

## Verification scope

Run `python3 pole_counts.py`, `python3 petersen_pole.py`, `python3 heawood_pole.py` and `lean PetersenPole.lean` in this directory. The Lean file checks explicit positive witnesses for all 273 Petersen orbit representatives by kernel computation, with the actual incidence and four-edge tests. The accompanying orbit generator checks color and vertex symmetries and the coverage of the 2,700 normalized prescriptions. The negative classification, Heawood calculation, general reinsertion proof and cube-cover lower bound have separate finite checks or written proofs. Independent Codex review checked the Petersen counts, boundary identifications and five-color argument.

Nazeeh Abdul-Hadi specified the precise multigraph conjecture and the certificate, verification and publication requirements. OpenAI Codex developed the restricted reductions, constructions, code and reviews. The universal six-color assertion remains unresolved.
