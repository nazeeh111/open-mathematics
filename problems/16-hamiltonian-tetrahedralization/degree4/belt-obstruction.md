# A limit on visiting successive facet belts in one pass

A degree-three intermediate rim allows the [belt construction](belts.md) to continue from any incoming side under its stated hypotheses. With quadrilateral rims, a single end-to-end traversal can fail, even for horizontal sections of one convex polytope. The following example still admits a 56-cell Hamiltonian vertex tetrahedralization.

For an index j from 0 through 14 put t=j/(15−j) and let n(j) be the rational unit vector ((1−t²)/(1+t²), 2t/(1+t²)). For the other indices set n(j+15)=−n(j). These directions occur in cyclic order and the shift by 15 reverses a ray. Use the following outward normals in consecutive horizontal sections:

| Section | Indices |
|---|---|
| A | 0, 14, 17, 18 |
| B | 0, 13, 19 |
| C | 11, 12, 20, 27 |
| D | 6, 10, 21, 22 |
| E | 1, 9, 23 |

Each row has all cyclic gaps less than 15. The unit disk tangent lines in its directions bound a strictly convex polygon with exactly those outward side normals. The checker scales these polygons about the origin and places them at strictly increasing heights. Both sizes and successive height gaps shrink geometrically, with fully specified rational factors.

For verification, between two sections and in each direction of their combined normal list, interpolate their horizontal support values linearly in height. The associated plane supports the two exposed faces, each a side if its row uses this normal and a vertex otherwise. The checker compares every vertex of every section against that plane with exact rational arithmetic. All other sections lie strictly on its inner side. This recovers all lateral facets indexed in cyclic normal order. The two horizontal end facets complete the hull: each side of every listed facet has a second listed owner, and the complete facet adjacency graph is connected.

The [finite normal-order reduction](parallel-belts.md) describes the search space. Fix the rule in which each lateral belt is visited as a consecutive path, in section order, using the end polygon opposite the apex as the last facet. Within a belt the lateral facets have only cyclic adjacencies. An entry at a lower side and an exit at an upper side therefore require neighboring owners. A quadrilateral owning both sides also allows that transfer, by splitting it into two triangles and opening the cycle across the new diagonal. In the first belt, the two ends of the remaining path after apex deletion neighbor the deleted interval, whose end facets own lower sides. Conversely a lower owner beside a distinct upper owner supplies this exit by choosing the lower vertex opposite their shared cross edge.

Thus in each merged cyclic normal list transfer the set of available lower indices to upper indices adjacent to them, permitting equality after the first belt. For the sequence ABCDE the reachable sets after each belt are {13,19}, {12,20}, {21}, and the empty set. Reversing ABCDE instead reaches {6,10,22}, {11,27}, {0}, and {0}. On the nine-section realization ABCDEDCBA both orientations meet the same obstruction at their fourth belt.

The nine-section polytope has 58 true facets. The [checker](belt-obstruction.py) includes a path through all 54 facets disjoint from corner 0 of section A in their exact geometric incidence graph. It revisits belts and passes through the opposite end facet before finishing. The [polygon strip construction](../facet-path.md) triangulates those facets in order and coning from the indicated corner gives 56 tetrahedra. Run `python3 degree4/belt-obstruction.py` from the problem directory.

Nazeeh Abdul-Hadi specified the unrestricted vertex-only question and required a negative answer to cover every permitted mesh. OpenAI Codex developed the angular example, the supporting-plane checks and the positive path certificate. These are written and computational results outside Lean.
