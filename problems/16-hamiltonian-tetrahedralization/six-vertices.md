# Six or seven vertices meeting every facet exactly once

**Theorem.** If a set of six or seven vertices of a convex 3-polytope meets each true facet exactly once, the polytope admits a Hamiltonian vertex tetrahedralization coned from a member of that set. The smaller cardinalities are covered by the [four-](four-vertices.md) and [five-vertex](five-vertices.md) proofs.

As in the five-vertex proof, fan each facet from its unique selected vertex. The incident boundary triangles at each selected vertex form a cyclic row. Contracting their disjoint dual face disks gives a two-connected loopless sphere map, with an edge for each contact between two rows. At each end of an edge there is one triangle. Its dual neighbors are its two cyclic neighbors in the row and its partner across that contact. Delete one row. If the remaining triangles admit a spanning path, coning them from the omitted vertex gives a positive face-to-face tetrahedralization with that path: the remaining triangles tile precisely the true facets avoiding the apex.

## Bounding the maps and lifting their paths

Group successive parallel contacts separated by empty two-sided faces into maximal bundles. Such a bundle is a linear sequence, since the connected map has more than two vertices. Collapse it to one edge. This deletes just the intervening digons, preserving the lengths of both flanking faces. The resulting loopless map is two-connected since replacing parallel edges by one preserves vertex connectivity. Parallel edges separating nonempty parts of the map can remain. Every face has length at least three, so Euler's formula gives at most 3h−6 edges for h rows.

Replace each bundle by one contact for odd multiplicity or two for even multiplicity. Around the two ends the contacts occur in opposite cyclic orders. A path after one row deletion lifts from this shortened model to the original by repeatedly replacing a single contact by three. If both rows survive, this is the two-row, three-column substitution of the [strip lifting lemma](factors/strip-cones.md). When the old path avoids the contact edge, replace each of its two nodes by the three consecutive nodes on that row. When it uses the contact edge, a spanning path of the six-node ladder joins either top end to either bottom end, preserving the old external contacts and any free endpoint. If only one row survives, replace its node by its three consecutive copies. An artificial row of length two has two parallel cyclic adjacencies. A path using the pair chooses one of these adjacencies and therefore a definite side at both ends. The same substitutions preserve it. No path needs to traverse both parallel adjacencies. This proof uses a path on a shortened graph as a sufficient certificate; the shortened graph need not itself be the dual of an actual mesh.

## Reproducible exhaustion

Start with each cycle of length 2 through h, including the two-edge cycle. Insert a path inside a face between two distinct corners, with any number of new internal vertices. This generates every target map in its embedding. From any intermediate two-connected submap of a target, a component of unused vertices attaches at two distinct old vertices by two-connectivity, supplying such a path; once all vertices are present, any missing edge is a path of length one. An added path lies in one face and preserves two-connectivity. A digon of an intermediate submap must contain an unused vertex: edges between its two ends alone only subdivide it into further digons. Hence branches with more digons than remaining vertices can be discarded. Canonical traversal rooted at each minimum-degree vertex and incident dart, in both orientations, deduplicates rotations. The [generator](six-maps.py) uses the Euler edge bound throughout.

For h=6 there are 1, 3, 15, 28, 41, 23 and 14 maps on 6 through 12 edges respectively. The [checker](six-map-paths.cpp) tried every assignment of the two lengths to the edges of every map. All **165,056** profiles had a path after one row deletion, with 165,064 apex choices tested. Each successful path is checked for distinct nodes, coverage and consecutive adjacencies. The [independent enumeration](six-map-crosscheck.py) starts with plane spanning trees on all six nodes and inserts individual edges, and compares the entire set of canonical maps.

For h=7 the two enumerations agree on all 1,396 maps. All **9,637,504** multiplicity profiles passed, after 9,637,800 omission searches. A sequential replay and six disjoint shards gave the same totals. Thus any counterexample admitting such an exact transversal needs at least eight selected vertices.

Run from this directory with Python 3 and a C++20 compiler:

~~~sh
python3 six-maps.py 6 > /tmp/six-hub-maps
python3 six-map-crosscheck.py 6
c++ -std=c++20 -O3 six-map-paths.cpp -o /tmp/six-hub-paths
/tmp/six-hub-paths < /tmp/six-hub-maps
python3 six-maps.py 7 > /tmp/seven-hub-maps
python3 six-map-crosscheck.py 7
/tmp/six-hub-paths 7 < /tmp/seven-hub-maps
~~~

Nazeeh Abdul-Hadi specified the unrestricted question and the all-mesh criterion. OpenAI Codex developed the digon reduction, enumeration and path checks. This computer-assisted theorem is outside the current Lean verification.
