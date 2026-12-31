# Independent check by coloring disk vertices

The [independent implementation](forests.cc) tests the first three turn losses without propagating path pairings. It uses the disk-coloring observation of the [simple-polytope argument](../simple/README.md).

For a triangulated disk, color its vertices in two colors so each triangle has both colors and each monochromatic connected component reaches the boundary. Join the midpoints of each triangle's two mixed sides. The drawn arcs partition all triangles into paths. Indeed a closed contour would enclose a component of some color, and every enclosed region contains a vertex. Conversely any cover by paths between boundary sides gives such a coloring by alternating across their disjoint arcs. The regions of one color retract onto the corresponding monochromatic subcomplex by normalizing barycentric weights of that color.

Record the equivalence relation on the cyclic boundary vertices given by monochromatic components. Normalize the first color to zero. Consecutive equal labels have equal color and consecutive different labels have opposite colors, so this record specifies the boundary colors up to global exchange. The relation is noncrossing. An open-path system of k arcs on a disk has k+1 regions and 2k changes of boundary color. Generate an alphabet by these necessary conditions. On an unsplit triangular boundary the three possible records are precisely the three choices of a turn.

For each leaf try all actual assignments of colors to the triangle, or to the two triangles produced by one split. Retain the partitions from assignments making every triangle mixed. At a recursive step, orient the three child colorings so the center has color zero. Test the agreement at common vertices, including those added on shared edges. Merge their monochromatic classes at those vertices by union-find. Reject any class failing to reach the new boundary. This rule is exact because an entire component internal to one child cannot touch the parent boundary, and components from different children join only at shared vertices. It produces realizable partitions without assuming every symbol of the generated alphabet occurs.

Starting at the leaves, compute simultaneously for all masks the nondominated pairs of cost and set of attainable records. Each round increases permitted tree height by one. A cheaper subset suffices for finding turn losses, as composition is monotone in each child's set. It is enough to process triples containing a newly entered record. A triple of unchanged records has already been processed, and each former output removed from the frontier has a dominating replacement. Once a round makes no changes this gives a certificate for all heights within the cost bound, including arbitrarily many zero-cost nodes. Face costs are the leaf counts of actual triangles, and incidence costs count the split sides of leaves. Each internal split edge is counted twice.

Run here with assertions enabled.

~~~sh
clang++ -std=c++17 -O3 -Wall -Wextra -Wpedantic -Werror forests.cc -o forestcheck
./forestcheck
~~~

The replay generated 3, 8, 20 and 50 color partitions for boundary lengths 3 through 6. Both height computations stabilized on round 11. There were 5,545,297 parent combinations for triangle cost and 3,086,286 for split-incidence cost. The minima were 19, 27, 45 triangles and 6, 8, 14 incidences, hence 3, 4, 7 even splits. They agree with both displayed rows of Theorem 6.1's table and with [the path calculation](catalogue.cpp). The original computation and this check share the mathematical reduction to short even strips and the monotone pruning argument. The states, combination rule and order of saturation differ.
