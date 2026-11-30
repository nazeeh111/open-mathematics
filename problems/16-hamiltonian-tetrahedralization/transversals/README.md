# Straight traversals and vertex truncation

A line meeting the interior of every tetrahedron would put the cells in face-adjacent order after a generic perturbation of the line. Strict intersection persists, and the perturbed line avoids all mesh edges and vertices. Convexity makes its intersection with each cell one interval.

There are general-position polytopes on which every tetrahedralization needs linearly many lines to meet all its cell interiors, although one tetrahedralization has a Hamiltonian dual cycle. For every k ≥ 1 the construction uses 45k+5 vertices and excludes all covers of k lines. Its cycle uses 5(15k+1) tetrahedra. Consequently even a polygonal traversal of a Hamiltonian mesh can require a number of segments linear in the input vertex count. The conjecture allows those bends. [Proof](clusters.md) · [50-vertex exact construction](explicit.md)

The [11- and 12-vertex examples](search/) exclude one line by exhaustively checking tetrahedralizations. The [octahedron classification](octahedron.md) gives the exact concurrence condition for six vertices of that combinatorial type.

There is also a positive extension operation. Cutting off a vertex preserves a given Hamiltonian cycle when the incident cells form a consecutive even run and every incident triangulation edge is an actual polytope edge. A three-tetrahedron subdivision of each clipped cell matches both neighboring contacts along the run. A separate facet construction handles every convex realization of a bipyramid after any subset of original rim vertices has been truncated. [Truncation proof and local checks](truncation.md)

The proofs, programs and experiments are partial contributions produced with OpenAI Codex for Nazeeh Abdul-Hadi’s research question. No priority claim is made for these results.
