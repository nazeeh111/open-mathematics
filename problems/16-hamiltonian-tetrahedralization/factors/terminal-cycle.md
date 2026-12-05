# A Hamiltonian tetrahedral cycle on the 283-vertex hull

The [labeled construction](traceable-boundary-example.json) with two terminal disks and two transit disks admits a 120-tetrahedron Hamiltonian dual cycle on its 66-vertex seed. After the 31 octahedral decorations and their 124 facet stackings, the 283-vertex hull admits a **523-tetrahedron Hamiltonian dual cycle in every convex realization**. The [certificate](terminal-cycle.json) lists the 562 outer triangles and then the tetrahedra in cyclic order. This gives an unrestricted positive mesh for a type on which the separate pulling tests exclude every apex.

## Cap pair verification and gluing

For a capped triangular disk and a cycle of a pulling mesh, the cycle uses two of the three noncap faces of the cap owner. Identify each contact by the side it shares with the cap. The following apices supply all three pairs. For a cap with ordered vertices a,b,c, the columns specify which two sides are used.

| Source piece and cap | ab, ac | ab, bc | ac, bc |
| --- | ---: | ---: | ---: |
| Terminal, local facet 17 with corners 8,9,12 | 2 | 2 | 16 |
| Transit, local facet 18 with corners 9,10,13 | 2 | 4 | 4 |
| Octahedron, cap corners a,b,c | a | b | c |

The checker constructs the first two rows by taking a vertex cone, removing its cap owner, and finding a spanning path between the owners of the two indicated contacts. Restoring the cap owner closes the cycle. The cones are valid for all realizations because every boundary facet is a strict triangle. For the octahedron use the four-cell fan on the opposite-vertex diagonal through the listed corner.

Every seam in this construction has three sides that are true edges of the entire hull. Each edge has a supporting plane exposing that edge, cutting the seam plane in its side line. Those three halfplanes confine the hull's full planar section to precisely the seam triangle. Hence the separating triangle cuts off its labeled piece with no extra slice vertices. Adjacent pieces may share a seed edge; their interiors remain on the designated sides of the cuts.

Begin with a terminal cycle and attach the central seed tetrahedron along the terminal's cap. Flip the two owners over their seam to three tetrahedra on their tip-to-tip segment. These form a clique, so a route through all three replaces the terminal owner preserving its two contacts. Strictness follows because the tip segment crosses the full section and cannot cross at an exposed edge or at an extreme corner.

For each remaining capped piece choose a child cycle whose contact pair **differs** from the current host cycle's pair. The two different two-element sets of side labels share one label. After the same strict flip, open the child cycle at its owner. Replace the host owner in its cyclic order by the new cell at the common label, the opened child cycle, the new cell at the child's other label and the new cell at the host's other label. The last two cells share a face. Thus the old exterior adjacencies survive and every new cell is visited once. This operation preserves all unprocessed triangular interfaces. [Cap splice proof](../gluing/family.md)

Perform the other three seed attachments in coarse-site order. For each selected seed facet attach the octahedron, using the three cap choices above, and then add the four stacked tetrahedra one at a time as for the central seed tetrahedron. Each octahedron adds five cells to the host cycle (its four cells plus the one-cell increase at the splice); its four stackings add another eight. Hence the final cell count is 120+31·13=523.

## Replay

Run `python3 factors/terminal-cycle.py` from the problem directory. The [generator and checker](terminal-cycle.py) uses the seed's recorded local-to-global facet labels, rebuilds the cap choices, and verifies the boundary, cell uniqueness, and every step of the cyclic order after each attachment. It requires the regenerated order and boundary to equal the stored certificate. Its combinatorial checks certify all realizations via the strict-section argument above. A separate check on the 283-point integer realization verified the closing cycle edge, opposite signs at all interior faces and equality of mesh and hull volumes.

Nazeeh Abdul-Hadi selected the unrestricted vertex-only problem and required any counterexample to exclude every mesh. OpenAI Codex constructed the positive mesh from the terminal and transit profiles and verified the cyclic certificate. The geometric and combinatorial assembly remains outside Lean.
