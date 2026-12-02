# Limits of two-cycle attachment at a prescribed triangular cap

The [single-flip seam argument](../gluing/family.md) works if two Hamiltonian tetrahedron-dual cycles in the attachment give different contact pairs at its cap. The [rank-three anchored path theorem](cap-three.md) does not supply those cycles. There are two distinct limitations.

**Three interior edges in a specified mesh.** Take the six points $(t,t^2,t^3)$ for $0\le t\le5$ and cap $015$. This polytope admits a six-cell mesh with bridgeless dual, hence rank three. The [exact checker](cap-cycle-limit.py) exhausts every vertex-only tetrahedralization of these coordinates. By cell count there is one mesh with three, two with four, two with five, and one with six cells. Both five-cell meshes and the six-cell mesh have Hamiltonian cycles. In each cyclic mesh the cap owner is $0145$. Its face $045$ is another hull facet, so the two contacts at $015$ can only use edges $01$ and $15$. The checker enumerates all cyclic orders and verifies this directly. Thus a nonpulling choice also cannot give a second pair in this example. The three-cell mesh makes its minimum interior-edge count zero.

**Minimum of three interior edges.** The triaugmented triangular prism has triangular bases $136$ and $257$ and tip vertices $0,4,8$ over its three rectangular sides. Its 14 triangular facets are
$$
012,013,025,035,124,136,146,247,257,358,368,467,578,678 .
$$
For every pair of extra edges the checker finds a facet without a fourth vertex adjacent to all three corners, excluding every mesh with at most two interior edges. In every convex realization, pulling from vertex 1 gives a bridgeless nine-cell mesh on nine vertices, with exactly three interior edges. Nevertheless no pulling apex has a Hamiltonian tetrahedron-dual cycle: the checker tests the nine induced graphs of facets avoiding the respective vertices. This obstruction depends only on the simplicial type.

For one realization the two-cycle test itself succeeds at every cap. Take the six coordinates of a right triangular prism, with $1,3,6$ at $(0,0,6),(12,0,6),(0,12,6)$, and the corresponding vertices $2,5,7$ at height $-6$. Add tips $0=(6,-1,0)$, $4=(-1,6,0)$ and $8=(7,7,0)$. The checker verifies the stated boundary and exhausts 390 vertex tetrahedralizations. Their counts at sizes 9 through 14 are $12,69,133,120,50,6$. Across their Hamiltonian cycles, **all three contact pairs occur at every cap**. This last positive conclusion is verified for the displayed coordinates. Realization-independent two-cycle flexibility for minimum-rank-three attachments remains open in this analysis.

Run `python3 factors/cap-cycle-limit.py` from the problem directory. The script uses the repository's [exact circuit-compatibility and fill enumeration](../obstruction/enumerate.py), followed by exhaustive cycle tracing on the tetrahedron duals. These computations are outside Lean.

Nazeeh Abdul-Hadi specified the vertex-only question and the all-mesh requirement for counterexamples. OpenAI Codex identified the two configurations and verified their contact restrictions. Neither configuration is a counterexample to the unrestricted question.
