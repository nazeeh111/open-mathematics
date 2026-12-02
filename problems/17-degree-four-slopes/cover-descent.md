# Why four slopes on a cover can be lost on its quotient

A [four-slope cover](four-slope-covers.md) exists even for a base that provably needs more slopes. The complete graph on five vertices requires at least five: its ten edges split into matchings of size at most two per direction. The twelve-vertex example in this folder needs six. Its two connected components have covers accepting the *same* four directions, and those can be translated into separate boxes. A lower bound inherited by every finite cover can therefore never prove a slope-number lower bound above four for quartic graphs. This also holds if one tests only the constructed expanding, high-girth covers of a fixed connected base.

## Selecting one representative from each fiber

Consider a connected, properly edge-colored base with n vertices and m edges and the parity cover from the proof. Choose four basic directions and use the integer weights
$$
 w_e=8^{2^e}
$$
in its plane placement (index the edges starting from zero). The proof of legality still applies: any nonzero linear combination with coefficient magnitudes at most two is dominated by its highest term. These particular weights also separate the quadratic expressions below.

Pick one mask xᵥ above each base vertex. Join the selected positions directly for every base edge. For an edge f=uv, the differing bit set D(f)=xᵤ△xᵥ has boundary {u,v}. If it is a matching of one color it must equal {f}, by simplicity and the matching boundary formula. Call edges satisfying this equality respected. Around a cycle the symmetric differences of vertex masks telescope to the empty set; the distinct singleton edges of a simple cycle do not. The respected edges are therefore a forest. At least m−n+1 edges have mixed-color difference sets.

In fact these latter edges all have distinct directions in the selected positions. For two different base edges f,g, their difference sets are distinct since their boundaries identify their endpoints. Suppose after interchanging names that e∈D(f) is outside D(g). Choose j∈D(g) of a different color from e, possible since D(g) is mixed. In the determinant of the two displacement vectors the coefficient of wₑwⱼ is a nonzero signed determinant of their directions. The reverse contribution vanishes since e∉D(g). The exponents 2ᵉ+2ʲ for unordered pairs e≠j are distinct by binary expansion, and diagonal terms have zero determinant. Each combined coefficient has magnitude at most four. In base eight the highest nonzero term cannot cancel. This proves nonparallelism. The linear leading-term test also separates every mixed direction from each of the four basic directions.

For a 4-regular connected base m=2n, so **every section** of this particular four-slope cover drawing uses at least n+1 directions on the base edges, even before checking segment interiors. This is a lower bound on the selection procedure. The original base may have a quite different drawing with few slopes.

## Averaging over fibers

Binary cycle masks act by symmetric difference on the cover, freely and transitively within each fiber. For any nonbridge edge e there is a cycle containing e. Toggling it pairs masks with opposite bits at e, so the uniform average of that bit in any fiber is 1/2. On a bridgeless graph *all* fiber centroids in the radix drawing are therefore identical. Finite connected 4-regular graphs are bridgeless: a cut of size one would contradict the parity of the degree sum on its side. If bridges are present, their bits record the side of each bridge relative to the root.

This loss is unavoidable for an averaging rule that transports a probability distribution *exactly* under every lifted edge matching. Its distribution on the root fiber must be invariant under all closed walks. The parity action of those walks is transitive on that fiber, so the probability is uniform. Other averaging rules or unrelated redrawings of the base require another argument.

## Coordinate separation on the original graph

A related attempt assigns each vertex one variable per color and changes only the ith variable across a color-i edge. That variable must be constant on connected components after deleting the color-i edges. For K₄,₄, deleting any matching leaves a connected graph: any two vertices on one side still have a common neighbor, and every vertex on the opposite side has at least three incident edges left. Thus *every* variable in this scheme would be constant for a proper edge coloring by matchings. K₄,₄ itself admits four slopes by taking the alternating classes of a regular octagon. The failure is in the representation. The holes in these descent arguments are why the unrestricted boundedness question remains open.
