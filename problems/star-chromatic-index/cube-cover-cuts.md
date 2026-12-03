# Three-edge cuts with a cube-cover shore

**Partial results, 3 December 2026.** Let H be any connected finite cover of the three-dimensional cube Q, and remove one vertex h. The three neighbors of h are its ports. Any star six-coloring of an exterior with prescribed pendant edges at the attachment points extends across H−h while preserving those colors. The three colors may coincide. Consequently **no minimum-order counterexample contains H−h**, even with an extra edge joining two of the ports.

There is also an exact classification for vertex replacements. Start with a nonempty connected cubic loopless multigraph S. Replace each vertex by any punctured cube cover, attaching its three incidences in any order. The resulting simple cubic graph has star index **four if S covers the cube and five otherwise**. If only some vertices are replaced, a cycle-parity test characterizes cube covers of the result. In particular, replacing precisely one side of any cubic bipartite multigraph always produces a star-four graph. These assertions concern the resulting graphs. A six-color bound for arbitrary S remains open. [Problem record](https://lefttosolve.com/p/opg-star-chromatic-index-of-cubic-graphs) · [Halin graph result](https://doi.org/10.3934/math.2026124)

## A finite certificate that works on every sheet

Label the cube vertices 0, the three neighbors 1,2,3, the three distance-two vertices 4,5,6, and the antipode 7. The edge order is (0,i) for i=1,2,3, then (i,3+j) for i,j=1,2,3 with i≠j in lexicographic order, then (3+j,7) for j=1,2,3. At port i prescribe a new pendant color pᵢ and a two-element forbidden set Fᵢ avoiding pᵢ. Smaller sets may be enlarged.

For every such prescription there is a coloring of the twelve cube edges satisfying three tests:

1. The original cube coloring is proper.
2. At each port both edges away from 0 avoid Fᵢ and pᵢ.
3. On every four-edge nonbacktracking walk check the two opposite pairs of colors. If the walk starts at 0, allow the first edge to use either its cube color or its new pendant color. Do the same independently on the final edge if the walk ends at 0. In every permitted choice at least one opposite pair differs.

For a finite proof, normalize the three pᵢ in order of first occurrence. There are five possible equality patterns, each with 10³ choices of forbidden pairs. Permuting the three cube directions, exchanging the order inside each forbidden pair and renaming colors gives 89 representatives. The [generator](make_cube_cover_ports.py) calculates their orbits and finds an explicit word for each. [Lean certificates](CubeCoverPorts.lean) check the full incidence and nonbacktracking walk tests, including the independent terminal substitutions, on all 89 words.

To apply the certificate, map h to 0 by cube symmetry and pull the word back to H. Split just h into three leaves and use the new colors on their edges. Every simple four-edge path and four-cycle in the result projects to a nonbacktracking walk by local bijectivity. The only edges with changed colors terminate at the new leaves and are covered by the endpoint substitutions. In particular a path between two distinct lifts above 0 is checked even when just one of those lifts was split. This point is necessary in a cover containing lifted four-cycles.

For each external attachment take Fᵢ to contain all colors on other edges at its exterior end, including other pendants there. The interior and exterior palettes now intersect only in the joining color. A joining edge cannot be internal in a forbidden alternating window, since its flanks would have to agree. A window with joins only at its ends already occurs with pendant ends on one side. Missing attachments may be represented temporarily by leaves and deleted.

All nonport vertices in the fragment are saturated. Thus a noninduced copy can have at most one extra internal edge, a chord between two ports. Name them ports 1 and 2, prescribe the same color 0 at all three ports, and normalize the third exterior forbidden pair to {1,2}. This is possible by renaming the original color of the third attachment to 0. In the given edge order the word **012123445235** passes all three terminal-substitution tests with new colors 000. The internal flank pairs at ports 1 and 2 are {1,2} and {3,4}, and those at port 3 avoid 0,1,2. Merge the first two terminal edges into the chord. The same disjoint-flank argument applies. [Chord replay](cube_masks.py)

In a minimum-order counterexample, deleting the fragment and keeping a pendant copy of each exterior attachment gives a smaller six-colorable graph: the fragment has at least seven vertices and requires at most three new leaves. Reinsertion gives the contradiction.

## Two more infinite reducible families

The six-color reinsertion theorem holds also for every punctured finite cover of the Petersen or Heawood graph. For these bases there is a simpler finite test. For each normalized boundary find one star six-coloring of the entire base and another of the split base with the three prescribed caps and flank exclusions. Require the two colorings to agree on every noncap edge. The [replay](punctured_cover_poles.py) produces and checks these paired witnesses in all 89 boundary orbits for each graph. Both graphs are vertex-transitive, and the stabilizer of a cap vertex realizes every permutation of its three neighbors (as in the [three-port proof](three-port-reductions.md)).

Lift the closed coloring and change the three terminal edges at the split vertex. An affected window has a modified edge as a terminal edge. Its four steps project without immediate reversal. Since each base has girth at least five, this projection cannot return to the base cap, or repeat another vertex, within four steps. The resulting window occurs in the tested opened coloring. The same reasoning permits splitting any subset above the same cap using the same prescription.

For a chord use the same normalization as on the cube. In the edge order of the three-port proof the opened words **012034034025145** (Petersen) and **012034034230141021253** (Heawood) work with original cap colors 0,1,2. The altered caps are all 0, the first two flank pairs are disjoint, and the third avoids 0,1,2. Thus the minimum-order exclusion applies to noninduced copies in these families too.

## Reading a cube cover through a three-edge cut

Identify cube vertices with binary triples; the three edge directions add the three coordinate unit vectors. For a vertex set U in a graph covering the cube, let nᵢ be the number of its vertices above cube vertex i. The preimage of a cube edge ij is a matching between the two fibers, so at least |nᵢ−nⱼ| edges over ij leave U. Summing over cube edges and then over integer levels gives

    |cut(U)| ≥ Σ_{ij in E(Q)} |nᵢ−nⱼ| = Σ_{t≥1} |cut({i : nᵢ≥t})|.

Now suppose U is a replaced block in the assembled graph, with three edges leaving it. Its order is 8d−1 for some d. Every nontrivial cube cut has size at least three, so there can be just one nonconstant level set. Its cardinality must be seven modulo eight, hence exactly seven. Thus the fiber counts are d everywhere except at a unique cube vertex c, where the count is d−1. All three boundary edges are used to account for this deficit. On the inside they map to the three distinct neighbors of c, and on the outside they all map to c. For a singleton block the reverse holds: the three inside endpoints coincide at label c and the outside neighbors have the three distinct neighboring labels.

## Partial replacements and the parity test

Mark a replaced skeleton vertex with xᵥ=1 and an unreplaced vertex with xᵥ=0. The assembled graph admits a cube covering map exactly if there is a proper three-edge-coloring d of the skeleton such that, on every skeleton cycle, each direction occurs evenly among edges whose endpoint marks agree. A cycle of two parallel edges counts here. For simple cubic output, a covering map is equivalent to star four-edge-colorability by the theorem of Dvořák, Mohar and Šámal. For nonsimple partial outputs we assert only the covering-map criterion. [Original theorem](https://arxiv.org/abs/1011.3376)

Indeed, read off the cube coordinate of each seam edge. The cut computation gives a label cᵥ and three distinct seam directions at each skeleton vertex. On edge uv the labels differ by the edge's unit vector if the marks agree; they coincide if the marks differ. Summing along a cycle proves necessity. Conversely, integrate these increments from a root. The parity test makes the resulting labels independent of path. For each expanded vertex independently, translate and permute coordinates of its supplied cube covering map so that its missing vertex has label cᵥ and the three port directions agree with d. For each singleton use cᵥ itself. The edge equations ensure that the seam has the prescribed direction at both ends. All neighbor maps are bijective. This proves sufficiency, including parallel skeleton edges.

With every vertex expanded the equations are exactly those of a cube cover of S. The assembled graph is simple even when the skeleton has parallel edges, since distinct incidences use distinct ports. It always admits five colors: independently restrict a four-color star coloring from each cube cover and use a fresh fifth color on every seam. No two ports of one piece are adjacent, so the two seam edges needed for an alternating four-edge window cannot have just one intervening edge. This proves the sharp four-or-five classification.

For any marks, summing the three coordinate bits of cᵥ and adding xᵥ gives a proper bipartition bit of S. Thus no marking can give a cube cover unless S is bipartite. Conversely, for cubic bipartite S take a proper three-edge-coloring from its decomposition into perfect matchings, and mark one entire bipartition class. Every increment vanishes. This yields a simple star-four cubic graph regardless of which finite cube covers are chosen at the marked vertices.

## Exactly how many marks work for a fixed three-edge-coloring

Fix a connected bipartite S, its bipartition bit b and a proper three-edge-coloring d. Let kᵢ count cycles of the two-factor left by deleting color i. The successful markings for this d are exactly

    x = b + y₁ + y₂ + y₃  (modulo two),

where yᵢ is constant on each cycle of that two-factor. Indeed each edge gradient of yᵢ vanishes off color i. In the converse direction use the i-coordinate of the integrated label c as yᵢ; their sum differs from x+b by at most a constant, which can be absorbed in y₁. The gradient spaces for the three summands are independent because they have disjoint edge supports. Each has dimension kᵢ−1 after quotienting by constants, since S is connected. Restoring the one overall constant yields **2^(k₁+k₂+k₃−2)** distinct markings. This counts a fixed d; different d can give overlapping sets.

On K₃,₃ every two-factor of this form is a six-cycle. Thus across all proper three-edge-colorings the only successful markings are its two bipartition classes. This gives examples in both directions: replacing one entire class takes K₃,₃ from six colors to four, whereas replacing one cube vertex by a punctured cube gives a 14-vertex graph needing five. In the latter case give the two punctured copies four internal colors and a common fifth on their three joins. Its order excludes a cube cover.

## Verification and attribution

Run `python3 make_cube_cover_ports.py`, `python3 cube_masks.py`, `python3 punctured_cover_poles.py` and `lean CubeCoverPorts.lean` in this directory. Lean 4.33.1 verifies the 89 finite witnesses using kernel evaluation. The symmetry reduction, transfer to covers, chord case, and parity classification have separate finite checks or written proofs. Independent Codex review checked the lift, cut inequalities, and full and partial replacement criteria. Nazeeh Abdul-Hadi specified the multigraph conjecture and the requirements for evidence, verification and publication. OpenAI Codex developed the constructions and checks. No priority claim is made.
