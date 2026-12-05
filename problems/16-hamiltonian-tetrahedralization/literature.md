# Literature and status check

On 29 November 2026 the Open Problems Project still listed problem 29 as open. Its entry records a last revision on 30 September 2007. Searches for later proofs and counterexamples returned no resolution of the universal, vertex-only, face-adjacency question. This records the result of a search. Priority for the finite calculation in this folder has not been established. [Open Problems Project, problem 29](https://topp.openproblem.net/p29)

| Source | Scope relevant to entry 16 |
| --- | --- |
| [Chin, Ding and Wang, *On Hamiltonian Tetrahedralizations of Convex Polyhedra*, ISORA 2005, pp. 206–216](https://www.aporc.org/LNOR/5/ISORA2005F16.pdf) | A 92-vertex convex polyhedron defeats pulling from every vertex. Their shelling method recursively removes and triangulates the cap exposed by deleting a vertex. The negative result concerns pulling. |
| [Escalona, Fabila-Monroy and Urrutia, *Hamiltonian Tetrahedralizations with Steiner Points*, arXiv:1210.5484](https://arxiv.org/pdf/1210.5484) | Their general-position assumption in three dimensions excludes four coplanar points. Section 4 gives the 20-point bound and an 84-point obstruction to every pulling apex. Lemma 2 permits insertion of interior points. Theorem 1 permits up to ⌊(m−2)/2⌋ interior Steiner points for m hull vertices. |
| [Kardoš, *Hamiltonicity of Cubic Planar Graphs with Bounded Face Sizes*](https://doi.org/10.1137/22M1476915) | The boundary dual of every simplicial convex 3-polytope of maximum vertex degree six is cubic, 3-connected and planar, with maximum face size six. Kardoš gives that graph a Hamiltonian cycle. Theorem 4 of Escalona et al. then gives a pulling tetrahedralization with a Hamiltonian path. This consequence applies for arbitrarily many vertices. |

A September 2026 manuscript proves the Hamiltonian-cycle statement for bipartite cubic polyhedral graphs. Its combination with the same deletion theorem covers simplicial convex polytopes whose vertices all have even degree, since their duals have only even facial cycles and are therefore bipartite. The assertion leaves open simplicial polytopes with odd vertex degrees. [Primary manuscript](https://github.com/openai/math/tree/main/preprints/Paired-states-and-Hamiltonian-cycles-in-cubic-bipartite-planar-graphs-September-24-2026) · [Subsequent exposition](https://arxiv.org/abs/2610.30490)

The coning implication uses the actual triangular facets. If a vertex belongs to a polygonal facet, a boundary triangulation can contain a triangle in that facet missing the vertex. Coning that triangle to the vertex produces a flat cell. The simplicial argument alone therefore does not establish the statement for arbitrary polygonal facets.

Queries included `"Hamiltonian tetrahedralizations" convex polytope solved shelling`, `"Hamiltonian tetrahedralization" polyhedron traceable tetrahedralization`, `"Hamiltonian triangulation" tetrahedra dual path conjecture`, the terms `serpentine polyhedronization` and `tetrahedral strip`, and searches combining the terms with Steiner, pulling, and the numbers 20, 21 and 26. The finite computation uses the graph catalogues and theorems listed in the [calculation and proof](catalogue/README.md).

A 2 December 2026 recheck of the [Problem 29 entry](https://topp.openproblem.net/p29) and a search for a proof or counterexample to the convex, vertex-only statement again found the problem listed open and no exact resolution.

The 3 December 2026 recheck of [TOPP 29](https://topp.openproblem.net/p29) and the search for a convex, vertex-only proof or all-mesh counterexample found no resolution of the unrestricted question.

On 4 December 2026, [TOPP 29](https://topp.openproblem.net/p29) continued to list the unrestricted question as open. The belt result in this folder assumes a chain of polygonal sections.

A further 4 December check of the convex vertex-only question found no unrestricted resolution. The [we-solve entry](https://we-solve.github.io/problems/hamiltonian-tetrahedralizations/) lists an exploration and a cyclic-polytope partial result. Neither is a universal resolution.

The December 4 status check for the [inner-graph result](descent/inner-unicyclic.md) and the [order-16 census](obstruction/small/) again found the exact question listed as open. The two bounds allow coplanar vertices on facets. The published 20-hull-vertex bound of Escalona, Fabila-Monroy and Urrutia assumes general position. [Problem 29](https://topp.openproblem.net/p29) · [Authors’ paper](https://arxiv.org/abs/1210.5484)

For the stacking-alternation result, the December 4 recheck again found [Problem 29 listed open](https://topp.openproblem.net/p29). [Araya and Wiener, Theorem 2.3 and Corollary 3.1](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v18i1p85) provide the cubic planar hypohamiltonian graphs used in the unbounded family. The [76-vertex construction](gluing/shared-seams.md) uses the fragment from the earlier pulling obstruction and makes no claim of a minimum possible order.

For the parallel-flip investigation on 4 December 2026, [the original status entry](https://topp.openproblem.net/p29) still lists the unrestricted problem as open. [Chin, Ding and Wang](https://www.aporc.org/LNOR/5/ISORA2005F16.pdf) exclude pulling apices on an example. [Escalona, Fabila-Monroy and Urrutia](https://arxiv.org/abs/1210.5484) give a construction with Steiner points. Neither result settles vertex-only existence on every hull.

For the December 4 deletion investigation, [TOPP 29](https://topp.openproblem.net/p29) still listed the unrestricted question as open. [Si](https://arxiv.org/abs/1809.09701) treats monotone directed flips between lifted planar triangulations and obstructions to such procedures. [Schönhardt](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Schonhar.pdf) supplies the classical nonconvex twisted-prism obstruction. The [seven-point example](descent/schoenhardt-deletion.md) embeds that obstruction in a prescribed deletion of a convex hull.

The December 4 investigation of matched bipyramid facets and planar 2-connected duals rechecked the [exact open problem](https://topp.openproblem.net/p29). [Fleischner](https://doi.org/10.1016/0095-8956(74)90091-4) gives a cycle in the graph square. [Mitchell](https://www.nist.gov/publications/hamiltonian-paths-through-two-and-three-dimensional-grids) proves a through-vertex result for fixed grids. Neither supplies a face-adjacent Hamiltonian path for every convex polytope.

The December 4 boundary path-cover investigation rechecked [TOPP 29](https://topp.openproblem.net/p29) and searched for an unrestricted vertex-only resolution. No such resolution was located. The [pulling obstruction of Chin, Ding and Wang](https://www.aporc.org/LNOR/5/ISORA2005F16.pdf) is relevant to the restricted comparison. [Escalona, Fabila-Monroy and Urrutia](https://arxiv.org/abs/1210.5484) distinguish the Steiner construction and the bounded hull-vertex theorem.

The December 4 recheck before the supporting-plane investigation found the exact unrestricted question still listed open. The forced strict flips and the fixed-apex repair proved here have additional hypotheses. [TOPP 29](https://topp.openproblem.net/p29) · [Escalona, Fabila-Monroy and Urrutia](https://arxiv.org/abs/1210.5484)

For the flip-route investigation on December 4, the [primary open problem entry](https://topp.openproblem.net/p29) continued to list the unrestricted question as open. The distance and detour theorems concern routes to meshes on polytopes for which a Hamiltonian cycle is constructed.

The December 4 angular-packing investigation checked [TOPP 29](https://topp.openproblem.net/p29) and searched for a vertex-only resolution. The [pulling-mesh shortness result of Chin, Ding and Wang](https://www.aporc.org/LNOR/5/ISORA2005F16.pdf) and the [McKay fragment used by Escalona, Fabila-Monroy and Urrutia](https://arxiv.org/abs/1210.5484) are inputs or comparisons for the [bounded-owner exclusion](simple/unbounded-owners.md). The general existence question remains open.
