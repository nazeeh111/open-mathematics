# A bridgeless chamber with seven interior edges through 48 boundary facets

**Theorem.** Let a triangulated 3-ball have all its vertices on its simplicial boundary, at most seven interior edges, and a bridgeless cell dual. If the boundary has at most 48 triangles, its facet-adjacency graph has a Hamiltonian cycle. For a simplicial convex 3-polytope with such a mesh, this supplies a Hamiltonian tetrahedralization by facet deletion and coning. The same conclusion holds when [chord shortening](../factors/chord-shortening.md) takes a larger bridgeless rank-seven chamber down to at most 48 boundary triangles.

For a true boundary triangle $F=abc$, consider a tetrahedron $abcx$ incident to it. Suppose $ax,bx$ are both boundary edges but $abx$ is not a true boundary triangle. Then $abx$ is an interior mesh triangle all of whose edges lie on the boundary. The corresponding dual adjacency belongs to none of the circular links of the interior mesh edges. Those links form a basis of the binary cycle space, so this adjacency lies on no cycle and is a bridge. Equivalently, the triangle is a properly embedded separating disk of the ball. This rules out the apex $x$ for $F$ in a bridgeless mesh. Apply the same test on each of the three sides of $F$. [Link-cycle basis](../factors/three-edges.md#link-cycles-in-the-core)

On a given boundary graph, delete each forbidden apex choice before applying the [integer gain inequality](five-budget.md#certificate-inequality). For any successful mesh every boundary triangle still has at least one allowed apex whose missing spokes are all among the chosen interior edges. Consequently the demand inequality holds with just the remaining choices. For every one of the 83,870 non-Hamiltonian triangle-free cubic polyhedral graphs in McKay's catalogue (orders 38 through 48), exact integer gains give demand strictly greater than the seven largest edge capacities combined. No bridgeless seven-edge ball can have any of these boundary types. The test permits arbitrary nonnegative integer gains summing to the facet's demand at each allowed choice. At a facet left with no allowed choices, that condition is vacuous and a covering mesh is already impossible. [Catalogue and completeness dependency](README.md)

If the cubic boundary has a triangle, remove its degree-three primal vertex $x$. In a nontrivial bridgeless ball, the triangulated link of $x$ with boundary $abc$ contains an interior vertex $q$ adjacent in the link to a boundary vertex, say $a$. Otherwise $xabc$ would be the unique incident cell and would be a leaf. Collapsing $x$ to $a$ maps the sphere chain to the smaller sphere chain and maps $xq$ to the pre-existing pair $aq$, so at most six new pairs remain in the induced binary filling. Apply the *ordinary* six-edge exclusion, which permits all apex choices and only requires a filling. Further deletions keep that bound. A Hamiltonian cycle lifts through the reverse expansions. The tetrahedral base case has a Hamiltonian boundary cycle. The same first contraction also settles a bridgeless chamber with exactly 50 boundary triangles and a degree-three primal vertex, since the smaller sphere then has 48 triangles. [Collapse proof](four-contacts.md#keeping-track-of-the-underlying-ball) · [Ordinary six-edge certificates](five-budget.md)

For the larger-chamber statement, the one- and two-column replacements in chord shortening preserve a bridgeless ball as long as no interior chord is turned into a boundary edge. Such a change saves an edge in the induced mod-two filling, bringing its added-edge budget to at most six. At or below order 48 the reduced sphere is therefore Hamiltonian either by the bridgeless seven-edge argument or by the ordinary six-edge filling bound. Lifting the cycle recovers the original boundary cycle. The standard unmarked shortening bound at rank seven is $60-2b_4$, where $b_4$ counts cells with four interior faces, so this settles every case with $b_4\ge 6$ as well as smaller $b_4$ when the actual shortened sphere has at most 48 facets. The published no-triangular-face catalogue ends at order 48; the 126 order-50 records under the stronger cyclically four-connected condition cover only that subclass. For these 126 records, the ordinary gain test with seven added pairs excludes every filling, even allowing bridges. This leaves only a cyclic three-edge cut with no triangular face at order 50, which the [complete order-50 proof](order50.md) also excludes. For larger shortened orders the unrestricted boundary-cycle guarantee remains open here. The [seven-edge tetrahedralization theorem](../factors/seven-edges.md) gives a Hamiltonian cell path throughout the rank-seven class. [McKay's graph data](https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html)

## Incidence cross-check on all pulling cones

For every catalogue graph, compute each primal vertex degree $d$ and test $n-1-d=7$. The cone dual is the boundary dual with the apex's incident facet nodes deleted. A depth-first search on the remaining graph gives the following bridge counts. Each of the 104 cones has at least four bridges.

| Boundary triangles | Seven-edge cones | Number of bridges (number of cones) |
| ---: | ---: | --- |
| 38 | 0 | |
| 40 | 0 | |
| 42 | 3 | 4 (3) |
| 44 | 4 | 5 (4) |
| 46 | 33 | 4 (18), 6 (15) |
| 48 | 64 | 5 (32), 7 (32) |

## Replay

Download the six inputs as described in the [catalogue instructions](README.md#reproduce-the-calculation). Run from this directory with Python 3 and a C++17 compiler. The independent Python verifier reconstructs the legal apex sets from the two boundary triangles incident to each hull edge, checks catalogue digests, and checks each integer inequality.

```sh
c++ -O3 -std=c++17 fast_budget.cpp -o fast_budget
for n in 38 40 42 44 46 48; do
    ./fast_budget "nonham${n}m4.pc" 7 "bridgeless${n}.txt" --bridgeless || exit 1
    python3 fast_budget.py "nonham${n}m4.pc" "bridgeless${n}.txt" "$n" 7 --bridgeless || exit 1
done
python3 bridgeless-seven.py .
```

To replay the separate order-50 subclass using its own digest and the ordinary capacity inequality, run the following commands.

```sh
curl -fsSLO https://users.cecs.anu.edu.au/~bdm/data/nonham50c4.pc
./fast_budget nonham50c4.pc 7 cyclic50.txt
python3 bridgeless-seven.py . --check-c4-50 cyclic50.txt
```

The [Lean inequality](../lean/FacetBudget.lean) verifies the finite-capacity argument for abstract data satisfying its explicit hypotheses. The boundary reduction, forbidden-apex interpretation, catalogue completeness, and individual certificate rows are outside its scope. Nazeeh Abdul-Hadi specified the unrestricted question and required exclusion of all admissible meshes for a counterexample. OpenAI Codex developed the forbidden-apex test and performed the enumeration.
