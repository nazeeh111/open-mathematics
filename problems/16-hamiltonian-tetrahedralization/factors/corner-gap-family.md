# The upper pulling gap at every boundary path-cover number

For every integer $p\geq1$ there is a simplicial convex 3-polytope whose minimum boundary-facet path cover has size $p$ and whose minimum tetrahedron-dual path cover over all pulling apices has size $p+1$. The construction gives $3237p+2348$ vertices. The [four-leaf disk lemma](corner-gap.md) supplies the final decoration. For $p=1$ the [smaller seed](traceable-boundary-example.md) also permits a smaller decoration.

Take the $m$-gonal prism graph with $m=3p+2$. It is the dual of the boundary of the $m$-gonal bipyramid. Follow the top rail from column 0 to $m-1$, then the bottom rail from $m-1$ to 0, using the two end rungs to close a Hamiltonian cycle. Cut the top rail edges $[3k+1,3k+2]$ for $0\leq k<p$. The resulting $p$ paths have $2p$ distinct endpoints. Each endpoint has a retained rail neighbor that is interior to a path, an unused rung to an interior node on the bottom rail, and the deleted rail edge to another endpoint.

At each endpoint replace the associated triangular facet by the [41-triangle terminal disk](traceable-boundary-example.md), placing its port 21 toward the retained rail neighbor. At all other sites use the 23-triangle transit disk of the same construction, placing ports 15 and 21 at the two retained path edges and port 22 at the unused edge. The resulting simplicial sphere is polytopal. Local spanning paths lift the $p$ prescribed paths, through the terminal disk from port 21 to an attainable end, and through each transit disk between 15 and 21.

Count two endpoint incidences for a singleton path. A terminal disk with zero endpoint incidences would have to be entered and left across two of its three ports, giving a forbidden spanning path between ports. Indeed each component of the path system restricted to the disk would consume two cut edges. Its single component must then span the disk. Thus every path cover has at least $2p$ endpoint incidences and needs at least $p$ paths. In a minimum cover each terminal disk contains exactly one endpoint incidence and every transit disk has zero. Each transit disk must therefore be traversed once along its forced port pair. At each terminal, the retained rail is forced by the adjacent transit disk. The rung is excluded by the transit disk below. One endpoint incidence requires an odd number of cut edges, so the terminal uses exactly the retained rail. A path component entirely internal to a terminal disk would use two endpoint incidences there. Consequently every optimal cover uses the coarse paths specified above, with their interior visits possibly differing locally.

Select every facet in every transit disk, and the 17 facets in each terminal disk that cannot end a path entering at 21. These facets contain every seed vertex, including each attachment triangle's corners, by the local cover test. None can be an endpoint in an optimal cover. The seed has $2p$ terminal sites, $4p+4$ transit sites, $174p+92$ facets and $87p+48$ vertices. There are $126p+92$ selected facets. Apply the four-leaf disk lemma at each selected facet. It preserves the boundary minimum, excludes covers of size at most $p$ for every pulling apex, and adds 25 vertices per selected facet. The corner-cover upper bound gives a pulling cover of size $p+1$.

The [checker](corner-gap-family.py) constructs the actual triangles and the $p$ boundary paths, checks every contact, expands them through all three decoration stages, and extracts a $(p+1)$-path cone. Run from the problem directory:

```sh
python3 factors/corner-gap-family.py 1 2 3
```

| $p$ | Seed facets | Final vertices | Pulling apex | Sizes of its tetrahedron paths |
|---:|---:|---:|---:|---|
| 1 | 266 | 5,585 | 147 | 10,036, 1,127 |
| 2 | 440 | 8,822 | 234 | 2,955, 13,555, 1,127 |
| 3 | 614 | 12,059 | 321 | 2,955, 2,955, 17,074, 1,127 |

Every convex realization of this family also admits an unrestricted Hamiltonian tetrahedral cycle. Cut along the separating triangles as in the [cap splice proof](terminal-cycle.md). Start in the central bipyramid with the cyclic fan on the segment joining its apices. Attach the terminal and transit pieces, then the octahedra, and finally the stacked tetrahedra. At every attachment the triangular section is exact. Each nonsingleton child permits all three contact pairs at its cap and hence a pair distinct from the current host pair. The one-tetrahedron attachment uses the three-cell clique of the seam flip. This constructs the claimed cycle inductively.

Consequently any sequence of geometric 2↔3 flips taking any pulling mesh to a Hamiltonian mesh on this family requires at least $p$ flips. Each move changes the minimum path-cover number by at most one, by the [flip inequality](flip-distance.md). The cycle construction above proves the target mesh exists independently of reachability by such a sequence. Nazeeh Abdul-Hadi specified the unrestricted objective and required all-mesh exclusion for counterexamples. OpenAI Codex devised this family and checked the displayed constructions in Python. The parametric proof is written mathematics outside Lean.
