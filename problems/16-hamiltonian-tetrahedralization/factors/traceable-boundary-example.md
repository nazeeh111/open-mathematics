# A traceable boundary with nonendpoint facets covering its vertices

There is a simplicial convex 3-polytope on 66 vertices with 128 facets whose facet-adjacency graph has a Hamiltonian path, while 31 facets that cannot be endpoints of any Hamiltonian path together contain all its vertices. This is a statement about paths among boundary triangles.

Use the boundary of a tetrahedron with its four facets named $f,g,x,y$. Replace each of these four facets by a simplicial sphere with a triangular cap removed, identifying the two triangular perimeters. Such a triangular connected sum gives a simplicial 2-sphere, hence a convex polytope type by Steinitz's theorem. In the cubic boundary dual each inserted disk has three external edges, one at each of its ports.

* For $f,g$, take the first graph in the [38-node McKay source](../hard-instance/README.md). With zero-based dual labels expand nodes 10 and 24 into triangles by stacking their primal facets, then delete node 17. The resulting 41-node disk has no spanning path between distinct ports. For the specified entry port 21 it has exactly 24 possible endpoints. The remaining 17 triangles cover every primal vertex of the disk, including its perimeter.
* For $x,y$, take zero-based record 33 of the [24-node catalogue of cubic plane graphs with a compulsory Hamiltonian-cycle edge](https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html). Its primal triangles are included verbatim as triples in the checker. Deleting dual node 18 leaves a 23-node disk whose ports are 15, 21 and 22. The sole port pair joined by a spanning path is 15 and 21.

The [Python checker](traceable-boundary-example.py) exhausts the local paths giving these finite claims. It assigns port 22 at $x$ to $g$, and port 22 at $y$ to $f$. Port 21 of each terminal disk faces its intended neighbor along $f,x,y,g$.

Suppose a full spanning path exists. Each terminal disk must contain an endpoint. Otherwise, the path must enter and leave that disk using two of its three external edges, which would give a spanning path between ports. Thus the two transit disks $x,y$ have no endpoints and must each be visited once, via the unique admissible port pair. The only accessible exterior edges of $f$ are then $fx$ and $fg$, and those of $g$ are $gy$ and $fg$. Each has exactly one endpoint and so uses an odd number of exterior edges. It must use exactly one. The edge $fg$ would join the two terminal subpaths directly and leave $x,y$ unvisited. Consequently the global order is $f,x,y,g$ up to reversal. Concatenating admissible paths along this sequence proves existence. Any realizable end in either terminal disk gives a global end by independently choosing the path on the other side.

The 46 transit triangles and $2\cdot17$ terminal triangles outside the attainable endpoint sets therefore give exactly 80 nonendpoint triangles. The [certificate](traceable-boundary-example.json) includes their indices, a 31-triangle subcover, and a full Hamiltonian path. Indices in these lists refer to the zero-based row order of the exported triples. The four site records give local-to-global vertex and facet maps as well as the attachment ports. To reproduce from the problem directory run

```sh
python3 factors/traceable-boundary-example.py --json factors/traceable-boundary-example.json
```

Nazeeh Abdul-Hadi set the unrestricted vertex-only objective and the requirement to distinguish a pulling obstruction from an all-mesh exclusion. OpenAI Codex constructed this boundary type, found the port constraints and computed the certificate. Python constructs all positive witnesses. The [Lean replay](seed-terminal-verification.md) independently checks the terminal and transit exclusions from the labeled facets.
