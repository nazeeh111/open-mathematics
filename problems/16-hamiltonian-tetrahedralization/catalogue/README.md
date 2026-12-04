# A certificate bound for simplicial convex 3-polytopes

**Finite result.** Every simplicial convex 3-polytope with at most 26 vertices admits a vertex-only tetrahedralization whose face-dual graph has a Hamiltonian path. Simplicial means every facet is triangular. The result applies to every realization in this class, including realizations with coplanar nonfacial quadruples. The argument uses a published finite enumeration. The certificates establish a property of every listed graph. Completeness of the input enumeration is an external mathematical dependency.

## The reduction

Let P be a simplicial convex 3-polytope and G its boundary dual. The nodes of G are the triangular facets, and edges correspond to common edges of facets. The graph is simple, cubic, planar and 3-connected by polytope duality and 3-connectivity of polyhedral graphs. For any vertex p of P let F be the corresponding face of G. Coning each facet missing p to p gives a tetrahedralization. Indeed the ray from p through any interior point exits through a facet missing p, and these cones meet face to face by convexity. All have positive volume because a facet plane meets P precisely in that facet. Their face-adjacency graph is G with all vertices on F deleted. Thus a path through all vertices of that deletion suffices. If G has a Hamiltonian cycle then a suitable F exists by Theorem 4 of Escalona, Fabila-Monroy and Urrutia. To see the graph step, let C be a Hamiltonian cycle and choose an off-cycle edge e minimizing the shorter cyclic distance between its ends. Such an edge exists by cubicity. Inside the disk on the side of C containing e, the edge e and its shorter arc of C cut off a region. Any further edge in that region would be a chord of the same arc with strictly smaller cyclic distance. Every graph vertex already lies on C, so the region is a face. Removing its boundary vertices leaves a path along the rest of C. The geometric argument depends only on simpliciality. [Theorem 4 and its application](https://arxiv.org/pdf/1210.5484)

Suppose P has more than four vertices and x is a degree-three vertex with neighbors a,b,c. The three edge directions at x generate its tangent cone. In the affine coordinates with origin x and basis a−x,b−x,c−x, the cone is the nonnegative octant, and the plane of abc has coordinate sum one. The part of P at sum at most one is exactly the tetrahedron xabc. Every remaining vertex has sum strictly greater than one by extremality. Cutting away xabc therefore gives Q, the convex hull of the other vertices. Its faces are abc and the old facets missing x. Indeed the only cut edges are xa,xb,xc, with intersection points a,b,c. Thus Q remains simplicial.

Given a Hamiltonian tetrahedralization of Q, write qabc for its cell containing abc. The segment xq meets the relative interior of abc. Its crossing point lies in the triangle by the octant coordinates. If it lay on an edge, x and q would share a supporting plane of a facet xab, xbc or xca. Each such facet is triangular and excludes q. The five-point hull is consequently a convex bipyramid on the equatorial triangle abc. Replace its two cells xabc and qabc by the three tetrahedra xqab, xqbc, xqca about the diagonal xq. These fill the same bipyramid with the same boundary. They form a triangle in the new dual. The three faces of qabc other than abc transfer to distinct members of that triangle. Replace qabc in the Hamiltonian path by an ordering of the three new cells, entering and leaving at the cells corresponding to the incident path edges. For an endpoint there is one prescribed cell, and for a singleton path none. These orderings always exist. This justifies degree-three reduction for the realizations used here and implements the idea of Lemma 3 in the cited paper.

Iteratively remove such vertices until reaching the tetrahedron or a simplicial core of minimum vertex degree four. The tetrahedron has a one-cell witness. In the other case G has no triangular face. If the core has m vertices, Euler's formula gives |V(G)| = 2m−4. All these graphs of order at most 36 have Hamiltonian cycles. Among the larger orders through 48, the non-Hamiltonian graphs with no triangular face are precisely the catalogued exceptions. For each one the supplied certificate identifies a face F and gives the full path in the complement. Applying the coning argument to the core and reversing the removals proves the finite result. Following a removal, the reverse construction may yield a tetrahedralization using several apices. [Holton and McKay, least non-Hamiltonian order](https://doi.org/10.1016/0095-8956(88)90075-5) · [McKay's catalogue under “No faces of size 3”](https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html) · [Published catalogue counts, Table 1](https://doi.org/10.1016/j.ejc.2018.09.004)

The same proof applies at any size if a sequence of degree-three removals reaches a core of at most 26 vertices. More generally it is enough to reach any simplicial core whose boundary dual has a Hamiltonian cycle, for instance a core of maximum vertex degree six by the [Kardoš theorem](https://doi.org/10.1137/22M1476915).

## Reproduce the calculation

Run in this directory with curl and Python 3. The verifier checks the downloaded bytes against pinned SHA-256 digests. For each rotation system it verifies that the designated cyclic list is a face, that consecutive residual vertices are adjacent, and that the face and path exhaust every vertex exactly once. It checks record length, graph counts and certificate exhaustion. It reads the certificates directly and requires no search software.

```sh
curl -fsSLO 'https://users.cecs.anu.edu.au/~bdm/data/nonham{38,40,42,44,46,48}m4.pc'
python3 verify.py . .
```

| Dual graph order | Verified face and path certificates |
| ---: | ---: |
| 38 | 6 |
| 40 | 37 |
| 42 | 277 |
| 44 | 1,732 |
| 46 | 11,204 |
| 48 | 70,614 |

The C++17 search tries facial deletions, then performs a depth-first Hamiltonian path search in each complement. It emits one witness per graph. To reproduce the search and compare against the distributed witnesses, run with a C++17 compiler and gzip.

```sh
c++ -O3 -std=c++17 face_paths.cpp -o face_paths
for n in 38 40 42 44 46 48; do
    ./face_paths "nonham${n}m4.pc" > "certs${n}.txt" || exit 1
    gzip -dc "certs${n}.txt.gz" | cmp - "certs${n}.txt" || exit 1
done
```

For each graph the certificate line gives its order, the length of the face, that many consecutive face vertices, then the path vertices, all numbered from one as in planar_code. The corpus contains 83,870 certificates. Input orders above 48 and polytopes with polygonal facets remain outside this argument.

The [order-27 proof](order27.md) extends the size bound by cutting first at separating true triangles.
