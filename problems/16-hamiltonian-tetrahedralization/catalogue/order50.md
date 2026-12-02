# The complete order-50 boundary case for a bridgeless seven-edge mesh

**Theorem.** If a triangulated 3-ball with all vertices on its boundary has at most seven interior edges and bridgeless tetrahedron dual, its boundary dual is Hamiltonian whenever the boundary has at most 50 triangles. A geometric mesh with these properties on a simplicial convex polytope therefore yields a vertex tetrahedralization with a Hamiltonian path.

The [order-48 result](bridgeless-seven.md) also covers order 50 when there is a boundary vertex of degree three, by collapse to a six-edge filling of a sphere with 48 triangles. For an order-50 boundary without such vertices the cubic boundary dual is triangle-free. All 126 non-Hamiltonian cyclically four-connected graphs at order 50 fail even the ordinary seven-edge filling test. Hence it remains to exclude a non-Hamiltonian triangle-free graph with a cyclic three-edge cut. The following argument uses catalogues of the factors in that cut. It requires no list of all triangle-free order-50 graphs. [McKay's catalogues](https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html)

## Capping the two sides

The three cut edges correspond in the simplicial primal sphere to a separating triangle $C$. Each complementary disk together with a copy of the cap $C$ is a simplicial sphere. In cubic dual terms, restore a cap node on each side and connect it to its three former ports. These two polyhedral factor graphs have orders summing to 52. Each cap graph with its cap node removed is a subgraph of the original triangle-free graph. Every three-cycle of a factor therefore contains its cap node. Contract any such triangle and mark the merged node. In primal terms this is removing a degree-three vertex of the cap. Its two other cap vertices remain, and the third vertex of the new cap is the remaining neighbor of the removed vertex. This step removes two dual nodes. The part away from the new cap still contains no three-cycle, since edges between its nodes have not changed.

This reduction ends at a triangle-free cubic polyhedral **core**. It cannot reach $K_4$, whose three nodes other than the cap induce a triangle. A triangle-free cubic plane graph has at least eight nodes by the face-length bound and Euler's formula. Each side of the original sphere still contains the entire core disk, obtained by deleting just its new cap facet. All vertices of a core outside that cap belong to that side exclusively. The remainder of the sphere is a disk with the same boundary as the core cap. The two core vertex sets meet only in vertices of both caps. To undo a contraction, stack a vertex on the current cap and choose a daughter cap. It leaves the old cap's sides on the boundary and the old complement disk unchanged.

A Hamiltonian cycle in the joined graph would use exactly two edges of the cut. Such cycles exist precisely when the factors have Hamiltonian cycles omitting the same one of the three ports. Deleting the cap node from each cycle gives the two spanning paths to splice. Under triangle expansion a Hamiltonian cycle uses two external edges and the unique path through all triangle nodes between them. At a marked daughter node the three choices of omitted parent edge give three different local choices. When its own external edge is omitted, both triangle edges are used. When another external edge is omitted, the daughter uses its own external edge and the triangle edge to the omitted port's node. Hence the **number** of available omissions at the marked cap is invariant under cap reduction. The particular permutation of omissions may depend on the daughter. The bounds below use only these numbers.

## Projections to one core

Write $S$ for a capped core sphere, with triangular cap $C$. For each $c\in C$, fix the core and map all other sphere vertices to $c$. Boundary edges of the full sphere map to boundary edges of $S$ or to singletons. The image of the exterior disk's mod-two chain has the fixed three-edge rim as its boundary. Its only possible nondegenerate image triangle is $C$, so its image is precisely the cap. Thus projection of the tetrahedron chain produces a binary filling of $S$ using at most the original number of additional pairs.

There must be an original interior edge from an exclusive core vertex to an exclusive exterior vertex. Otherwise every tetrahedron containing a core-exclusive vertex is entirely on the core vertex set. Sum all those tetrahedra modulo two. Apart from the cap the resulting boundary is the core disk. Any shared triangle with a core-exclusive label has both owners in the sum, a boundary triangle with such a label has just one, and the only triangle without a core-exclusive label in that sum could be $C$. Its coefficient must be one since the boundary of the disk is the rim of $C$. Therefore $C$ is an interior mesh triangle with all three edges on the boundary. Its dual adjacency is a bridge by the [interior-edge link basis](../factors/three-edges.md#link-cycles-in-the-core), a contradiction.

If one core is non-Hamiltonian, its order is at most 44, since its mate has at least eight nodes. For the non-Hamiltonian triangle-free cores of orders 38, 40, 42 and 44, respectively 6, 24, 150 and 624 records have a seven-edge facet cover. The other records have none. For each of these 804 records that seven-edge set $D$ is **unique**. There are no covers with at most six edges, by the [ordinary six-edge certificates](five-budget.md). The cover checker branches on a fourth vertex of an uncovered facet, adds its missing spokes, and collects all successful edge sets. Its branch bound assigns six units for every feasible apex divided equally among the currently missing spokes. If the available number of new edges cannot collect the required total over uncovered facets, the branch fails. A solution with unused budget would contradict the six-edge check and stops the verifier.

Let $I$ consist of the original added edges within the core vertex set. They are still missing pairs of its boundary. Under projection to every $c\in C$, uniqueness forces the resulting augmentation to equal $D$. Every member of $D\setminus I$ must be incident with $c$, since an added pair not already present on the core can arise only from a crossing edge. This holds for all three different choices of $c$, so $D\setminus I$ is empty. The seven interior edges within the core leave no room for the required crossing edge. This excludes the non-Hamiltonian-factor case even with intermediate cap expansions.

## Two Hamiltonian factors

If both factors are Hamiltonian but their allowable omissions at the cut are disjoint, one allows just one omission, and the other allows at most two. In the first core the omitted side at its marked facet is **forbidden** on every Hamiltonian cycle. In the other core at least one side is **compulsory** on every Hamiltonian cycle. Each core belongs to McKay's a-edge catalogue, since a forbidden side forces the other two at its endpoint. The smallest triangle-free compulsory-edge core has order 16. Checking the smaller catalogue orders shows that a forbidden edge first occurs at order 24. Consequently the compulsory-side core in this pair has order at most 28 and the forbidden-side core has order at most 36. The cores' orders may sum to less than 52.

For a core $S$ define $I_S$ as above. These two real-edge sets are disjoint. Let $k$ be the number of original added edges outside their union, so $1\le k\le7$ by the crossing-edge observation. For each core-exclusive vertex $u$ incident with an interior edge to the exterior, allow one token at $u$. There are at most $k$ different tokens on either side. After projection to $c\in C$, a missing pair $cu$ can be supplied by the actual pair in $I_S$ or by the token at $u$. Every other missing pair must belong to $I_S$. The *same* real pairs and tokens have to supply facet covers for all three projections to $c$. A token need only supply a pair when its projected pair is absent from the core boundary.

The finite test gives the following bounds under these necessary conditions.

| Core cap condition | Orders tested | Necessary bound |
| --- | --- | --- |
| Some side compulsory | 16 to 28 | $2|I_S|+k\ge 7$ |
| Some side forbidden | 24 to 36 | $2|I_S|+k\ge 8$ |

To prove the first bound it suffices to exclude budgets $(|I_S|,k)=(2,2),(1,4),(0,6)$. These dominate all nonnegative budgets with $k\ge1$ and $2|I_S|+k\le6$. For the second bound the maximal budgets are $(3,1),(2,3),(1,5),(0,7)$. For each core the cycle search records possible omissions or traversals directly at its nodes. It follows simple paths from a fixed node and considers each undirected Hamiltonian cycle in one orientation. The only degree pruning requires two available cycle neighbors for each unused node. For the forbidden-side test it may stop when all graph edges have been used. For the compulsory-side test it accumulates all omitted incident edges at each node.

For each marked core and budget, form a row for every pair of a cap vertex $c$ and a boundary triangle $F$ in the core. Try every fourth vertex $x$ of a prospective tetrahedron on $F$. All required spokes already in the hull graph are free. A missing spoke $cu$ offers two alternatives, the real edge and the token at $u$. Every other missing spoke offers only its real edge. A choice of $x$ therefore gives conjunctions of at most three resources. If a choice needs none the row is already satisfied. Branch on an unsatisfied row, try every conjunction fitting the remaining two quotas, and add its resources. Previously present resources are charged only once. Each step adds at least one new resource, and any feasible core cover extends one of the tried choices. The negative search thus exhausts this necessary condition, without requiring a volume or coordinate test.

The relevant cap counts are given below. Each count regards a marked vertex of a labeled catalogue record as one case. Symmetric repeats cause no change to the proof.

| Core order | Caps with a compulsory side tested | Caps with a forbidden side tested |
| ---: | ---: | ---: |
| 16 | 6 | |
| 18 | 4 | |
| 20 | 16 | |
| 22 | 54 | |
| 24 | 270 | 4 |
| 26 | 1,324 | 24 |
| 28 | 6,904 | 98 |
| 30 | | 556 |
| 32 | | 3,104 |
| 34 | | 18,038 |
| 36 | | 103,706 |

Write $I_A,I_B$ for the chosen real edges within the two cores. Adding the two verified bounds yields
$$
15\le 2|I_A|+2|I_B|+2k = 2i \le 14,
$$
where $i$ is the full number of interior edges. This excludes the incompatible Hamiltonian factors and completes the cut proof.

## Reproduce the finite checks

From this directory, download the [McKay input catalogues](https://users.cecs.anu.edu.au/~bdm/data/planegraphs.html). The uncompressed files are checked against pinned SHA-256 hashes and record counts. The first input directory holds the non-Hamiltonian files, and the second holds the a-edge files. Both may be the same directory.

```sh
curl -fsSLO 'https://users.cecs.anu.edu.au/~bdm/data/nonham{38,40,42,44}m4.pc'
curl -fsSLO 'https://users.cecs.anu.edu.au/~bdm/data/planarcubic_aedge_{16,18,20,22,24,26,28,30,32}.pc'
curl -fsSLO 'https://users.cecs.anu.edu.au/~bdm/data/planarcubic_aedge_{34,36}.pc.bz2'
for n in 34 36; do
    bzip2 -dc "planarcubic_aedge_${n}.pc.bz2" > "planarcubic_aedge_${n}.pc"
done
for name in caps resources unique; do
    c++ -O3 -std=c++20 "order50-${name}.cpp" -o "order50-${name}" || exit 1
done
python3 order50.py . . .
```

The [four-contact table](four-contacts.md) separately excludes forbidden marked edges at orders 16 through 22. The cut proof also uses the separate [uncut order-50 and order-48 certificates](bridgeless-seven.md). The projections, searches, and complete theorem are outside Lean. Nazeeh Abdul-Hadi specified the unrestricted conjecture and the all-mesh counterexample standard. OpenAI Codex developed and checked the factor projections, joint resource bounds and finite calculations. The unrestricted question remains open.
