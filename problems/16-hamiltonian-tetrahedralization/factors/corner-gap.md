# A traceable boundary can defeat every pulling apex

There is a simplicial convex 3-polytope with **283 vertices** and a Hamiltonian path through its 562 boundary facets for which **no vertex cone** has a Hamiltonian face-adjacency path. Its minimum cone path-cover number is exactly two. On the same hull an unrestricted vertex-only tetrahedralization has a [523-cell Hamiltonian cycle](terminal-cycle.md). These statements hold for every convex realization of the specified boundary type. In every realization its [minimum flip distance from a cone is one](traceable-one-flip.md). [Integer realization and verification](traceable-cover-coordinates.py)

## The boundary construction

Start with the [66-vertex seed](traceable-boundary-example.md). Its boundary dual H has a spanning path and a specified collection D of 31 triangular facets covering every primal vertex. No member of D is an endpoint of any spanning path of H. The seed proof restricts the endpoint locations for every path, using local finite searches on the stated 3-port fragments. [Seed certificate](traceable-boundary-example.json)

Replace each d=ABC in D by the boundary of an octahedron with ABC removed, using three new opposite vertices. Of its seven triangles, four contain an odd number of opposite vertices and three contain an even number. Call these the majority and minority classes, respectively. Adjacent triangles have opposite classes, and only majority triangles own the original sides AB, BC, CA. Stack a fresh tip on each of the four majority triangles. This gives 283=66+7·31 vertices. Each replacement is a triangular connected sum and each stacking subdivides one triangle. Thus the boundary is a simplicial sphere and its graph is 3-connected planar; Steinitz gives a convex realization. The provided integer points verify realizability directly.

Lift the seed boundary path. Every d in D is visited internally between two distinct ports. A cube with one node deleted has a spanning path between any two neighbors of that node: open a cube Hamiltonian cycle at that node and permute its three coordinate directions. A triangle expansion then replaces any visited node by all three corners between its old contacts. The resulting 562-facet path is in the [certificate](traceable-cover.json).

Group the final triangles by their ancestor in H. Each group has at most three exterior contacts. In projecting a path, keep its internal visit to a group if it has one, otherwise keep a terminal visit. Two internal visits would require four distinct cut edges. The discarded visits are global ends, so the projection after trimming gives a path through the groups once each. When an entire path lies inside a group, it can represent that single group. This argument also works on covers: discard a wholly contained path if another visit already represents its group. Projecting never increases the number of paths.

## Excluding all three kinds of apex

The base facets of the cone at q are exactly the boundary triangles avoiding q. Their edge contacts determine the cell dual. When q lies on a majority triangle before stacking, exactly one of its three children survives at q. That child has at most one neighbor and must use an endpoint slot.

* **Original vertex.** Choose d in D incident to q. Two of its majority triangles contain q, hence its group needs at least two endpoint slots. Yet the surviving group has at most one exterior contact, on the side of ABC opposite q. A spanning path with both ends in the group would have to leave and return through distinct contacts to visit the nonempty exterior.
* **Private octahedron vertex.** In its group two majority triangles again supply forced ends. Every seed group survives. A spanning path with both ends in this group and at most three cut edges can make only two terminal visits there. Projection retains one of these visits and yields a spanning path of H ending at d, contrary to the seed property.
* **Stacking tip.** First contract the intact stacking triangles elsewhere. The proposed path projects to a spanning path with its own majority triangle t deleted. In the affected octahedral disk minus t, the two color classes now have equal size. Let k be the number of used exterior contacts; all are on majority nodes. Let a,b count global endpoints of the majority and minority colors in the disk. Counting used degrees on the two sides of the bipartition gives k=b−a. If there are i internal visits, counting entries and exits gives k=2i+a+b. Thus i=a=0. There must be a terminal visit since the group is nonempty. Keeping it when projecting all the octahedral groups again makes d an endpoint in H.

The [checker](traceable-cover.py) constructs the labels, checks all 66, 93 and 124 apices in the respective classes, and verifies the covering path on the boundary. The inherited boundary order yields two paths at 124 apices. For example, at apex 69 the certified lengths are 33 and 526. The [direct coordinate replay](traceable-cover-coordinates.py) also checks the unrestricted cycle on the same general-position integer hull.

## Reproducing the 283-vertex comparison

From the problem directory, the following commands reconstruct the seed and all three classes of pulling obstruction, build the unrestricted cycle, verify the coordinates and then test the two complementary flips.

```sh
python3 factors/traceable-boundary-example.py
python3 factors/traceable-cover.py
python3 factors/terminal-cycle.py
python3 factors/traceable-cover-coordinates.py
python3 factors/traceable-one-flip.py
```

The [Lean guide](../lean/README.md#boundary-path-covers-and-the-283-vertex-example) gives the kernel checks and their scope. The [terminal certificates](seed-terminal-verification.md) independently replay the exclusions used to identify seed nonendpoints.

## The upper gap at larger cover numbers

Let H now require p boundary paths. Suppose a set D of facets that never contain an endpoint slot in an optimal p-cover meets every primal vertex. In this statement a facet *is a node* and being an endpoint means occupying the first or last position of some covering path. Use a larger bipartite disk at each selected facet: in the octahedral disk above, replace each of its three port triangles by a further octahedral disk. Choose the two-coloring to continue the original one across each old contact. Each replacement has its three port nodes in the color of the replaced node. The resulting disk has 25 triangles, 13 majority and 12 minority, with only majority ports. It permits any prescribed two-port transit by successive path lifts. Every private primal vertex lies on at least two majority triangles; each old boundary corner lies on four. Indeed replacing each of the two majority port facets at that corner increases its majority incidence by one. Stack once on each majority triangle.

The new boundary has optimum p by lifting and contraction. Suppose a cone had a cover with at most p paths. At a private vertex, all seed groups survive. If a whole path in its group is discarded under projection, H obtains fewer than p paths. If it represents the group alone, d becomes a singleton endpoint. Otherwise at least two leaves use endpoint slots and at most three contacts permit no internal visit when both leaves occur in terminal visits. Retaining one makes d an endpoint. At a stacking tip use the balanced puncture as before: a path wholly in the puncture either represents it alone or can be discarded in favor of another visit. If no whole path occurs, the two counting identities exclude all internal visits. For an original vertex q choose an incident selected group. Its four forced ends and single possible exit imply that at least two paths lie wholly within it. Every group incident to q has at most one remaining exterior contact, leading across its edge opposite q to a nonincident group. Erasing all incident groups deletes only complete paths or terminal portions, leaving at most p−2 paths after contracting the remaining groups. Restoring the full cyclic star of q as one path would give H a cover of size at most p−1. These contradictions prove the cone optimum is p+1 by the [general upper bound](corner-cover.md). The [family of seeds](corner-gap-family.md) supplies the hypotheses for every p.

Nazeeh Abdul-Hadi set the vertex-only question and required an exclusion across all tetrahedralizations for a counterexample. OpenAI Codex developed the nonterminal-facet construction and proofs, and generated and verified the certificates. This example distinguishes boundary paths from Hamiltonian pulling meshes; it does not disprove vertex-only existence.
