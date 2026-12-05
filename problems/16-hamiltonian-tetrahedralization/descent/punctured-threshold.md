# Restoring one omitted cell in a vertex cone

Let u be an apex of a cone mesh of a convex simplicial 3-polytope. Suppose the facet disk opposite u has a face f and the cone cells *other than uf* admit a spanning path. Choose an interior corner a of f. Its disk star consists of d sectors, one per incident base triangle. A sector has exactly one possible exterior contact in the cone, across its side opposite a. Number the sectors cyclically with uf numbered 0.

At d=3 a spanning traversal can always be restored locally. The remaining two sectors have at most one exterior contact each. If they occur consecutively, insert 0 between them. Otherwise each is a global endpoint, and either can be extended by 0. At d=4 a local restoration is also always possible and allows coplanarities, by the [four-sector absorption proof](punctured-bypass.md).

At **d=5 in general position**, all but the following arrangement of the given traversal guarantee a Hamiltonian mesh after changing only this star. The path visits the four retained sectors in two runs, 1–2 and 3–4. All four of their exterior contacts are used. The portion of the path between the two runs connects ports **1 and 4** or **2 and 3**. Even in this arrangement a particular geometry or a different exterior traversal may permit a repair. The ten-vertex example below shows actual impossibility under the sole constraint of retaining the exterior tetrahedra.

**Several omissions.** The degree-three and degree-four results can be iterated. Choose any number of pairwise triangle-disjoint interior stars of those degrees in the base of a vertex cone. Omit one triangle in each. If the remaining tetrahedra admit one spanning path, the full polytope has a Hamiltonian vertex mesh. Each repair preserves its port triangles and the exterior mesh, so at the next star there is still a spanning path of the currently retained cells. No assumption on the number of visits at any star is needed.

On the [76-vertex type](../gluing/shared-seams.md) every original pulling apex fails. At apex 8, omitting base triangle 1-40-44 gives a path through the other 143 cells; its corner 44 is interior of degree four. The [replay](puncture76.py) checks 562 such apex/omission certificates distributed over 16 apices. One local change thus suffices to reach a Hamiltonian mesh from each of these cones, allowing the four-cell switch at alignment. In general position it is a forward flip, since a successful unchanged cone is excluded.

## The five-sector argument

Inside the punctured star the four cells form the row 1–2–3–4. The maximal path visits partition that row into intervals.

* For one visit the five-sector theorem supplies a path with any two required ports. An endpoint visit may specify a second port arbitrarily and leave that end free. [General-position geometric proof](link-triangulation.md)
* If there is a singleton visit at 1 or 4, it has at most one exterior contact, so it contains a global endpoint. Extend that endpoint by 0. A partition with three visits has such a singleton: the only nonsingleton has size two and cannot contain both 1 and 4. Four visits would require four endpoints.
* Two visits with lengths one and three have an end singleton. The only remaining partition has two visits of length two.

For the last partition keep the original five-cell cycle. Use its paths 1–0–4 and 2–3 to connect the alternate pairs (1,4) and (2,3). If all ports are occupied, the exterior consists of one path between the old runs and two tails. The new local paths join everything unless the exterior connector itself joins one of the new pairs. If it does, this particular choice closes a separate cycle.

When at least one local endpoint is free, a Hamiltonian path always exists. For example, suppose the only missing contact in the first run is at 2. With contacts 1,3,4 the two possible decompositions (4–0–1, 2–3) and (1–2–3, 4–0) each realize one two-contact path and one path with a free end. The free-ended local path uses port 3 in the first choice and 4 in the second. Choose that port different from the port of the exterior tail. This joins the entire exterior connector and the tail into a single path. If both local runs have a free end and neither can be extended directly into 0, the remaining contacts are 1 and 4. Use 1–2–3 and 4–0, one at either end of the exterior connector. Reflection or direct extension at 1 or 4 covers the other orientations.

The [Lean certificate](../lean/PuncturedVisits.lean) checks all sixteen labeled connector and tail patterns of the two-run case, allowing reorientation of path pieces. Fourteen have a spanning path preserving the connector. The two exceptions already fail with free endpoints in the graph consisting just of the five-cycle, connector and tails. This graph calculation alone cannot exclude a different geometric mesh.

## A sharp obstruction with a genuine boundary traversal

Use the [ten-point coordinates and five frozen exterior cells](../degree4/pentagon_search/frozen.py), set u=q, a=x and f=01x. The following sequence is a spanning path through every boundary facet except f, in the indicated labels:

```text
4qt  24q  2hq  1hq  1qw  qtw  1tw  01t  04t  04x  34x  234  23x  12x  12h
```

The q-star is the initial contiguous block. Its removal leaves a spanning path over the nine cone cells except q01x. The two star visits at x use (1,2) and (3,4), and the outside cell 234q connects ports 2 and 3. Exactly eight geometric tetrahedralizations retain the five exterior tetrahedra. None has a Hamiltonian dual path with *any* endpoints. One exterior omission suffices for a Hamiltonian mesh of the whole hull. Thus valence five is the first failure of unconditional local absorption at a selected interior vertex, even when the starting path comes from a terminal block of an actual punctured boundary traversal. [Coordinate and incidence replay](punctured-threshold.py) · [Eight-case finite exclusion in Lean](../lean/FrozenInsertion.lean)

Run `python3 descent/punctured-threshold.py` from the problem folder and `lean PuncturedVisits.lean` from the Lean folder with Lean 4.19.0. A [separate finite search](punctured-five.py) tests the stronger requirement of preserving each original pair of contacts in specified geometric fillings. The 45 failures among 186 uniform orientation types for the fully prescribed pairs are failures of that collection of fillings; complete geometric exclusion for the displayed coordinates uses the exhaustive eight-case check.

Nazeeh Abdul-Hadi specified the universal vertex-only question and required that a counterexample exclude all permitted tetrahedralizations. OpenAI Codex derived the restoration tests and connected the earlier ten-point fixture to the punctured-boundary traversal. The geometric argument and the unrestricted existence question remain outside the Lean graph theorem.

## All three corners can fail simultaneously

In a [13-vertex general-position hull](three-locked.py) there is a punctured boundary path with a terminal star at u. Removing that terminal block gives a path in the u-cone with the central cell uabc omitted. Each of a,b,c has disk degree five. For each choice of corner there are exactly seven fillings of its region. None produces a Hamiltonian mesh if all cells outside that one region stay in place, even with free endpoints and arbitrary rerouting. The three alternate cones at a,b,c themselves do have Hamiltonian paths.

Changing two neighboring regions can suffice. More precisely, the union of the three stars consists of ten original tetrahedra. Retain the six exterior cells. There are exactly 1,375 fillings and 411 admit a Hamiltonian path. Every successful one omits at least three original cells and this bound is attained. Two forward flips suffice, first replacing uabX and uaXA about edge bA, then replacing ubXA and ubXB about edge AB. No single flip inside the union succeeds. Allowing changes outside the union, two of the nine possible first flips already succeed. The global distance from this cone is one and the distance with the exterior fixed is two.

The [combined enumeration](three-star-repair.py) uses an auxiliary ten-point convex hull on u,a,b,c,X,Y,Z,A,B,C. In the auxiliary cone the same ten cells fill the region and the three remaining cells are uAXZ, uBXY and uCYZ. The combined checker recovers the auxiliary hull facets by supporting-plane tests. Any filling preserving the six interface triangles glues to these three cells on the auxiliary hull, and conversely keeping the three cells leaves precisely the region to fill. All vertices of the 13-point hull outside the ten labels are strictly outside the region, by the original mesh, so no possible local cell is lost in this reduction. The recursion seeds the auxiliary convex hull with the three cells, completes its interior faces using all compatible positive tetrahedra, and tests each full-hull replacement. The two retained exterior leaves force the ends, making the Hamiltonian test short. The five-point move check enumerates both directions of geometric flips from the initial cone and checks the displayed two-step repair.

The [second Lean certificate](../lean/ThreeStarRepair.lean) checks the exact signed circuits for the two flips, all possible first moves retaining the six exterior tetrahedra, the negative graph checks for those first moves, and an 18-cell positive trace. The full 1,375-filling enumeration is verified by the Python checker.
