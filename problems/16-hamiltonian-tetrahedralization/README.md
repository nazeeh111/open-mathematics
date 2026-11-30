# 16 · Hamiltonian tetrahedralizations

**Partial result, 29 November 2026.** Every [simple convex 3-polytope](simple/) (three edges at every vertex) admits a vertex-only Hamiltonian tetrahedralization, with any one facet prescribed as an endpoint contact. Every convex 3-polytope on at most **15 vertices**, and every convex 3-polytope on at most **26 vertices** with at most one nontriangular facet, admits a vertex-only tetrahedralization with a Hamiltonian path in its face-adjacency dual. Both bounds are computer-assisted. We also give a **157-tetrahedron Hamiltonian cycle** for every convex realization of a particular 84-vertex combinatorial type that defeats all pulling apices. The universal question remains open in this investigation. The [literature audit](literature.md) distinguishes the earlier results allowing Steiner points, assuming general position, or excluding only pulling. [The Open Problems Project, problem 29](https://topp.openproblem.net/p29)

## Arguments and reproducible artifacts

| Result | Argument and checks |
| --- | --- |
| Every simple convex 3-polytope | Color the facet disk with two induced forests, construct a noncrossing Euler tour, realize its local pairings by facet triangulations, and cone from a selected apex. There is also an exact test for which individual apices work. [Proof, algorithm and verification](simple/) |
| All convex 3-polytopes through 15 vertices | A degree-three vertex can be restored even when an incident tetrahedron becomes flat, by switching a diagonal on a boundary quadrilateral. The remaining minimum-degree-four polyhedra have explicit pulling witnesses. At order 15, plantri generated 3,064,701 types. [Reduction](construction.md) · [Census, checker and exact counts](obstruction/small/) |
| Simplicial convex 3-polytopes through 26 vertices | Degree-three removal preserves simpliciality. For a remaining core, either the cubic boundary dual has a Hamiltonian cycle or it is a catalogue exception. For all 83,870 exceptions of orders 38 through 48, a face deletion leaves a certified spanning path. The bound relies on the completeness of McKay's enumeration. [Proof, certificates and independent verifier](catalogue/) |
| A non-pulling cycle on 84 vertices | Four disjoint triangular seams partition the known obstruction construction into five convex pieces. Four local flips splice their tetrahedralizations. The verifier reverses the flips and checks the five cone triangulations from facet incidences, so the same cycle works for every realization of the supplied type. [157-cell cycle and proof](gluing/) · [Integer realization and proof excluding all 84 apices](hard-instance/) |
| Second witness on the integer realization | A placing triangulation, local flips and a Z3 path search gives a 313-cell path. A separate integer-arithmetic checker validates all tetrahedron intersections, boundary, volume and path. [Path, checker and reproduction](hard-search/) |
| A Hamiltonian vertex shelling on the integer realization | A placing order produces a 266-cell spanning path chronological in every insertion. A separate 308-cell Hamiltonian placing mesh admits no chronological path for any order producing that mesh. [Exact search and verification](hard-search/placing.md) |
| Limits of extending placing paths | An explicit 14-vertex polytope defeats chronological traversal for every placing order. A 32-vertex example defeats extension at either or both ends of a prefix path. Each has an ordinary placing Hamiltonian path. [Proofs, search completeness and checks](hard-search/interval.md) |
| Constructions without a size bound | Polytopes whose vertices lie on two disjoint facets admit an explicit path. A spanning path through the facets avoiding one apex also suffices even with polygonal facets. The cuboctahedron is a smallest example in which every apex fails this whole-facet test and subdividing facets succeeds. [Two disjoint facets](two-facets.md) · [Polygonal facet paths](facet-path.md) · [Cuboctahedron witness](obstruction/small/) |
| Limits on counterexample searches | Every polytope has some vertex tetrahedralization with at most two dual leaves. An exact rational-coordinate enumerator covers all face-to-face vertex tetrahedralizations of each supplied instance. Of the cube's 74 labeled tetrahedralizations, 52 have Hamiltonian paths. [Proof, exhaustive cube and prism checks](obstruction/) |

The numerical bounds are success ranges, without a claim that the next order fails. For the 84-vertex result the four copies use one specified 38-node graph and specified attachment maps. Its path constructions provide no reason to exclude other tetrahedralizations of a different candidate.

## How far pulling can fall short

For each k ≥ 4 we construct a simplicial type on 21k+2 vertices. Every realization has a tetrahedralization with a Hamiltonian cycle. Covering the dual of **any** pulling tetrahedralization of the same realization requires at least ⌈(k−1)/2⌉ disjoint paths. The proof gives a triangular attachment that can extend any host path, with a choice of two cycles in the attachment. [Family, reduction and generator](gluing/family.md)

Every simplicial convex 3-polytope with at least five vertices admits a tetrahedralization with a planar, 2-connected dual. Fleischner's theorem then gives a cyclic ordering of its cells using transitions of face-adjacency distance at most two. Such cells always share at least an edge: across a two-step transition they contain two faces of the middle tetrahedron, whose intersection is an edge. The 84-vertex example has 48 pulling apices with 2-connected duals and no face-adjacent spanning path. A seven-vertex example also prevents splitting a prescribed repeated visit by a single incident flip. [Proof and finite test](obstruction/bridges.md) · [Local obstruction](obstruction/jump.md)

## What degree-four insertion can force

An explicit insertion on nine vertices requires discarding at least two cells of the old Hamiltonian tetrahedralization. Keeping all old cells outside its two visible supporting cells also fails, even if both supports can be retriangulated arbitrarily. Two explicit replacement paths work once the middle cell is freed. The positive reduction covers a shared supporting tip, and a degree-at-most-five deletion admitting a dual Hamiltonian cycle suffices in every realization. [Nine-point obstruction and exhaustive checker](degree4/) · [Shared-tip proof](degree4/same-tip.md) · [Low-degree reduction](degree4/low-degree.md)

## Perturbations and the extended 26-vertex bound

For an arbitrary convex 3-polytope, a nearby uniform triangulation specializes to a face-to-face tetrahedralization after its flat cells are deleted exactly when every flat cell is on a supporting facet. Every original triangulation occurs this way. The choices over a fixed original triangulation separate by facet; at a quadrilateral facet, a diagonal mismatch adds precisely one degree-two dual vertex. A single such cell can change whether a Hamiltonian path exists. [Proof and exact examples](specialization/) · [Rational realizations and boundary lifts](specialization/realizations.md)

The 26-vertex bound now includes **one polygonal facet of arbitrary size**, and also polytopes whose nontriangular facets are all quadrilaterals meeting at one vertex. The remaining facets in either class are triangular. For each of McKay's 83,870 cubic exceptions, the independent verifier checks a set of successful pulling apices with no common open neighbor in the triangulated boundary. This gives an apex that works on the actual polygonal hull. The corpus contains 315,849 face-and-path witnesses. [Single polygon and certificates](specialization/catalogue/) · [Quadrilaterals at a common vertex](specialization/quadrilateral-star.md)

## Straight traversals and a truncation rule

A vertex truncation preserves a Hamiltonian cycle under an even-run condition on the incident cells, and every realization of a rim-truncated bipyramid has a pulling Hamiltonian cycle. Straight-line traversal faces a global obstruction: there are general-position examples on 45k+5 vertices where every tetrahedralization needs more than k lines to meet every cell interior, yet an explicit tetrahedralization has a Hamiltonian cycle. [Arguments, exhaustive tests and rational construction](transversals/)

## What one flip can repair

The minimum number of disjoint paths covering all tetrahedra changes by at most one under a vertex-preserving 2↔3 flip. On the 84-vertex integer example, exactly **one flip** suffices: pulling at vertex 10 and flipping across {10,58,62} produces a verified 161-cell Hamiltonian path. On the 21k+2-vertex family, any flip sequence from any pulling to any Hamiltonian tetrahedralization needs at least ⌈(k−1)/2⌉−1 flips. [Exact 84-vertex repair](factors/one-flip.md) · [Flip distance proof](factors/flip-distance.md)

Every simplicial convex 3-polytope admits a pulling tetrahedralization covered by even cycles and at most one path. For polytopes with at most two nontriangular facets, a spanning collection of cycles and at most one path also exists. In the flat annular case the construction gives a Hamiltonian path. [Spanning factors and the connectivity gap](factors/)

## Exact distance from a tree triangulation

If an initial tetrahedralization of a simplicial convex polytope has a tree dual with m cells and diameter d in edges, exactly m−1−d flips suffice and are necessary to reach a Hamiltonian path. The cycle distance is m−1 for m≥2. A prescribed pair of boundary facets can serve as entry and exit, with an exact distance depending on their initial cells. An unbounded subdivided-claw family starts with minimum path-cover number two and requires L flips before any strict improvement, even though an optimal route never increases the cover number. [Proof, qualified boundary moves and checks](descent/tree.md)

## Exact minimum number of cells on stacked polytopes

For any simplicial stacked polytope with m cells in the stacking triangulation and stacking-tree diameter d, the minimum number of tetrahedra over **all** Hamiltonian vertex meshes is 2m−1−d. The proof doubles two triangulated balls to apply Walkup's 3-sphere edge bound. Balanced stacking trees require 2n−Θ(log n) cells at optimum. A [joint solver](obstruction/balance.md) chooses the triangulation and path on rational coordinates and verifies the 13-cell minimum on the three-arm fixture. [Size theorem, prescribed ends and worst case](descent/minimum-size.md)

## An interior-edge condition for a Hamiltonian cycle

A simplicial polytope with at least five vertices admits a Hamiltonian dual cycle if it has a vertex tetrahedralization in which each cell contains at most one interior edge. The circular stars of those edges are disjoint in the dual, and cutting along the remaining bridge triangles produces a tree of tetrahedra and bipyramids. These pieces can be reassembled with a spanning cycle in every convex realization of that type. For arbitrary convex polytopes, a triangulation with at most two interior edges suffices for a Hamiltonian path. Thus a counterexample on n vertices would need at least n cells in every vertex tetrahedralization. [Decomposition and geometric proof](descent/interior-edges.md)

Every convex realization of a bipyramid with at least five rim vertices supports a Hamiltonian tetrahedral path between any two specified boundary facets. Its rim can be skew. The concurrent octahedron shows why six-vertex realizations need a qualification for prescribed endpoints. [Boundary-contact theorem](descent/prescribed-bipyramid.md)

Even for simplicial polytopes with 4-connected boundary graphs, every pulling tetrahedralization can require an unbounded number of paths to cover its dual. The [fragment construction](factors/prime-pulling.md) gives a lower bound of ⌈k/2⌉ paths on 154k+2 vertices.

In a [chain of m concurrent octahedra](gluing/octahedral-chain.md) between two tetrahedral caps, the minimum number of separating ring triangles omitted by a Hamiltonian mesh is exactly ⌊(m+1)/2⌋. The lower bound allows arbitrary triangulations of every chamber. An explicit alternating construction attains it. At every sufficiently close uniform perturbation, allowing at most B omitted rings forces exactly max(0,m−2B) collapsing cells at minimum.

## Verification scope and remaining question

Lean 4.19.0 also reads the published 157-cell cycle and checks cell validity, distinctness, every face adjacency and closure. The kernel independently checks the exact adjacency and spanning-order equivalences for abstract cones, and the integer-sample cubic sign classification and dual path for the explicitly indexed moment-curve family at every size. The [Lean sources and axiom audit](lean/) use no `sorry` or added axioms. The real geometric arguments, graph enumeration completeness, finite computations, and universal conjecture lie outside that formal verification. The 15-vertex bound relies on plantri's isomorph-free enumeration. The 26-vertex bound relies on published cubic graph results and certificate readback.

A smallest counterexample must survive the degree-three reduction. The 84-vertex example shows why failure of pulling alone cannot decide the question even when it occurs at every vertex. The visible-face insertion test needs a compatible old path or suitable supporting tetrahedra. An [eight-vertex seam example](gluing/seam.md) shows why an unrooted path and a cycle on the two sides need additional information to splice. The triangular prism already shows the limit of requiring a cycle in every piece: every tetrahedralization of it has a three-node path as its entire dual. There is no proof here that an arbitrary remaining core has the structure needed for insertion or splicing. A negative solution would need to exclude all admissible tetrahedralizations of one realized polytope.

## Contributions and disclosure

Nazeeh Abdul-Hadi selected the research question and specified the vertex-only, face-adjacency, all-tetrahedralizations standard, the required status check, and the verification and publication criteria. OpenAI Codex developed the partial arguments, wrote and ran the searches and checkers, reconstructed the published obstruction, and prepared the Lean formalizations and this research record. McKay's graph data, plantri, and the cited mathematical results supply external inputs. Z3 found the 313-cell path. Its verification uses Python integer arithmetic. This repository records partial work and makes no priority claim.
