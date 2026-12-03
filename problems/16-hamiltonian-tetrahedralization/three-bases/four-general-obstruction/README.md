# A four-base polytope with no single-facet subdivision certificate

**Example.** The 14 integer points in [four-bases.json](four-bases.json) are the vertices of a convex 3-polytope with four pairwise disjoint facets covering its vertices. Triangulating any one true facet, while keeping all other facets as single nodes, never gives a Hamiltonian cycle of boundary faces. Each apex also fails the spanning-path test on the graph of whole facets avoiding it. Nevertheless the polytope has a vertex-only Hamiltonian tetrahedralization with 16 cells.

Number its 15 facets from 0 to 14 in the order in the coordinate file. Facets 0 through 3 are the designated bases, with sizes 5, 3, 3, 3. No three true facets cover the vertices. All five corners of base 0 have degree four. The only vertices of degree three, numbered 12 and 13, belong to triangular base 3. Thus the example already satisfies the selective degree-three peeling condition in the [three-base reduction](../README.md#reduction-and-the-finite-set-of-lengths).

In the lateral dual, junctions 4 through 7 miss the four bases respectively. Their graph, after suppressing the intervening arm triangles, is $K_4$. In the order of the junction pairs $01,02,03,12,13,23$ (using junction indices 0 through 3 here), the six intervening words list the advancing base as
$$
\varnothing,\quad\varnothing,\quad\varnothing,\quad 0,\quad 020,\quad 010.
$$
The junctions themselves advance on bases $\{3\},\{2,3\},\{1,3\},\{1,2\}$ respectively. This is the change from the [nonadvancing-junction theorem](../four-alternating/README.md).

## The obstruction in the true facet graph

Using the facet numbers from the file, the following eight facets are pairwise nonadjacent:
$$
I=\{1,2,4,8,9,11,12,14\}.
$$
Every node in the true facet dual has degree at most five. A closed trail through all facets visiting every facet except possibly one exactly once would use two incident edges at each ordinary node and at most four at the exceptional node. The eight vertices in $I$ therefore need at least 16 incident edges to its complement. The seven vertices in the complement supply at most $2\cdot 7+2=16$ incident edges in total. Equality is necessary, so every selected edge must cross the cut. Facet 3 has neighbors $4,5,6$, of which just 4 belongs to $I$. It cannot supply its required two distinct crossing edges. The same count excludes a spanning even subgraph with only one node of degree greater than two.

If triangulating any one polygonal facet $Q$ gave a Hamiltonian boundary cycle, contracting its triangle visits would produce the forbidden closed trail through the true-facet dual. Crossings between $Q$ and its exterior use distinct true sides, and each other face occurs just once. Thus the obstruction includes every possible triangulation of $Q$. The [mixed-facet criterion](../../specialization/mixed-facets.md) does not apply here.

## The Hamiltonian tetrahedralization

Pull from vertex 0 and triangulate each facet missing 0. The following tetrahedra, in path order, use the vertex numbers in the coordinate file.

```text
(0,5,6,7)    (0,1,5,6)    (0,1,2,5)    (0,2,5,9)
(0,2,3,9)    (0,3,8,9)    (0,3,4,8)    (0,4,8,11)
(0,8,11,12)  (0,11,12,13) (0,10,12,13) (0,7,10,13)
(0,5,7,10)   (0,5,9,10)   (0,8,9,10)   (0,8,10,12)
```

Removing 0 from the listed tetrahedra gives a triangulation of each true facet missing 0. Rays from 0 to the far boundary therefore show that the cones fill the polytope and meet face to face. Each consecutive pair shares three vertices and hence a triangular face. The return to some polygonal facets in this ordering explains how the path survives the whole-facet obstruction.

Run `python3 check.py` from this directory. The [checker](check.py) recomputes every supporting plane by integer determinants, verifies the cyclic order and extremality of all corners of its facets, and derives the facet dual. It checks the independent-set proof and separately searches for exterior path covers at all 15 hubs. For the whole-facet variant, it exhausts vertex-simple paths on the antistar of each of the 14 apex candidates. Finally it verifies that the base triangles listed for each nonincident polygon are one of its corner triangulations, that every cone cell has nonzero determinant and that successive cells share a face.

Nazeeh Abdul-Hadi selected the universal vertex-only question and required any counterexample to exclude every admissible mesh. OpenAI Codex constructed this example to distinguish two boundary tests from the existence of a Hamiltonian mesh. The example and its finite checks are outside the current Lean verification.
