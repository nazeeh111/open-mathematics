# One insertion can eliminate every Hamiltonian cone

There are convex 3-polytopes in general position for which deleting a single degree-five vertex changes the optimal pulling path-cover number from two to one. The same holds for degree four. Reinserting the vertex therefore destroys **all** successful pulling apices, including any chance to pull from the inserted point. The examples reach every enlarged order at least 87 with minimum degree at least four on the enlarged hull.

## The 84-point example

Use the [integer realization](../hard-instance/) of the obstruction of Escalona, Fabila-Monroy and Urrutia. It has 164 strict triangular facets and four vertex-disjoint boundary patches. The dual of each patch is a certified non-Hamiltonian cubic graph minus one node; at most three edges lead out. Any unreduced patch visited by a spanning path with neither endpoint inside would have to be traversed between two attachment nodes, giving a Hamiltonian cycle after replacing the missing node. Deleting the boundary triangles of an apex leaves at least three intact patches. Two endpoints cannot accommodate them. This proves failure of every pulling cone on the full hull, and relies on the published obstruction.

Now remove vertex 6. Its five incident facets are replaced by 0-4-10, 0-9-10 and 9-10-11. The reduced simplicial hull has a Hamiltonian cone at 30: its complete 158-cell order is obtained by adjoining 30 to each consecutive triple in the [certificate](deletion84-witness.json). Similarly deletion of 10 replaces its four incident facets by 4-6-11 and 4-7-11 and recovers a Hamiltonian cone at 30. [Degree-four certificate](deletion84-degree4-witness.json)

The [full census](deletion84.py) tests pulling apices by deleting their incident triangles from the boundary map. It checks the new supporting facets by exact determinants and assembles paths by testing all possible visits through the sectors of the hard instance. Every positive order is checked for coverage, distinctness and successive triangular contacts. Run `python3 degree4/deletion84.py --table` from the problem directory. Of 6,972 deletion–apex pairs, 938 succeed. Removing any of 80 vertices restores at least one Hamiltonian cone. The only four deletions that leave every cone unsuccessful are 5, 25, 45 and 65. Across the entire census, the successful apices are exactly the sixteen vertices that originally had degree four.

| Degree of deleted vertex | Vertices tested | Deletions restoring a cone | Successful deletion–apex pairs |
|---:|---:|---:|---:|
| 4 | 16 | 16 | 184 |
| 5 | 36 | 32 | 376 |
| 7 | 20 | 20 | 234 |
| 8 | 8 | 8 | 96 |
| 11 | 4 | 4 | 48 |

These deletion results concern the listed realization. The loss of all cones after reinsertion follows from the full boundary type alone.

The [one-vertex bound](cone-cover-change.md) implies that the best cone after reinsertion has a cover of exactly two paths. At apex 30 itself the [known single forward flip](../factors/forced-repair.md) gives an unrestricted Hamiltonian path. In the integer realization these flipped base facets have indices 31 and 37. The one-flip construction is earlier work in this project; the deletion witnesses identify a transition to this obstruction. [Bounds after changing the apex](cone-sensitivity.md)

## Every enlarged order at least 87

Keep the scaffold facet F=0-1-5. It is outside the four protected patches and is a strict facet in both the original and the smaller realizations. It avoids 6, 10 and 30. Replace F on both hulls by the same simplicial cap, the boundary of an s-gonal bipyramid with one facet removed, for any s≥4. This adds s−1 vertices. Glue the removed facet to F, matching the north pole to 0. The simultaneous rational projective gluing and strict-support argument are given in the [chain construction](pentagon_search/chains.md). Applying it to the common triangle produces the required hull both before and after the single deletion. Each new vertex has degree at least four. The inserted vertex keeps its original neighbors. Every apex still leaves at least three old patches intact, because none of their facet triangles was changed and their old vertex sets remain disjoint.

It remains to extend the two positive paths. The boundary dual of an s-gonal bipyramid is a prism: two cycles of s nodes joined by corresponding rungs. For any pair of incident edges at a prescribed node there is a Hamiltonian cycle using both. Choose two consecutive rungs and take the two long horizontal paths joining their ends in their respective layers. To use both horizontal contacts at the prescribed node, choose the rungs away from it. To use its rung and one horizontal contact, take the other rung on the side opposite that contact. Removing the node thus leaves a spanning path between any two prescribed attachment faces. In the smaller cone, replace the one cell over F in its Hamiltonian order by cones over that cap path. On the full hull after the one-flip repair at apex 30, the cell over F is still present, since its facet index is zero. Make the same substitution. Both paths keep every interface they use. The full hull therefore has exact distance one from its nearest pulling cone to a Hamiltonian mesh, and its minimum pulling path-cover number is exactly two.

Run `python3 degree4/insertion-family.py 87 --json` to emit integer general-position coordinates; use `--deletion 10` for the degree-four construction. The [constructor](insertion-family.py) verifies the path substitutions and the exact two-to-three cell-set difference. To remove accidental coplanarities after gluing, scale the rational coordinates to integers, then add a common sufficiently small positive multiple of (i,i²,i³) to point i, with indices starting at 1. Each orientation is an integer polynomial of degree at most three, whose cubic coefficient is a nonzero Vandermonde determinant. The explicit factor in the program dominates the sum of the absolute values of its positive-degree coefficients: expand a determinant of three differences, each coordinate bounded by twice the scale bound, into its six products. Thus all previous strict signs persist, and every originally zero determinant acquires a strict sign. The integer output includes the final common scaling.

## Formal scope

Run `lean Deletion84.lean` in the Lean folder with Lean 4.19.0. The [finite proof](../lean/Deletion84.lean) checks the coordinates, all 162 strict supporting triangles after deleting 6, coverage of the retained vertices, and the order of the 158 bases at apex 30. The real-geometric consequences of Euler's bound and coning, the sector census and the extension to unbounded order are written or computational arguments outside that Lean theorem.

Nazeeh Abdul-Hadi specified the universal vertex-only question and the standard for an all-mesh counterexample. OpenAI Codex developed the deletion analysis, enlargement and verifiers. Every full hull in this construction has a Hamiltonian tetrahedralization. The unrestricted conjecture remains open.
