# Certifying a choice of geometric flip from planar angles

Take a simplicial convex 3-polytope with a marked triangular facet F and a required pair of its sides. We seek a vertex mesh with a Hamiltonian dual cycle using a different pair at its tetrahedron on F, as in the [cycle splice](family.md). The following sufficient test works over every realization of a given combinatorial type.

Fix a vertex a and pull all boundary triangles missing a to a. Project them centrally from a onto a plane strictly separating a from the other vertices. They form a straight-line triangulation of a convex polygon, with one triangle per cell. Indeed every ray in the tangent cone ends on the far boundary, giving the projected triangulation. The neighbors of a project to the strictly convex polygon corners because their rays are exactly the extreme rays of the tangent cone. No other vertex projects to its boundary: such a ray would be in a facet plane through a and the only other vertices there are corners joined to a. Simpliciality also makes each projected triangle nondegenerate. Projections of different vertices are distinct by extremality. This construction permits additional coplanar quadruples.

For two triangles sharing the projected side cd let b and e be their opposite corners. They lie on opposite sides of cd. The union is strictly convex precisely when the sums of its two triangle angles at c and at d are each strictly less than a half-turn. Under that condition the projected diagonals intersect properly. The original segment be crosses the relative interior of the mesh triangle acd: central projection maps the segment bijectively to its projected segment; at the intersection the point lies on the ray through the relative interior of cd and lies in the polytope, short of that ray's far endpoint. Equality at the far endpoint is impossible, because cd is an exposed polytope edge and b,e are different vertices. The segment therefore crosses strictly between a and that endpoint. The old pair of tetrahedra is a convex triangular bipyramid and its strict two-to-three flip is legal.

Try each candidate shared side in the pulled disk. Form the three proposed new cells, keeping every other old cell, and test for a spanning dual cycle using an allowed side pair on F. Keep the sides giving validated cycles. The angle test asks whether all these sides could fail at once. Give each angle of the projected triangulation a positive real variable, in units of a half-turn. Impose sum one on every triangle, sum two at each interior vertex, and sum strictly below one at each polygon corner. For each kept side impose the disjunction that at least one of its endpoint angle sums is at least one. If this rational linear system with disjunctions is infeasible, some kept flip is strict in every realization. It need not be the same flip across all realizations. Feasibility of the relaxation is inconclusive.

[The checker](cap-angles.py) reads the residual triangulations from the direct [plantri census](cap-census.cpp). It reconstructs the missed marked pairs from the [Python cycle enumerator](cap-census.py), checks witnesses after individual flips, and requires an exact unsatisfiability verdict from Z3 for each remaining pair. For orders 14 through 17 the checks respectively use 18/18, 16/16, 20/20, and 15/12 candidate flips for the two outstanding pairs in each order. Thus the direct unmodified-cone and boundary-cycle census, supplemented by this single-flip test, covers every mark in every four-connected simplicial chamber through 17 vertices. The angle argument alone leaves residuals at order 18.

Use Python 3.10 or newer, z3-solver 4.15.3.0, and plantri 5.8. From the problem folder:

~~~sh
c++ -O3 -std=c++20 gluing/cap-census.cpp -o /tmp/cap-census
for n in 6 7 8 9 10 11 12 13 14 15 16 17; do
  plantri -c4a "$n" | /tmp/cap-census
done > /tmp/cap-census-report
awk '/^residual /{print $3,$4}' /tmp/cap-census-report | python3 gluing/cap-angles.py
~~~

Nazeeh Abdul-Hadi selected the unrestricted problem and its all-mesh negative criterion. OpenAI Codex developed and tested this conditional flip certificate. The proof and exact linear-arithmetic computations are outside the current Lean verification.
