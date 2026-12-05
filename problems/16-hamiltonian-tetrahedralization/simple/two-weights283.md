# Sparse regular Hamiltonian meshes on the 283-vertex example

On the [stored integer realization](../factors/traceable-cover-coordinates.json), lower vertex 148 to height $-8$ and vertex 149 to height $-1$, leaving every other height zero. The **strict lower facets** give exactly the [560-cell Hamiltonian one-flip repair](../factors/traceable-one-flip.md) with new edge $27$–$149$. The same integer hull supports a regular Hamiltonian mesh obtained from each of 31 distinct choices of the two lowered vertices. Two lowered vertices are optimal here: with a single lowered vertex the only lower mesh is its pulling cone, and every cone on this type fails. Two also suffice on an open dense subset of its realization space. Every convex realization of the boundary type admits a strict regular Hamiltonian mesh with at most three lowered vertices, by the perturbation below.

## Exact first switch on the integer hull

Put $z=148$, $k=149$ and write the two negative heights as $-1,-r$ before scaling. For a hull facet $G$ write $d_G$ for an affine supporting function vanishing on its plane and positive inside. Facets missing both poles switch owners at $r=d_G(k)/d_G(z)$. Facets containing a pole have constant owner throughout $r>0$. The [two-height reconstruction](sparse-weights.md) describes the tetrahedra for every open chamber.

There are 556 distinct positive thresholds. The first facet to switch is $G_c=\{27,143,144\}$, followed by $G_a=\{24,144,145\}$. Their thresholds enclose the chosen ratio:
\[
\frac{3084764489614760678}{38431111682069191403}
<\frac18<
\frac{1899063720362224261}{9159657970824800301}.
\]
The first switch replaces just the two cells on seam $\{143,144,148\}$ by three around the new edge. The [integer checker](two-weights283.py) reconstructs the entire lower hull, checks all 156,240 strict off-cell lifting inequalities, and verifies all 559 consecutive triangular contacts and exact volume. From the problem directory:

```sh
python3 simple/two-weights283.py
python3 simple/two-weights283.py --thresholds
python3 simple/two-weights283.py --all-sites
```

The second command lists the ratios of all eligible facets. The last repeats the upper-bound construction at all 31 selected seed facets, using an exact rational in the first open chamber after each first switch.

## Why the first switch is local in every realization

This argument also applies to any noncofacial pair $z,k$ in a simplicial convex 3-polytope. Translate $k$ to the origin. For every facet $G$ missing $k$, normalize its support as $L_G(v)\le1$ with $L_G$ linear. Then $d_G(k)/d_G(z)=1/(1-L_G(z))$ when $z\notin G$. The earliest facet minimizes $L_G(z)$.

Here is a direct proof that every minimizing facet $G=uvw$ borders the star of $k$. Its three vertex vectors form a basis at $k$. In that basis at least one coefficient of $z$ is positive: a form strictly positive on all nonzero hull vertices exists because $k$ is extreme. Say the coefficient of $u$ is positive. If the adjacent facet across $vw$ missed $k$, its normalized support $L'$ would agree with $L_G$ at $v,w$ and be strictly smaller at $u$. Evaluating on $z$ would give $L'(z)<L_G(z)$, contrary to minimality. The argument assumes some facet misses both poles. For nonadjacent poles the only exception is the bipyramid with poles $z,k$: if all facets meet the two poles, every rim edge of the $k$-star must have $z$ as the opposite tip, and the two closed fans exhaust the boundary.

In the [octahedral disk](../factors/octahedral-port-flip.md), $k$ has precisely the three incident facets $kBC,kAC,kAB$. Consequently the earliest switching set is a nonempty subset of $G_a=aBC$, $G_b=bAC$, $G_c=cAB$. Every minimizing row gives a strict crossing by the [degree-three exit lemma](../descent/degree-three-exits.md). The old two-cell regions for different winners are disjoint in their tetrahedra. The $G_i$ do not share any side with one another. Thus at the next open ratio the winning rows perform their two-to-three flips independently, including in the presence of a tie. If no further finite threshold exists one may use any larger ratio.

## Ties and a third lowered vertex

For the fixed port pair $acz,bcz$, the local transit succeeds at each singleton winning set and at $\{a,b\}$. The prescribed transit fails at $\{a,c\},\{b,c\},\{a,b,c\}$ by exhaustive path search on the corresponding local cells. This concerns that particular entrance and exit. It gives no exclusion of other choices of heights or global paths. For the specified pair of poles, equality of any two of the 556 positive thresholds is a polynomial equation in the vertex coordinates after clearing the positive supporting determinants. None of these equations is identically zero, because the stored integer point avoids all of them. Each simplicial realization has a neighborhood on which the facet type is constant. Outside the finite union of these polynomial zero sets, an open dense subset of that realization space, the first winner is unique and two heights suffice. Ordinary noncoplanarity of quadruples alone does not test these ratio equalities.

At the first threshold $r_*$ the coarse lower subdivision has one five-vertex bipyramid per winning row. Indeed, on the chamber just below the threshold each original lower tetrahedron remains supported at the wall. For a winning outer facet $G_i$, the plane through its zero-height vertices has the form $-d_{G_i}/d_{G_i}(z)$, so it now contains both lowered vertices and exactly the three zero labels of $G_i$. This merges the two old cells at that row. Other facet comparisons are strict and preserve their tetrahedra: a one-pole support can pick up the other pole only at equality, and a two-pole support through an edge can pick up a third zero label only on a tied facet containing that edge. These wall cells have disjoint interiors and each has its own old tetrahedral pair. Choosing one winning flip and keeping the old split in all other cells gives a Hamiltonian refinement of the two-height subdivision.

To obtain it as a *strict regular triangulation*, select any winning $i$ and let $x_i\in\{a,b,c\}$ denote the other endpoint of its proposed axis $kx_i$. Set
\[
h(z)=-1,\qquad h(k)=-r_*+\epsilon^2,\qquad h(x_i)=-\epsilon,
\]
leaving all other heights zero. For sufficiently small positive $\epsilon$, all three displayed heights are negative and the subdivision refines the wall subdivision: lower-plane inequalities strictly satisfied off each wall cell remain strict by continuity. An unselected five-vertex wall cell does not contain $x_i$, so raising $h(k)$ by $\epsilon^2$ selects its original two-cell split. In the selected cell the axis $kx_i$ intersects the seam strictly. At their crossing the affine height along the axis drops by a strictly positive multiple of $\epsilon$, up to an $O(\epsilon^2)$ correction; the seam heights are unchanged. Thus the lower subdivision chooses the three-cell split around the axis. All wall cells have now been regularly triangulated, and the selected single flip supplies the required path. The argument covers all coordinate realizations of this boundary type, including ties.

Nazeeh Abdul-Hadi selected the unrestricted question and specified the all-mesh exclusion standard. OpenAI Codex derived the first-switch and perturbation arguments, computed the lifting heights, and checked the lower facets and paths. The [Lean subset classification](../lean/OctahedralExitSubsets.lean) checks the seven local port decisions, including exhaustive exclusion of the three unsuccessful port transits. The geometric lifting and full 283-point reconstruction remain outside this module.
