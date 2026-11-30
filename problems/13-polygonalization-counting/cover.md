# Rotational covers and winding

Let $S$ be a planar rational point set, with nonzero complex coordinates, and fix the origin as a test point. Consider counting the simple polygons on $S$ that enclose the origin. A branched-cover construction gives an exact correspondence for **curved** polygons. The corresponding unweighted **straight** polygonalization count fails to recover even the residue of that filtered count. The counterexamples below include test points strictly inside the original convex hull.

## The curved correspondence

Remove the branch point $0$ from the two planes. Under $w\mapsto w^p$, each base point has $p$ lifts permuted cyclically by rotation through angle $2\pi/p$. A simple base polygon whose boundary avoids $0$ has winding number $h\in\{-1,0,1\}$ around $0$. Follow the exact curved inverse image of each of its straight edges. A continuous argument for the base curve changes by $2\pi h$ in one traversal, so the lift changes sheets by $h$ modulo $p$. If $h=0$, the inverse image of the boundary splits into $p$ cycles. If $h=\pm1$, it is one cycle through all $p|S|$ lifted points. The inverse image is embedded because the base boundary is simple and the power map has no branching away from $0$.

Suppose now that $p$ is prime and the lifted vertices form a set with a rotational symmetry of order $p$. Ordinary straight polygonalizations are permuted by the symmetry. All nonfixed orbits have size $p$, so the unweighted count modulo $p$ equals the number of invariant straight polygonalizations modulo $p$. This orbit argument applies to the straight count. The winding correspondence applies to a prescribed collection of curved edge lifts.

## Exact parametrization of invariant straight tours

Label each cover vertex by a base label and a sheet index in $\mathbb Z/p\mathbb Z$. An invariant simple straight tour on $pn$ vertices, with $n\ge3$, induces a cyclic order on the $n$ base labels. Indeed the geometric rotation preserves Jordan orientation, so its induced action on the vertex cycle is a shift. This shift has order $p$, hence it is a nonzero multiple of $n$. The quotient of the vertex cycle therefore has $n$ distinct labels in cyclic order.

Orient the base cycle temporarily and prescribe a sheet offset $d_i\in\mathbb Z/p\mathbb Z$ along each directed edge. Invariance means the same offset applies at all sheets of that edge. Traversal changes the sheet by $\sum_i d_i$ after one base circuit. If the sum is zero, the edges form $p$ disjoint labelled cycles. Otherwise, primeness implies that they form one labelled cycle through all vertices. Canonicalize the base order by fixing label $0$ and choosing one of the two directions. For this canonical order, every invariant straight polygon is counted once by the nonzero-sum offset lists whose chord cycles are geometrically simple. The projected base order can self-cross, and the offset need not select an angularly nearest lift.

If a base edge avoids the origin and its endpoint arguments differ by strictly less than $\pi$ on the shorter arc, the actual curved lift selects the angularly nearest endpoint in the appropriate orbit. A straight segment between those lifted endpoints need not stay disjoint from the other chords. With $p=2$, start with roots $(3,3),(3,1),(5,8),(-9,8)$ and number their antipodes $4,5,6,7$ in the same order. The base squares in label order are
$$
(0,18),\ (8,6),\ (-39,80),\ (17,-144).
$$
Base tour $01230$ is simple and has winding one. Its nearest straight lift is $012345670$, in which edges $12$ and $70$ cross.

The reverse failure is also possible. Start with roots $(6,7),(6,6),(-3,9),(7,2)$ and base squares
$$
(-13,84),\ (0,72),\ (-72,-54),\ (45,28).
$$
Base tour $01230$ has a crossing between $12$ and $30$. Its nearest straight lift $012745630$ is simple.

## Failures after summing and reducing modulo the prime

A termwise discrepancy could in principle vanish after summing modulo $p$. The following exact counts show that it need not.

| Prime | Base points | Straight polygons on the expanded set | Rotation-invariant straight polygons | Base polygons enclosing $0$ |
|---|---|---:|---:|---:|
| $2$ | $(-33,-56),(-32,126),(-40,42),(8,-6)$ | 122 | 8 | 1 |
| $3$ | $(80,72),(1232,-360),(-2755,-936)$ | 99 | 3 | 1 |

For prime two, the root representatives are $(-4,7),(7,9),(3,7),(-3,1)$ and the second sheet consists of their antipodes. The quotient orders $01230,01320,02130$ have respectively four, three, and one invariant simple straight lifts. Only the last quotient order is a simple base polygon, and it contains the origin. The eight invariant tours give residue zero, whereas the desired answer is one. Keeping only angularly nearest offsets still leaves two connected simple straight lifts. One projects to the self-crossing order $01230$.

For prime three, interpret a rational coordinate pair $(x,y)$ as the complex number $x+iy\sqrt3$. This invertible linear coordinate scaling preserves all segment crossing and containment tests. The root representatives are $(-4,2),(-4,6),(5,8)$, and taking complex cubes gives the displayed base triangle in the same coordinate convention. Its unique simple polygon contains the origin. The full expanded set, uniformly scaled by two, consists of the three successive sheets
$$
\begin{array}{lll}
(-8,4) & (-8,12) & (10,16)\\
(-2,-6) & (-14,-10) & (-29,-3)\\
(10,2) & (22,-2) & (19,-13).
\end{array}
$$
The offset lists $(0,0,2),(0,1,0),(1,1,2)$ over base order $0120$ are the three choices yielding invariant simple straight tours. Only $(0,0,2)$ is the angularly nearest choice. The unrestricted count modulo three is zero. No approximation to the rotation or to the input coordinates is used.

For every $p$, a simpler example outside the base hull uses distinct vertices on a short arc of a circle centered at $0$. They enclose no origin-containing polygon. All root-orbit points lie on a circle and have one straight polygon, which is fixed. The interior-origin fixtures above address the case left after an easy hull-membership check.

## Limits of straightening

The angular-order base tour has a nearest-edge straight lift when the origin is strictly inside the base hull and all base rays are distinct. Consecutive base angular gaps are then smaller than $\pi$. Their corresponding gaps in the sorted cover are smaller than $\pi/p$, and the straight cover edges lie in distinct angular sectors. This gives a single canonical simple tour rather than a correspondence for arbitrary base polygons.

One can approximate the curved inverse image of a fixed simple polygon with sufficiently fine subdivisions and straight chords. The required subdivision vertices depend on which base edges the polygon uses. Adding a subdivision for every candidate edge to an ordinary point-set query makes all its vertices mandatory, including those on unused base edges. Also, changing root representatives does not change the orbit point set. Small perturbations preserving the labelled order type preserve the crossing tests and the counterexamples. These observations leave open constructions that impose a different geometric encoding or introduce a separate way of filtering polygonalizations.

Run `python3 -B verify_cover.py` in this directory. It computes the ordinary polygon totals by exhaustive enumeration, checks fixedness directly under sheet rotation, and compares the resulting invariant edge sets with the offset enumeration. It also verifies the two nearest-edge crossing discrepancies using exact integer determinants.
