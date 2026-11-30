# Arbitrarily many lines can be required even when a dual Hamiltonian cycle exists

Call a collection of affine lines a **strict cover** of a tetrahedralization if the interior of every tetrahedron meets at least one of the lines. For every integer $k\ge1$ there is an open family of general-position convex 3-polytopes on $45k+5$ vertices with these two properties:

1. Every vertex-only tetrahedralization requires more than $k$ lines for a strict cover.
2. Some vertex-only tetrahedralization has a Hamiltonian cycle in its face-adjacency dual.

The obstruction uses the tetrahedra incident with certain triangular facets. It applies even if their fourth vertices can be chosen separately without checking whether those tetrahedra fit together.

## Generic anchors

For $m>15k$, take $m+2$ anchors in convex position forming a simplicial bipyramid with cyclic rim $a_1,\ldots,a_m$ and apices $b,c$. We require no four coplanar anchors and the following additional condition: no line meets five anchor-to-anchor segments with pairwise disjoint endpoints.

These requirements hold on an open dense subset of a sufficiently small neighborhood of a regular bipyramid. Its triangular supporting facets persist on that neighborhood by strict inequalities; their count is already the maximum for the given number of vertices. For the additional condition, consider any five pairs with distinct endpoints. Write one point on the line of each pair as $p_i$ and the difference of its endpoints as $d_i$. A common transversal with direction $D$ and moment $M=y\times D$ for any point $y$ on it must satisfy
$$ D\cdot(p_i\times d_i)+M\cdot d_i=0\quad(1\le i\le 5),\qquad D\cdot M=0.$$
The linear equations follow by expanding the scalar triple product for coplanarity of intersecting lines. Let $(D_*,M_*)$ be the vector of alternating maximal minors of the five-row matrix with rows $(p_i\times d_i,d_i)$. If $D_*\cdot M_*\ne0$, the matrix has rank five and its kernel cannot contain the coordinates of a transversal.

This polynomial in the chosen endpoints is not identically zero. With the standard basis $e_1,e_2,e_3$, use lines through zero along $e_1,e_2$, lines through $e_3$ along $e_1,e_2$, and the line through $e_2$ along $e_1+e_3$. The resulting equations force $M_1=M_2=D_1=D_2=0$ and $D_3=M_3$. The kernel is one-dimensional and the indicated dot product is nonzero on its nonzero vectors. Distinct endpoints can be chosen on the five lines. The finite product of the polynomials for all such pairings and all four-anchor determinants is therefore nonzero as a polynomial, so its nonvanishing locus is dense and open in the bipyramid neighborhood. In particular rational anchors can be used.

## A finite bound for triangular facets near the anchors

Write $D$ for the diameter of the anchor set. Choose $0<r\le1$ such that

1. no line meets three closed radius-$r$ balls about distinct anchors;
2. no plane meets four such balls;
3. for any five pairs of distinct anchors with all ten indices different, choosing one point from each of their ten balls still gives five secants with no common line transversal.

Such positive radii exist. For the first two properties, failure for arbitrarily small radii would yield collinear or coplanar anchors, respectively: pass to a fixed offending tuple and a convergent subsequence of unit directions or normals. The nearest points to the origin stay bounded since each line or plane meets a fixed bounded region. For the third property use continuity of the finitely many nonzero minor polynomials from the anchor construction. Choose $r$ also smaller than one quarter of the least anchor separation. For the cluster radius one may take
$$0<\varepsilon\le\min\{r/8,\ r^2/(16(D+1))\}.$$

Replace each rim anchor by three vertices in its radius-$\varepsilon$ ball forming a triangular hull facet. Each apex anchor has a single vertex in its ball. Suppose that for every clustered facet a tetrahedron on that facet has been chosen, with its fourth vertex taken from the same global vertex set. Call this fourth vertex the helper. It is outside that particular three-vertex cluster.

Fix a line $L$ and consider the facets whose chosen tetrahedra are strictly hit by $L$. For each such hit, let $l$ be an interior intersection point. Positive barycentric coordinates give $l=(1-\lambda)a'+\lambda b'$ with $0<\lambda<1$, where $a'$ is inside the facet and $b'$ is the helper. Thus an open segment joining the balls of their two distinct anchors meets $L$.

Call an anchor near if its distance to $L$ is at most $r/2$. The number $s$ of near anchors is at most two. An anchor that is not near is called far. Count the different facet clusters hit by $L$ in three cases.

* **Far facet, far helper.** Make a simple graph on the far anchors using the unordered anchor pairs of such hits. This includes an apex anchor if it assists a facet. Fix a nonisolated vertex $a$ and its plane $\Pi_a$ through $a$ and $L$. For any neighbor $b$ choose points $a',b'$ from their cluster balls whose open chord meets $L$; either point can be the facet point. Then $a'$ is off $L$. The plane $\Pi_{a'}$ through $a'$ and $L$ contains $b'$. If $\theta$ is its angle to $\Pi_a$, then
  $$\sin\theta\le\frac{\varepsilon}{\operatorname{dist}(a,L)}\le\frac{2\varepsilon}{r}.$$
  Indeed $a$ is within $\varepsilon$ of $\Pi_{a'}$, and its distance to that plane equals its distance to $L$ times $\sin\theta$. Since the chord meets $L$, $\operatorname{dist}(b',L)\le D+2\varepsilon$. Therefore
  $$\operatorname{dist}(b,\Pi_a)\le \varepsilon+\frac{2\varepsilon}{r}(D+2\varepsilon)<r.$$
  The plane $\Pi_a$ meets the $r$-balls of $a$, all its neighbors, and all $s$ near anchors. Condition 2 bounds the graph degree by $2-s$. Its matching number is at most four by condition 3: five disjoint edges give ten *distinct* anchor balls with five actual chords meeting $L$. If $s=0$, every nontrivial component is a path or cycle on $n\ge2$ vertices, with matching number $\lfloor n/2\rfloor\ge n/3$. There are consequently at most twelve nonisolated vertices. For $s=1$ the graph is a matching and has at most eight nonisolated vertices. For $s=2$ it has none. These vertex bounds also bound the number of different served facet clusters of this first type.
* **Far facet, near helper.** Each of at most $3s$ helper vertex labels may serve several facets. A helper exactly on $L$ cannot serve a far facet: the displayed positive combination would put $a'$ on $L$, while its far anchor is within $\varepsilon<r/2$ of $a'$. For a helper off $L$, its plane with $L$ contains every corresponding facet point $a'$. This plane meets the $r$-balls of all the served far anchors and of all $s$ near anchors. Condition 2 allows at most $3-s$ distinct far anchors per helper label. The total is at most $3s(3-s)$.
* **Near facet.** There are at most $s$ such clusters.

For $s=0,1,2$ the respective totals are bounded by $12,15,8$. Thus a single line strictly hits chosen tetrahedra on at most 15 distinct clustered facets. For a proposed cover by $k$ lines, assign each facet to a line strictly hitting its incident tetrahedron. At most $15k$ clusters can receive assignments. The calculation also works when the helpers are chosen independently for different facets or for different lines. The proof uses the actual small balls, including hits arbitrarily close to a helper. It requires no assumption that the possible lines belong to a prescribed compact search domain.

## Realizing the clusters while preserving a Hamiltonian cycle

Start with the chosen anchor bipyramid, retaining each rim anchor $a_i$ as a vertex. Stack $y_i$ beyond the facet $a_i a_{i+1} b$, then $z_i$ beyond the new facet $a_i y_i b$, taking indices cyclically. To stack means to place the new point strictly outside the chosen facet plane and strictly inside all other facet halfspaces. This keeps all other facets and replaces the chosen triangle by three. Each of the $m$ chosen original facets is used only once. The triangle $a_i y_i z_i$ created at the second stacking survives all subsequent steps.

Both new vertices can be taken arbitrarily close to $a_i$. Approach it inside the relative interior of the facet to be stacked, then displace very slightly to the exterior of its plane. All the other facet inequalities remain strict. This choice can be made in an open set, avoiding all previously determined three-vertex planes to retain general position, and it allows rational coordinates. Apply the construction within the radius established above. Every tetrahedralization of the resulting polytope contains a tetrahedron on each of the $m$ triangular facets, since a triangular facet with only its three vertices admits only its own boundary triangulation. Its strict covers therefore need more than $k$ lines.

Pulling the original bipyramid from $b$ gives tetrahedra $bca_i a_{i+1}$ with dual cycle $C_m$. Each stacking preserves the existence of a dual Hamiltonian cycle. Indeed the added vertex sees exactly the stacked facet, and the opposite vertex of the old tetrahedron on that facet joins the new vertex by a segment crossing the facet interior. This follows by first entry into the old hull across its sole visible facet and general position. The two incident cells form a bipyramid; replace them by its three tetrahedra about this new segment. They form a dual triangle, with the three old external faces going to distinct replacement cells. Replace the old occurrence in the cycle by the three cells in the order joining its two required contacts. This is the cycle form of the [degree-three restoration argument](../construction.md).

For $m=15k+1$ the final count is $3m+2=45k+5$ vertices. The strict stacking and general-position signs persist on an open neighborhood of each sufficiently small realization, where the cluster-radius bound also holds. Hence the obstruction is robust, and it concerns the number of lines needed to visit the cells rather than the existence of a face-adjacent Hamiltonian ordering.

As a consequence the largest, over inputs with at most $n$ vertices, of the minimum strict cover size achievable by choosing the tetrahedralization grows as $\Theta(n)$. For the upper bound, pull from one vertex, first triangulating polygonal facets and fanning its incident facets from that vertex. The triangulated boundary has $2n-4$ triangles by Euler's formula, with at least three incident to the chosen vertex, so pulling gives at most $2n-7$ tetrahedra. One line through an interior point of each suffices. The clustered examples give the linear lower bound even when a Hamiltonian dual cycle is available.
