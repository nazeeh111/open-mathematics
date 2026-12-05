# No fixed number of vertices meets all cells of a Hamiltonian mesh

For every integer $k\ge1$ there is a rational simplicial convex 3-polytope with a **regular Hamiltonian tetrahedral cycle** for which **every** vertex-only tetrahedralization with a Hamiltonian face-adjacency path needs more than $k$ vertices to meet all its tetrahedra. The same conclusion holds for meeting all its **interior edges**. The exclusion ranges over nonregular as well as regular tetrahedralizations and over every choice of the $k$ vertices. The coordinates can be taken in general position.

Here is the quantitative statement. Fix $k\ge2$. For all sufficiently large odd $N$ the construction gives a polytope of order $O_k(N^2)$. In an arbitrary vertex-only tetrahedralization $T$, mark any set $A$ of at most $k$ vertices. Let $p(T)$ be the least number of vertex-disjoint paths covering its tetrahedron dual, $h$ the number of its tetrahedra missing $A$, and $s$ the number of its interior edges missing $A$. Then
$$
                 p(T)+\min(h,s)\ \ge\ N^2/4 .
$$
In particular a Hamiltonian mesh has at least $\lceil N^2/4\rceil-1$ missed cells and at least that many missed interior edges. A pulling cone has $h=0$, illustrating the other side of the tradeoff. The case $k=1$ follows from $k=2$. [Pooling the angular budgets](owner-growth.md) gives a sequence requiring at least $cV^{1/18}$ marked vertices to meet all tetrahedra, where $V$ is the hull vertex count. [Recursive amplification](owner-shortness.md) makes the maximum fraction of a restricted mesh visited by a path arbitrarily small.

## The convex hull and its positive mesh

Put $B=\binom{k}{2}$. Start with the [rational host and panel construction](owner-panels.md). It gives $J=k+2B+1$ vertex-disjoint triangular facets with unit normals $n_j$ such that every three normals are linearly independent. At each facet attach a shallow convex cap. Its planar footprint contains a parallelogram $Q_j$, divided into $N^2$ equal parallelogram cells by an affine square grid. Each cell is triangulated. Attach a copy of the fixed protected disk on each roof triangle. For the lower bound select just one of the two disks in each grid cell.

The disk consists of the 37 triangular facets of the capped McKay piece other than its attaching triangle. Their adjacency graph is a non-Hamiltonian cubic graph minus one node. There is no spanning traversal between two of its three external ports: restoring the missing node would close a Hamiltonian cycle. Its attaching sides are true hull edges. Each disk vertex off that triangular rim is private to its disk. Such a vertex has no hull neighbor outside the disk except on the rim. Each of the 37 facets contains a private corner and belongs to no four-clique of hull edges. The last assertion is checked on the finite capped graph. Any common fourth neighbor of a final facet would be a neighbor of its private corner, hence a label of the same disk; its three rim labels already have all three sides in the capped graph. [Original graph and verification](../hard-instance/README.md) · [Patch and footprint checker](owner-panels.py)

These positive-area disk triangles have fixed planar footprints. Within a panel their projected edge directions range over a fixed finite set of size at most $m$, independent of $N$. The endpoints of a protected edge project to points in its grid cell, with projected length at least $\ell/N$ for some $\ell>0$. These statements refer to the **ideal** positions obtained by flattening onto the host facet. Actual positions can lie within an arbitrarily small tolerance $H$ of the ideal positions while all prescribed facets remain strictly supporting. The constants can be chosen uniformly across the finitely many orientations used to attach the panels.

Each capped panel has an explicit pulling cycle: visit successive grid squares by rows and return along the two lateral fans. At attachment, permute its three rim labels to make the pair of contacts at its cap different from those at the host cap owner. Strict triangular seam flips splice the cycles. The capped McKay piece permits more than one pair at its cap, so each protected disk can likewise be attached while retaining a regular Hamiltonian cycle. The written arguments for [the panel](owner-panels.md) and [regular seam splicing](sparse-weights.md#regularity-across-a-triangular-section) apply to every convex realization of this boundary type. The negative bound uses the specified shallow realizations.

## Finding a panel transverse to all owner lines

It suffices to enlarge $A$ to exactly $k$ vertices. Choose a common upper bound $D\ge1$ for all distances involving actual or ideal positions, allowing at most unit displacement of the latter. Choose $\eta>0$ so every triple of unit normals has absolute determinant at least $4\eta$. For any unit vector $d$, at most two of the selected normals satisfy $|n_j\cdot d|<\eta$. Indeed decomposing three normals into components along $d$ and in $d^\perp$ gives three determinant terms, each of absolute value at most $\eta$ in that case.

Discard panels containing a mark, at most $k$ in number, counting their rim vertices as well. For each pair $a,b$ of marks discard at most two more panels by the preceding test with $d=(b-a)/\|b-a\|$. Some panel remains. It contains no mark, and every owner line is transverse to its ideal plane with $|n\cdot d|\ge\eta$. This panel may depend on $A$.

Let $A_0>0$ be a lower bound for the area of any $Q_j$ and put
$$
  \delta=\frac{A_0}{16mBD},\qquad
  \beta=\frac{\eta\delta\ell}{2D^2}.
$$
Impose $D/N\le\delta$, $N\ge28B/\beta$ and $H\le\min(1,\eta\delta\ell/(8DN))$. In the chosen plane each owner line meets at a point $x$. Through $x$ draw the lines parallel to each of the at most $m$ protected-edge directions. There are at most $mB$ lines altogether. Discard every grid cell whose closure comes within $\delta$ of any of them. Its diameter is at most $D/N$, so its whole area lies in that line's strip of half-width $2\delta$. In the parallelogram the strip has area at most $4\delta D$, by integrating its chords parallel to the line. All discarded cells therefore occupy at most $A_0/4$, and at least $3N^2/4$ cells remain.

For a protected edge in a remaining cell, write $u_0,v_0$ for its ideal endpoints and $u,v$ for its actual endpoints. For each owner pair, with the unit direction $d$ above, the exact planar determinant gives
$$
 |\det(d,u_0-a,v_0-u_0)|
 = |n\cdot d|\,\|v_0-u_0\|\,
      \operatorname{dist}\big(u_0,x+\mathbb R(v_0-u_0)\big)
 \ \ge\ \eta\delta\ell/N .
$$
Subtracting $x-a$, a multiple of $d$, justifies evaluating the determinant within the panel plane. Replacing ideal by actual endpoints changes the determinant by at most $3DH$: expand its difference using $u-u_0$ against the actual edge, and $u_0-a$ against $(v-u)-(v_0-u_0)$. The perturbed determinant thus has magnitude at least $\eta\delta\ell/(2N)$. The sine of the angular width of $uv$ viewed about the oriented owner line is this magnitude divided by the product of the distances of $u,v$ to the line, both at most $D$. Every such edge consequently has angular width at least $\beta/N$ for **every** owner pair. This estimate also handles very short segments between the owners: their direction was normalized throughout.

## From angular width to a lower bound on all meshes

If every boundary triangle in a selected disk has an incident tetrahedron meeting $A$, the owner of each triangle is unique: all three of its own corners are unmarked, leaving only the opposite vertex. If the disk has two different owners, its connected triangle dual supplies adjacent triangles where the owner changes from $a$ to $b$. Their shared true edge $e$ is internal to this disk and both $ae$ and $be$ are faces of the tetrahedralization. For fixed $a,b$ the open angular intervals of all such true edges are disjoint. In a common meridian plane, two edges with overlapping intervals would give two crossing chords from opposite owners to opposite locations on the same convex boundary arc. [Complete angular packing proof](owner-meridians.md)

Distinct selected disks supply distinct transition edges. Each remaining mixed disk consumes at least $\beta/N$ of one of the $B$ circle budgets, each of size $2\pi<7$. There are at most $7BN/\beta\le N^2/4$ such disks.

A disk with a missed boundary cell can be charged in two ways. First, a tetrahedron having one protected boundary facet has at most two boundary facets in total: three would make all six of its edges true hull edges, contradicting the facial four-clique exclusion. Thus at most $2h$ selected disks have a missed boundary cell. Second, take the fourth vertex $w$ opposite a missed triangle with private corner $y$. If $w$ lies outside that disk and its rim, $wy$ is an interior edge missing $A$. Otherwise its tetrahedron still has an interior edge because the triangle has no fourth hull neighbor. All pairs of rim vertices are true hull edges, so some private vertex of this disk is an endpoint of that interior edge. Since disk interiors have disjoint vertex labels, at most $2s$ disks can be affected. Together these bounds give at most $2\min(h,s)$ exceptions.

At least $N^2/2-2\min(h,s)$ remaining disks are monochromatic. Their original tetrahedra are precisely cones over their 37 boundary facets from the single owner. Each group has only three possible external dual contacts and forbids transit between distinct ports. A spanning path cover with no endpoint in such a group must visit it in exactly one interval between two ports, an impossibility. Distinct monochromatic disks have disjoint tetrahedron sets: a counted tetrahedron has just one marked vertex and its opposite triangle belongs to just one disk. They therefore contribute distinct endpoint slots. Counting the $2p(T)$ slots proves the inequality.

## Reproduction and scope

The [parameter calculator](owner-packing-bound.py) uses rational lower bounds for lengths, areas and normalized determinants. It computes a sufficient grid size for a specified $k$ without constructing that grid. For $k=4$ it gives the sufficient odd side $N=62755823338759894597633$. This is a conservative existence bound. The full mesh of that size has not been instantiated. The [instance generator](owner-panel-instance.py) constructs smaller complete examples with the same local geometry and traversal and can export the coordinates, facets and tetrahedral cycle. Small replay sizes check realizability and the construction; the quantified negative result uses the inequalities at the certified sizes.

For a local replay and a small fully expanded control, run these commands from the problem directory. The bound and the control have different grid sizes.

```sh
python3 simple/owner-meridians.py
python3 simple/owner-panels.py --owners 4 --side 5
python3 simple/owner-packing-bound.py 4
python3 simple/owner-panel-instance.py --owners 2 --side 3 --max-displacement 1/65536
```

The last command verifies the strict hull and the closed, positively oriented 3,318-tetrahedron mesh on 1,725 vertices, including exact total volume. The [Lean scope](../lean/README.md#angular-packing-for-marked-vertices) covers the chord algebra and packing implications.

All position inequalities can be given slack by making the attached caps thinner than the displacement budget. Small further rational perturbations can avoid every coplanar quadruple and preserve all strict supporting facets and the same error budget relative to the fixed ideal positions. A geometric counterexample to Hamiltonian existence would have to exclude all meshes on a single hull. The present family instead witnesses how many vertices can be necessary to meet the cells of a mesh that exists. Nazeeh Abdul-Hadi specified the unrestricted vertex-only objective and all-mesh exclusion standard. OpenAI Codex derived the angular and counting arguments, designed the panel construction and produced the exact checks.
