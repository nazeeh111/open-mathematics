# Absorbing chambers of rank two

**Theorem.** Cut a vertex-only tetrahedralization of a convex 3-polytope at the bridges of its face-adjacency dual. Suppose one chamber has a vertex-only Hamiltonian tetrahedralization and every other chamber has cycle rank at most two. Then the whole polytope has a vertex-only Hamiltonian tetrahedralization. The hull may have any number of polygonal facets. Neither the rank of the host nor the number of attached chambers is bounded.

In particular **every six-interior-edge mesh with at least two positive-rank chambers suffices**. The remaining partitions $4+2$ and $2+2+2$ in the [six-edge assembly table](../descent/path-absorption.md) now follow by rooting at the rank-four chamber or at any rank-two chamber, respectively. Both roots have a Hamiltonian mesh. A vertex-minimal counterexample with a nonsingleton bridge tree can have no leaf of rank at most two: cutting off such a leaf gives a smaller convex hull and the theorem restores it. These are necessary conditions on every mesh of such a counterexample.

## The attachment criterion

Write $F$ for a triangular section to which a child will be joined. Each of the three other faces of the tetrahedron owning $F$ corresponds to the side of $F$ it contains. A spanning cell cycle in the child uses two of these sides. At the host owner, complete the host path's zero, one or two actual contacts to a pair $H$ of distinct sides. If two different pairs are available on child cycles, some pair differs from $H$. The [path-to-cycle splice](../descent/path-absorption.md) and its flat-quadrilateral alternative then extend the host path across the section. All remaining full-section facets survive. The same argument preserves a host cycle by the [cycle splice](../descent/polygonal-bipyramids.md#splicing-on-sections-with-polygonal-hull-edges). This criterion does not prescribe endpoints in the host.

A rank-zero or rank-one child can already be absorbed. For rank two, first remove flat ears as in the [rank-five polygonal reduction](rank5-cell-cones.md#flat-ears-with-more-than-one-polygon): two consecutive coplanar triangles on the same pole row of a degree-two run cut off a single tetrahedron, leave a shorter fan with the same axes, and create a strict triangular cap. These cuts can be made in the entire original polytope. Two sides of the new section are chamber boundary edges and its third is a diagonal of a chamber polygonal facet. Every nonsimplicial chamber facet lies on the original hull, since an old cut plane meets the original polytope in exactly its triangular section. Any chamber edge on such a triangular section is a side of that section and also belongs to the original boundary. Thus all three sides of the new cut are boundary segments of the original polytope. The supporting planes at those segments restrict in the cut plane to its three bounding lines and give the full section. Other old cuts persist. Any corridor attachment initially incident to the ear is now incident to a rank-zero chamber.

In the reduced chamber an axis with a three-cell link flips strictly to two tetrahedra, lowering the rank to one. Transverse projection gives an interior crossing of the axis line with its rim triangle, and extremality puts this crossing strictly between its endpoints. Another sufficient rank reduction is a vertex sharing a true facet with all but at most one of the other vertices. Pull there using fan triangulations on all incident facets. The interior mesh edges of that pulling join precisely the vertices not sharing any true facet with the apex. In either reduction replace the child by its rank-at-most-one mesh and split at its bridges. Its new sections are again full sections globally by the same boundary-segment argument.

We prove below that for every incoming strict triangular cap of the remaining peeled rank-two chamber, either the rank reduction is available or two distinct cell-cycle pairs are available. Start from the distinguished host and attach pieces in tree order. Flat-ear cutting introduces single tetrahedra. Replacing a rank-two chamber by a mesh of rank at most one eliminates that chamber from the rank-two list. Thus all the steps terminate. This proves the theorem once the cap alternatives are checked.

## The two templates and the first cycle

The two axis circles cover the connected bridgeless dual, so they intersect. By the [intersection lemma](three-edges.md#link-cycles-in-the-core) they share either two cells and their common edge, or one cell at opposite axes. The following labels specify the whole mesh. The notation $pq * (a,\ldots,b)$ denotes the row of tetrahedra $pq r_i r_{i+1}$ along the listed rim path. Intermediate rim labels are private to their run by the disk-link argument. This leaves no further label identifications: alternatively, the listed cells and labels already saturate the vertex count $n=t+1$ at rank two.

* In template S the branch tetrahedra are $0123,0124$. The other cells are $01*(3,\ldots,4)$ and $02*(3,\ldots,4)$, of lengths $k,l$ respectively. Give private rim vertices successive labels starting at 5, taking the first run first. The symmetric difference of the axis circles is a spanning cycle of the original cells. At a branch it omits the direct adjacency across $012$. If either run has length one, the corresponding axis has degree three, so it suffices to take $k,l\ge2$.
* In template O the branch tetrahedron is $0123$. The remaining cells are $01*(2,\ldots,3)$ and $23*(0,\ldots,1)$. A run with two cells gives a three-cell axis and can be reduced. Thus $k,l\ge3$. The marked cap belongs to some private sector in one of the two fans, as the shared cell has four interior faces. Traverse that fan cyclically, replacing the shared cell by the two-port traversal of the whole other fan from its opposite-axis rim side. The [pendant-star lemma](rank4-cell.md#each-omitted-loop-is-a-replaceable-pendant-star) justifies this geometric replacement. At the marked sector the cycle uses the two old fan contacts.

Write $e$ for the unique cap side omitted by the indicated first cycle. A second cycle using $e$ has a different contact pair.

## Arbitrary lengths and simultaneous polygonal facets

After flat-ear removal a nontriangular true facet can use only the first or last column of a run. An interior-column triangle could not have a neighbor in the same polygon: its two same-row neighbors are forbidden by peeling and its opposite-row neighbor would put the interior axis in a supporting plane. Its polygon would have to be triangular. For the same reason a private rim vertex belongs to at most one triangle of any given nontriangular facet.

Protect both end columns of every run and the column of the marked triangle if present. Keep zero-, one- and two-column gaps as they are. Replace any longer unprotected gap by three or four columns of the same parity. This is an abstract boundary model. The unmarked run has length at most six, and in a marked run there are at most five columns on each side of the mark, so its length is at most eleven. All triangles of every original polygon occurrence and their mutual incidences are preserved. A growing gap retains an interior rim vertex outside those polygons in every gap triangle, so it creates no extra triangle with three corners in any such polygon. The disk representing each original polygon is therefore induced by its corner set. Sizes and positions exchanged by swapping the two axis fans need be tested only once.

For a candidate apex $v$, remove every triangle containing $v$ and every triangle of each known nontriangular facet containing $v$. Each remaining triangle is a genuine positive-volume cone base when that chosen list gives the actual containing facets. We also allow retriangulating a chosen polygon not containing $v$, retaining its boundary. The marked cap is a true triangle throughout. If $v$ is outside $F$, a cycle through its base triangle $F$ must use the adjacency across $e$. If $v$ belongs to $F$, the owner is the cone on the surviving triangle across $F\setminus\{v\}$. Its base lies on the boundary, so its two possible cycle contacts correspond exactly to the two sides of $F$ containing $v$. In this case a cell cycle suffices if $e\ne F\setminus\{v\}$. The [checker](six-assembly.py) tests these statements by finding a spanning path between the two chosen neighbors of the owner after deleting that owner. It also tests every triangulation of one chosen nonincident polygon when helpful.

A successful cycle lifts as in the [column substitution](strip-cones.md): in a growing gap at most two columns can meet a rim apex, so a full surviving column is available. A pole apex leaves its opposite row. Increase the length by two at a time, preserving all exterior contacts of the column and the cycle. A retriangulated polygon uses only protected triangles, outside the expanded gaps. When $v\notin F$ the protected node retains the used contact across $e$. When $v\in F$ the pair is already determined by $v$, and the lifted cycle has that same pair. For the alternative rank bound, any gap that might grow requires the tested apex to be one of its poles. Each inserted rim label then adds a boundary neighbor of $v$, so the bound on noncofacial vertices still holds.

The finite search grows polygon candidates as connected triangle disks, introducing a fresh corner at each added triangle. This covers convex polygon triangulations by their dual trees. It uses the same induced-disk, private-corner, interior-axis and face-intersection tests as the [rank-five cone search](rank5-cell-cones.md#facet-configurations). Fix a collection of chosen patches. A certified rank-drop persists under further cofacial identifications. Otherwise a successful cone can be invalidated only by an additional patch containing its apex and a still-live triangle; all nonincident polygons may keep their current triangulations. The search branches on all compatible patches in such a list for one successful apex. For the exceptional marked type below it verifies that the only possible extra patches are the two stated alternatives.

The output was `S 40 420 732 True` and `O 30 300 300 True`, recording length profiles, admissible caps and visited patch collections. The exceptional test at $k=l=3$ applies only to exact lengths: here the two protected end columns leave just one intervening column, which cannot represent a larger gap.

## A nine-vertex signed certificate

In template S with $k=l=3$ the two private rim paths are $3,5,6,4$ and $3,7,8,4$. Suppose the marks and the flattened facets are
$$
F=123,\qquad Q_1=0357,\qquad Q_2=0468.
$$
The marked triangle $124$ instead is equivalent by reversing both paths and exchanging 3 and 4. The marked branch cell omits side $12$ on its original spanning cycle. The only possible further nontriangular facets compatible with the displayed choices are $1246$ and $1248$, which cannot coexist since they share the triangle $124$. The finite patch enumeration verifies these alternatives.

Normalize the determinant signs by $[0123]>0$, where $[ijkl]$ is the oriented affine determinant. In the case with no further polygon put $L(z)=[012z]$. If $L(5)\le0$, then $L(6)<0$: around the open edge $01$ the transverse rays occur cyclically as $2,3,5,6,4$, and $L(3)>0>L(4)$. Taking ray 2 at angle zero with the positive half-plane toward 3, ray 5 in the closed negative half-plane puts ray 6 strictly in its interior by this order. Coincident transverse rays would contradict the simple circular link and positivity of its sectors. Also $L(7)>0$. The diagonals $03$ and $57$ of the genuine convex quadrilateral $Q_1$ meet in both relative interiors. Their crossing has strictly positive $L$-value as a convex combination of 0 and 3, so the combination of 5 and 7 at the same point forces $L(7)>0$.

The rows below list actual tetrahedra in cyclic order starting at the owner of $123$. Every cycle uses side $12$ at that owner.

| Condition | Tetrahedra in traversal order |
|---|---|
| Exactly $Q_1,Q_2$, $L(5)>0$ | 1235, 0125, 0156, 0146, 0124, 0248, 0278, 0237, 0235 |
| Exactly $Q_1,Q_2$, $L(5)\le0$ | 1237, 0127, 0278, 0248, 0246, 1246, 0126, 0156, 0135, 0137 |
| Extra facet 1246 | 1235, 1256, 0256, 0246, 0248, 0278, 0237, 0235 |
| Extra facet 1248 | 1237, 1278, 0178, 0148, 0146, 0156, 0135, 0137 |

The [independent certificate checker](six-assembly-nine.py) reconstructs the oriented boundary of the input ball and the cyclic order on each true polygon. It certifies each listed tetrahedron's determinant sign by a supporting triple and an exterior fourth vertex, or by the three determinant inequalities just proved. The signed boundary of each row is the prescribed triangulated hull boundary. In the last two rows the extra quadrilateral is retriangulated along its other diagonal. Every interior triangle appears once on each side and every boundary triangle once. The [positive signed-filling lemma](../obstruction/balance.md#which-selections-are-triangulations) therefore proves coverage and exact common-face intersections, including when unrelated interior quadruples are coplanar. The checker also verifies each cycle adjacency and the use of $12$ at $123$.

Run from the problem directory with Python 3.10 or newer.

```sh
python3 factors/six-assembly.py
python3 factors/six-assembly-nine.py
```

Nazeeh Abdul-Hadi selected the universal vertex-only question and the all-mesh counterexample criterion. OpenAI Codex developed the rank-two attachment reduction, finite cap/patch search and signed certificates. The complete absorption theorem and these finite checks are outside the present Lean verification.

The [articulation-block proof](six-blocks.md) treats further cases inside a single bridgeless chamber, distinguishing cuts at one cell from cuts at a single shared face.
