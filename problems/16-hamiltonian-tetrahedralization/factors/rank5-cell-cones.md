# Genuine cones in six rank-five kernels with several flat facets

Consider the six marked graphs 15, 16, 19, 26, 27 and 31 from the [bridgeless rank-five proof](rank5-cell.md). The following check covers every geometric realization and every length assignment having one of those kernels. It allows several intersecting polygonal facets. Its conclusion is a Hamiltonian vertex tetrahedralization, with a pulling cone on a chamber after any flat-ear deletions.

## Flat ears with more than one polygon

An interior rim vertex $x$ of a run of degree-two cells occurs only in the two tetrahedra $pqax,pqxb$. If $pax,pxb$ lie in the same true facet, the four points $a,x,b,p$ span a convex quadrilateral in that order. The pyramid on it with apex $q$ can be retessellated using diagonal $ab$. The two resulting cells are $pqab$ and the removable ear $qaxb$. There cannot also be flattening at $qx$, since the distinct planes of the $p$-side and the $q$-side would then contain $a,x,b$, three noncollinear extreme vertices. Flattening across a rim side would put the interior edge $pq$ in a supporting plane. Thus the three true edges at $x$ lead precisely to $a,b,q$. The plane of $qab$ cuts a full triangular section: supporting planes containing $ab,qa,qb$ restrict to its three bounding lines. The far side is just the ear. Either of $qax,qxb$ may be in a larger polygon. In that event it is the only triangle of that polygon incident to $x$. Removal simply clips that corner from the polygon. The new facet $qab$ is strict, because its full section contains no vertex other than $q,a,b$. The remaining mesh has the same interior edges and the same bridgeless rank, suppressing a single degree-two cell as in the [one-polygon ear proof](capcompat.md#removing-flat-ears).

Iterate the clipping and restore the single tetrahedra afterward by [path restoration](../descent/tree.md#constructions-attaining-the-bounds). Classification is applied to the *peeled* chamber. The shortened run still has at least one sector, so it retains its nonempty-run mark. In each surviving run no one polygon has two successive triangles on one pole row. A nonterminal column cannot contain a triangle in any nontriangular true facet: its two same-row neighbors would give a prohibited flat ear, and its opposite-row neighbor would put the entire axis in that facet. At least one neighbor in the true facet must exist by connectivity of a polygon triangulation. A private rim position farther than one step from both ends therefore belongs only to triangular facets.

## Enumerating labeled branch tetrahedra

Give the four vertices of each branch tetrahedron local labels according to their opposite faces. At a degree-three branch the fourth face is the one without a dual half-edge. The two half-edges of each axis circle through the branch specify two triangular faces, so the other two local labels are the endpoints of that axis. Give each of the five axes an ordered pair of formal endpoint labels. The [gluing checker](rank5-cell-glue.py) enumerates both bijections from its endpoint pair to its two local slots at every occurrence, fixing an arbitrary orientation at its first occurrence. Identify the specified labels. On a direct branch adjacency the two old faces contain at least one shared axis. Its endpoint labels already match. Identify their unique remaining labels. These identifications reconstruct the shared triangles.

Normalize each nonempty run to two sectors. A longer run can be shortened abstractly by removing private rim vertices, preserving its two end faces and keeping a fresh intermediate rim label. A single sector can instead have its opposite rim edge subdivided: its two boundary facets at that edge are the ends of the edge link, and the single tetrahedron already joins these ends, so this edge belongs to no other cell. This produces an abstract ball and does not add new branch contacts. Given the two opposite rim labels $a,b$ found at the branch faces on a run with poles $p,q$, insert $pqaz,pqzb$ with a fresh private label $z$. A loop has two distinct local half-edges at its sole branch, even though the branch label is the same. Following the paired tetrahedron faces suffices to recover all vertex identifications: the incident triangles at a boundary vertex form a disk link connected by side adjacencies. End labels identified by an actual mesh are therefore identified by the formal axes and face gluings as well.

Reject duplicate or degenerate tetrahedra, spurious or absent face adjacencies, triangle incidence exceeding two, an incorrect vertex total, a boundary edge not counted twice, or an interior-edge set differing from the five labeled axes. All are necessary conditions on the normalized abstract ball. The [boundary generator](rank5-cell-cones.py) retains its triangles, ordered strip data and interior axes and identifies only explicitly relabeled copies, by the same directed triangle traversal as in [the rank-three checker](capcompat.md#exhaustive-check). Seven templates remain across the six kernels, with two inequivalent marked boundaries for ID 31. Original one-sector runs are represented in the subsequent expansions as well.

## Lengths and cone paths

Protect the first and last columns of each nonempty run. On a singleton they coincide. For a run of length one or two keep it unchanged. For lengths at least three first replace the unprotected interior gap by one column for odd gap length or two for even. Thus the first tests use total lengths 1–4. Collapse and expansion take place in the abstract triangle rows. Protected end triangles and their vertices in every genuine polygon are retained. Every interior vertex of an unprotected gap is outside every nontriangular facet, since only the extreme columns can belong to such a facet. A gap of one column between two protected columns is the one case where its retained endpoints might both belong to the same nontriangular facet $Q$ with a pole $p$. If the gap was shortened, the new $p$-triangle could then have all its corners in $Q$. This does not change the triangle disk of the *original* polygon: all its own triangles were protected and the artificial triangle represents a gap of surviving cells if the apex is elsewhere in the facet. When length three is among the coarse models the checker therefore also accepts non-induced connected patches. It deletes just the chosen disk. In the refined models a length-three run is exact, and any growing run keeps a gap of at least three columns. Every newly shortened triangle then contains an interior gap vertex outside nontriangular facets. The induced-disk test is valid there.

For a tested reduced boundary and apex $v$, a genuine cone has one positive-volume cell for each triangle left after deleting all triangles containing $v$ and all triangles of each nontriangular facet containing $v$. Indeed every true facet through $v$ may be triangulated in a fan at $v$. All other boundary triangles retain their old triangulations. A path through surviving triangle nodes joined across sides therefore suffices.

A spanning path transfers through each growing gap if it has an internal gap column available for the standard [two-to-three-column path substitution](strip-cones.md), or a surviving row if $v$ is a pole. When the apex is a rim vertex it belongs to at most two consecutive columns. In a coarse test only those apices having a suitable gap column in every possibly growing run are used. If that test fails, split *each* nominal length three or four into an exact small length or a longer length represented by five or six respectively. Exact small runs have nothing to expand, while a growing five- or six-column run has at least three gap columns, enough for any rim apex. Multiple insertions retain all outside path contacts and preserve the rim order. A private apex in a gap belongs to no facet except possibly at its protected end, so it can be matched to an original vertex of the same facet incidences by inserting in a column that avoids it.

## Facet configurations

The [C++ checker](rank5-cell-cones.cpp) generates candidates for each polygonal true facet by growing a connected patch of triangles across successive sides. Each added triangle in a convex polygon triangulation introduces one new vertex when adjoining it to a connected subtree of its triangle dual. No true facet contains an entire interior edge, and the ear reduction ensures that at most one patch triangle can touch any private rim vertex. All its vertices must occur in its triangle patch. The all-corner induced-triangle condition is applied only in the cases justified above. Two distinct true facets can meet in at most an edge or a vertex. In the edge case each triangulated facet has exactly one incident triangle on the common edge. These necessary conditions prune the candidate collections.

Given a collection of chosen patches, test each eligible apex by deleting its incident triangles and every chosen patch containing it. The search visits surviving triangle nodes without repetition and accepts only after covering them. If all apices already fail, report the open configuration. Otherwise any extension defeating a successful apex must add a compatible patch containing the apex and at least one still-live triangle. If that list is empty the apex works for all extensions. Otherwise recurse on all choices in the shortest such list over the successful apices. This covers all true facet configurations, since a configuration excluding all entries of one such list retains the success that produced it. Memoization discards repeated chosen sets only. Sparse degree and endpoint pruning in the path search cannot produce a false success.

## Replay

Use Python 3.10 or newer and a C++20 compiler supporting unsigned 128-bit integers. Run from the problem directory.

```sh
build=$(mktemp -d .rank-five-check.XXXXXX)
python3 factors/rank5-cell.py 5 > "$build/kernels"
python3 factors/rank5-cell-glue.py "$build/kernels"
python3 factors/rank5-cell-stars.py "$build/kernels"
python3 factors/rank5-cell-cones.py "$build/kernels" 15 16 19 26 27 31 > "$build/inputs"
c++ -O3 -std=c++20 factors/rank5-cell-cones.cpp -o "$build/cones"
"$build/cones" < "$build/inputs"
```

The recorded SHA-256 of the generated kernel log is `e4df97d4f74ddc3c2e853481cea98f9f88f85d87426ed7e8d1cd3cc46b8b358f`, and that of the seven C++ input records is `4f4ebdc18bc4934c7c8a8d1190cbd3ef42b447b4ad247baee44dbc389d4a88ba`.

The output columns are kernel ID, success flag, profiles attempted (including refinements), distinct facet-collection search calls summed over profiles, discarded nonspherical triangle incidences, and coarse profiles requiring refinement. This is a finite computational and geometric argument outside the present Lean verification.

The verified replay returned the following seven rows.

```text
15 1 4096 3600 496 0
19 1 4096 3840 256 0
31 1 4376 324293 0 27
31 1 14304 1093292 0 1274
27 1 1024 28559 0 0
26 1 256 3131 0 0
16 1 1024 1024 0 0
```
