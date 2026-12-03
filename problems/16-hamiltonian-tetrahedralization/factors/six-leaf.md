# A ring attached to a rank-five block

**Partial theorem.** Consider a bridgeless vertex-only tetrahedralization of a convex three-dimensional polytope with two blocks of cycle ranks five and one. If the rank-five block has marked kernel 15, 16, 19, 26 or 27 in the [five-edge catalogue](rank5-cell.md), the polytope has a vertex-only Hamiltonian tetrahedralization. The same conclusion holds for input record 3, the first of the two boundary/strip templates of kernel 31. This covers every attaching sector, every length of every degree-two run and arbitrary polygonal facets in those cases. In all six residual kernels from [the articulation reduction](six-blocks.md), the same conclusion holds when every rank-five run has at most two sectors.

Consequently the unresolved $5+1$ case requires input record 4, the second boundary/strip template of kernel 31, and at least one run with three or more sectors. These are necessary conditions on a potential obstruction. A general two-connected rank-six mesh remains a separate question.

## An exterior chain with two contacts

Write the shared tetrahedron $X=pqxy$, with $pq$ the rank-five block's interior axis through the marked sector. The other block is the circular fan on $xy$. The rank-five block is convex and $F=pxy$, $G=qxy$ are strict triangular facets by the [articulation theorem](articulation-chambers.md). Removing $X$ from the ring leaves an ordered chain of old tetrahedra outside the rank-five block. Its end cells meet that block across $F,G$. No convexity of the chain itself is needed.

Choose a genuine pulling cone in the rank-five block. When the cone's apex is $p$ or $q$, the cone retains $X$, since the port at its opposite pole is a surviving base triangle. A spanning path of the cone then suffices: replace its occurrence of $X$ by the [two-port traversal of the whole leaf star](rank4-cell.md#each-omitted-loop-is-a-replaceable-pendant-star). The path at $X$ can use only its two faces into the rank-five side, which are precisely that traversal's contacts.

For any other apex, append one graph node to the core cone dual and join it to the two port owners. A spanning path can replace this node by the entire outside chain. For an internal visit traverse the chain between both used contacts. For an endpoint visit enter at the used contact and stop at the far end. The cells cover the required volume because the cone fills the whole rank-five block including the volume of $X$, and only the exterior ring cells are appended.

There is a separate sufficient test. If the rank-five block has a vertex cofacial with all but at most four of its other vertices, pulling from it gives a mesh with at most four interior edges. Fan-triangulate the facets containing this apex. The remaining noncofacial vertices are precisely the ends of its interior spokes. In the entire mesh the tetrahedron count decreases, while $F,G$ and all polytope vertices are preserved. The global rank drops to at most five, covered by [the five-edge theorem](rank5-cell.md).

## Bounded marked models

Use the [seven reconstructed input records](rank5-cell-cones.md#enumerating-labeled-branch-tetrahedra), which together cover the six rank-five kernels. Apply the [flat-ear reduction](six-blocks.md#the-two-rank-three-marks) to the marked block. The two true ports prevent removal of the marked sector. At any removed private corner no extra exterior-ring cells occur, since only the two marked ports meet the other side and the link of the corner is connected. Undo the ear deletions after building a path. A run shortened by a peel still has at least one sector, so the suppressed kernel and its marks are preserved.

After peeling, the triangles of any nontriangular true facet occur only in the branch region and at first or last columns of a run. Protect both end columns of every nonempty run and the marked column of its run. In the first test replace each positive gap between protected columns by one column if its length is odd, two if it is even. The unmarked lengths are 1–4. Independently there are zero to three columns on each side of the marked column, giving 16 marked possibilities at a fixed strip. Zero means it is itself the end column, one means an adjacent protected end, and two or three mean a protected end plus a positive gap.

For each tested set of true facets, delete all triangles incident to the apex and all triangles of the facets containing that apex. Triangulate the latter by fans at the apex. If the apex misses a port, the port itself is the base of its owner. Otherwise use the base adjacent across the port side opposite the apex. Because each port is a true facet, this neighboring base survives in an actual cone. When testing a potentially growing gap, use a rim apex only if the gap has at least one whole column that avoids it. A pole apex has a surviving row instead. In both situations the [two-column path substitution](strip-cones.md) expands the gap by arbitrary even increments. If an affected node meets the outside-chain node via a port containing the apex, prescribe the formal external contact along the side opposite the apex, exactly as in [marked port lifting](cap-three.md#preserving-an-anchored-endpoint). No protected port triangle is subdivided. A rank-drop apex must be a pole of every growing gap, so all inserted labels are its boundary neighbors.

The [checker](six-leaf.cpp) handles simultaneous polygon facets by the connected-disk and compatibility tests of the [rank-five cone proof](rank5-cell-cones.md#facet-configurations). The two ports cannot be triangles of a chosen larger facet. A coarse one-column gap can create a triangle all of whose corners belong to a true polygon even though the original polygon disk omits it. Such an extra triangle, if it is on the $p$-row, requires *both* same-row adjacent protected triangles in the chosen polygon disk. Indeed its two rim corners are private and lie on that polygon. The original gap has no triangle of the polygon, and the opposite pole cannot lie in its supporting plane. Each of those corners must therefore occur in the respective adjacent protected triangle of the $p$-row. A gap with at least two retained columns has no such extra triangle, because every gap triangle then contains an interior gap vertex outside nontriangular facets. The checker preserves the actual disk while allowing precisely this necessary exception to the induced-triangle filter. It branches over facet extensions that could delete a still-live triangle from a successful cone. Any extension preserves a certified cofacial rank drop.

If a coarse profile is inconclusive, every positive gap can be tested as its exact small length or as its longer parity class represented by three or four gap columns. The larger representatives have a column avoiding any given rim apex. This bounds the marked rank-five boundary by 90 triangles and gives at most 91 graph nodes with the outside chain included. No refinement was needed for records 1, 2, 5, 6 and 7.

The preliminary incidence filter discards a profile only for duplicate boundary triangles or boundary edges with other than two triangle owners. This rejection is invariant under inflation. In each strip all private labels are fresh, and its two poles and two rim endpoints are distinct. Every triangle containing a private label is unique, and every edge at that label occurs twice in the two rows. Thus duplicates can only concern old-label triangles: the fixed branch triangles and the two triangles of each *entirely singleton* strip. Every strip contributes exactly once to each of the four old edges joining one of its poles to one of its two ends. Only a singleton strip additionally contributes twice to the old rim edge between its endpoints. Consequently both rejection tests depend solely on the set of singleton strips. Every represented inflation preserves this set. Enumerating the singleton subsets gives 28 rejected subsets in record 1 and 16 in record 2, and none elsewhere. To count the corresponding unbounded profiles at a given marked run, each singleton has weight one, each nonsingleton unmarked run has three coarse lengths, and a nonsingleton marked run has 15 coarse positions/lengths. These counts independently give the discard totals in the table.

The path search extends by unused adjacent nodes. It prunes when necessary endpoint or connectivity conditions fail. A separate pass checks every newly found path for distinct nodes, exact coverage and successive adjacencies in the actual tested graph, including both possible contacts of the outside-chain node. Cached successes require the same live triangle mask and the same pair of port-owner nodes, or the same ordinary core cone in the retained-$X$ case.

## Two strip orbits in each kernel-31 template

The [explicit permutation checker](six-leaf-orbits.py) gives two vertex-permutation generators for each of input records 3 and 4. Each generator permutes all 18 corner labels, carries the entire set of 32 boundary triangles and the five interior edges onto themselves, and preserves the six strip records. It matches the strip center as a vertex, the two poles as an unordered pair and the two rim ends as an unordered pair. The induced permutations of strips $0,1,2,3,4,5$ and their rim orientations are the same in both records:

| Generator | Images of strips 0 through 5 | Directions of their six rim paths |
|---|---|---|
| First | 1, 0, 3, 2, 5, 4 | all forward |
| Second | 4, 5, 2, 3, 0, 1 | all reversed |

Thus strips $0,1,4,5$ form one orbit and $2,3$ another. An arm reversal takes column $j$ in a length-$m$ strip to $m-1-j$. The marked length test includes both positions, interchanges the protected ends, and transports each expanding gap and its parity. Swapping the poles interchanges the two strict port triangles; the outside path may be traversed in either direction. Consequently a completed unbounded check for a representative certifies its entire orbit, independently of the order in which the path search tries its vertices. These relabelings operate separately on the two templates.

## Results and replay

| Input record | Kernel | Number of possible marked strips | Unbounded marked profiles | Facet-collection search calls | Discarded profiles | Coarse profiles requiring refinement |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 15 | 6 | 98,304 | 46,168 | 9,024 | 0 |
| 2 | 19 | 6 | 98,304 | 50,064 | 4,608 | 0 |
| 3 | 31 | 6 (2 orbit representatives tested) | 33,424 | 508,246 | 0 | 18 |
| 5 | 27 | 5 | 20,480 | 183,435 | 0 | 0 |
| 6 | 26 | 4 | 4,096 | 18,873 | 0 | 0 |
| 7 | 16 | 5 | 20,480 | 11,943 | 0 | 0 |

Record 3 required 16,960 profiles, 284,771 facet-collection calls and 16 refinements on strip 0, and 16,464 profiles, 223,475 calls and 2 refinements on strip 2. These two completed checks cover all attaching sectors by the verified permutations.

The separate exact-length test, with every run of length one or two and each sector eligible to be marked, passed on all seven records. It visited 2,880 profiles and 17,262 facet collections. The 356 discarded profiles had duplicate boundary triangles or boundary edges of incidence different from two. They cannot be the triangulated boundary of a convex polytope. An immediate rank or deep-apex certificate does not incur any facet-collection search calls.

Use Python 3.10 or later and a C++20 compiler with unsigned 128-bit integers. Run from the problem directory. The generated seven-record input has SHA-256 `4f4ebdc18bc4934c7c8a8d1190cbd3ef42b447b4ad247baee44dbc389d4a88ba`.

```sh
build=$(mktemp -d .rank-six-leaf.XXXXXX)
python3 factors/rank5-cell.py 5 > "$build/kernels"
python3 factors/rank5-cell-cones.py "$build/kernels" 15 16 19 26 27 31 > "$build/inputs"
c++ -std=c++20 -O3 factors/six-leaf.cpp -o "$build/check"
"$build/check" 2 0 -1 < "$build/inputs"
python3 factors/six-leaf-orbits.py "$build/inputs"
"$build/check" 0 3 0 < "$build/inputs"
"$build/check" 0 3 2 < "$build/inputs"
for record in 1 2 5 6 7; do
  "$build/check" 0 "$record" -1 < "$build/inputs" || exit 1
done
```

The first argument specifies a positive exact maximum length or zero for the unbounded parity test. The second selects an input record or zero for all records. The last selects a zero-based strip index or $-1$ for every strip. Each output row gives the record, kernel, strip, success flag, profiles, facet-search calls, discarded profiles and refinements.

Nazeeh Abdul-Hadi selected the unrestricted question and stipulated the all-mesh counterexample criterion. OpenAI Codex developed the augmented-chain test and the reported exclusions. The finite calculations and their geometric transfer are outside the current Lean verification.
