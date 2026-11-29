# A two-sided triangulation test for the unrestricted count

The polynomial [notch algorithm](spoke-count.md) can count admissible subsequences because its geometry rules out overlapping notches whenever the main polygon has a positive triangulation. For general polygonalizations this implication fails, even if the hull order and total turning are correct. It can be repaired by testing both sides. The repair gives an exact characterization of the unrestricted count; its evaluation here still enumerates vertex orders.

## Certificate

Assume no three input points are collinear. For canonical triangulations also assume no four cocircular. Cocircularities on a no-three-collinear input may be removed by a sufficiently small rational perturbation preserving all triple signs and hence exactly the same labeled polygonalizations. Fix the start at the least hull vertex and orient each candidate order to visit the hull vertices counterclockwise. This normalizes rotation and reversal. Try orders visiting each input point once. Form the abstract polygon disk with this boundary word. For each hull side $ab$ whose subword $a,p_1,\ldots,p_j,b$ has $j>0$, form another abstract polygon disk with boundary $a,b,p_j,\ldots,p_1$. Call these the pocket disks. A positive triangulation of a disk is an abstract triangulation in which every oriented triangle has positive determinant at the specified vertex positions.

The word is simple if and only if the main disk **and every pocket disk** have positive triangulations. For a simple polygon the exterior within the hull consists precisely of these pockets, and the constituent simple polygons admit geometric triangulations. Conversely, glue the abstract pocket disks to the main disk along their shared paths. This is a triangulated topological disk whose boundary maps once, counterclockwise, onto the convex hull. Away from mapped edges the sum of winding numbers of the triangle boundaries is exactly the hull indicator, by cancellation of the oriented internal edges. Positive orientation makes every triangle contribute its ordinary interior indicator. Hence no two triangle interiors overlap. A proper crossing of two nonincident main-word edges would contradict this: each crossing edge lies inside the hull, is internal to the glued disk, and has a triangle on each side, forcing overlapping interiors near the crossing. Distinct labels and general position exclude all other nonincident contacts and incident backtracking. This proves simplicity.

Any feasible joint triangulation gives ordinary geometric triangulations in the separate disks by the same coverage argument. Requiring each nonboundary diagonal of each disk to satisfy the local constrained-Delaunay test therefore selects precisely one joint certificate per simple word under the noncocircular assumption. Here each disk's own boundary is treated as constrained, including the paths shared with other disks. Thus summing the product of the disk parse counts over the normalized words counts exactly the TOPP objects in general position. Separately summing the two kinds of parse loses the requirement that they have the same word.

## Test against a one-sided algorithm

Use the coordinates, in label order,
```text
(24,21), (37,27), (18,16), (48,46), (39,6), (38,29).
```
The order $2,5,1,0,4,3$ visits the three hull vertices $2,4,3$ counterclockwise and has total turning number $+1$. Its edge $25$ crosses both $10$ and $04$. It has one positive, locally Delaunay main-disk parse. The sole pocket disk, with word $2,4,0,1,5$, has none. Over the entire input there are 44 main-disk parses and 24 joint parses; direct enumeration gives 24 simple polygons.

Run `python3 -B verify_two_sided.py` for this example and 30 further general-position, noncocircular inputs. The checker enumerates boundary words and calls an interval recursion for each disk. Although a fixed word has polynomial-size individual parse tables, no polynomial algorithm is established here for summing their products over unknown orders.

A diagonal-by-diagonal synchronized split is insufficient. In a feasible word, any proper main-disk diagonal lies inside the simple polygon, whereas a proper pocket-disk diagonal lies outside it. A common proper chord joining the same pair of path vertices cannot be a diagonal in both parses. A joint algorithm must coordinate different splits or use a different state space.
