# A dual Hamiltonian cycle on the 84-vertex obstruction to pulling

**Result.** Every convex realization of the particular simplicial boundary complex in [polytope.json](../hard-instance/polytope.json) has a vertex-only tetrahedralization with a Hamiltonian **cycle** through 157 cells. This is an instance of the obstruction to pulling constructed by Escalona, Fabila-Monroy and Urrutia, using the first graph in McKay's 38-vertex catalogue and the attachment choices in [our reconstruction](../hard-instance/). Every single-apex tetrahedralization of this type lacks even a Hamiltonian path. The cycle below resolves the instance. The universal problem remains open. [Published obstruction, §4.1](https://arxiv.org/pdf/1210.5484)

## Geometry valid in every realization

The boundary consists of a central sphere with four triangular faces replaced by triangulated disks. The three edges of each attaching triangle are edges of the final polytope, and its interior is absent from the boundary. The four triangles have disjoint vertex sets. Each attaching triangle abc cuts the polytope in a planar section equal to abc. Indeed, for each of its three edges take a plane exposing precisely that edge. In the section plane the induced half-plane contains the triangle and has the corresponding edge line as boundary. Their intersection is abc. The reverse containment follows from convexity. The section plane cuts the interior because otherwise abc would be a facet of the simplicial polytope. The two sides on the boundary are the two disks bounded by the three-edge curve. Cutting therefore produces the convex pieces obtained by capping each of these disks with abc. Repeating at the four seams yields the prescribed central polytope and four outer polytopes. Subsequent cutting retains the other seams, since the four attached boundary disks have disjoint vertices and lie on the host side of each other's cuts.

Start with a tetrahedralization on each piece. Gluing two pieces agrees on the common triangular facet. Write pabc and qabc for the two tetrahedra incident to it. The segment pq crosses the section, and its crossing point lies in the relative interior of abc. If it lay on the boundary, it would be in an exposed polytope edge. A point strictly between p and q can belong to that edge only if both endpoints belong to the edge, which is impossible. Thus the union of the two tetrahedra is a convex triangular bipyramid. It may be subdivided about pq into pqab, pqbc, pqca. These have the same triangulated boundary as the original pair. This proves geometric validity of each indicated two-to-three flip for every realization.

## How the witness was found

In each capped piece we enumerate tetrahedralizations obtained by coning from a vertex and search their duals for cycles. Removing the seam cell from an outer cycle gives a path between its two neighboring cells. Each neighbor attaches to a facet of the removed cell, labeled by one of the three edges of abc. The central cycle uses two ports at its seam cell as well. When the two pairs of edge labels differ, the outer path can be inserted into the central cycle after the flip. Indeed, if the outer path uses labels i,j, the central pair is k,i or k,j, where k is the third label. Traverse from k to the other unused end of the outer path through the corresponding new cells, follow the outer path, and exit at the remaining central port. The three new tetrahedra are pairwise face-adjacent. The assembly program tests their orders directly. No seam cell of another attachment is lost: every original seam cell contains three vertices of its own seam and the seams are disjoint. Nor can a new mixed cell span a different seam, since it contains two vertices of its own seam and one vertex from the attached disk interior.

## Independent certificate check

Run in this directory with Python 3:

```sh
python3 check.py
python3 assemble.py
python3 check.py
```

The checked-in [certificate](cycle.json) is the ordered list of all 157 four-vertex cells. The checker verifies the closing edge, every consecutive face adjacency, and distinctness. It recovers the three tetrahedra crossing each seam, checks their common tips and reverses the flip. The remaining complexes are exactly cones on *all* facets avoiding their respective apices. The outer apices are 10, 30, 45 and 70 in disk order. The central apex is 5. The cone and section arguments give coverage and proper intersections in every convex realization. This ensures that a combinatorial adjacency witness cannot pass by listing overlapping tetrahedra or leaving a hole.

A second implementation [checks all pairwise geometric intersections](../hard-search/) on the integer realization and verifies the volume and boundary. It also found a different 313-cell Hamiltonian path by a placing triangulation and SAT. These are finite certificates. The port condition used in the assembly has no general existence proof for arbitrary polytope pieces.
