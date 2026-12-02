# A universal rational palette at bounded treewidth

**Theorem.** Fix positive integers D and W. There is a single set of at most

$$
 D W^2+\max(0,2W-3)
$$

rational slopes that draws every graph with a partition into bags of size at most W indexed by a rooted tree with at most D children per node, provided every edge lies in one bag or joins a parent bag to a child bag. Vertices have rational coordinates and no edge contains a nonincident vertex. Neither the palette nor its cardinality depends on the height of the tree.

For maximum degree four and treewidth at most k, one may take **W = 29(k+1) and D = 14**. Distel, Kaul, Kaul and Wood, Theorem 2, give the required partition with index-tree degree at most 15. Root at a leaf. The root then has at most one child and every other node at most fourteen. The one-node case also qualifies. Their statement includes disconnected inputs. The same palette can also be used to draw components separately and translate their bounding boxes apart. [Tree-partitions and small-spread tree-decompositions](https://arxiv.org/html/2604.05690v1)

## Drawing the host

Give the children of every bag distinct indices in {1,…,D}. A node is specified by its word of indices from the root. For a word of length h with letters i₀,…,iₕ₋₁ define its center by
$$
 X_h=\sum_{a=0}^{h-1}\lambda^a,\qquad
 Y_w=\sum_{a=0}^{h-1} i_a\lambda^a,\qquad
 \lambda=\frac{1}{8(D+1)}.
$$
For slot j, where 1 ≤ j ≤ W, write zⱼ = j/[16(W+1)] and qⱼ = (zⱼ,−zⱼ²). Place it at
$$
 P(w,j)=(X_h,Y_w)+\lambda^h q_j .
$$
Use all W slots if desired. It suffices to draw the graph having every edge within a bag and every edge between neighboring bags. Deleting vertices and edges preserves the drawing conditions.

A segment within a bag between slots j and k has slope −(zⱼ+zₖ). For W ≥ 2 the integer j+k lies between 3 and 2W−1, giving at most 2W−3 slopes. For a child with index i, the displacement from parent slot j to child slot k is exactly
$$
  \lambda^h\big((1,i)+\lambda q_k-q_j\big).
$$
These DW² vectors contribute at most DW² slopes. The vector in parentheses has x-component greater than 15/16 and positive y-component at most D+1. All slopes between bags are positive and smaller than 2(D+1). Every slope used inside a bag is negative with magnitude less than 1/8.

## Why no vertex blocks an edge

All vertices of depth h have x-coordinates in
$$
 I_h=[X_h,X_h+\lambda^h/16].
$$
These intervals are strictly ordered and disjoint since Xₕ₊₁−Xₕ=λʰ. A segment between adjacent depths can contain a vertex only at one of its endpoint depths. A segment within a bag can contain a vertex only at that same depth.

Consider two distinct bags at depth h, necessarily h ≥ 1. Set B = 1/λ. The scaled center height $B^{h-1}Y_w$ is the base-B integer with the word as its digits, each in {1,…,D}. Equality of two such integers gives equality of their last digits modulo B, and division by B repeats the argument for all earlier digits. Distinct words therefore have center heights separated by at least $\lambda^{h-1}$.
The slot corrections change this difference by less than λʰ/256. Thus two vertices in different bags of the same depth have vertical separation greater than λʰ(1/λ−1/256), while their horizontal separation is at most λʰ/16. They are distinct, and the line through them is vertical or has slope magnitude greater than 2(D+1). No host edge has such a slope.

It remains to check a possible blocking vertex in an endpoint bag. The line to a different slot there has negative slope and cannot be the positive-slope line from the parent to the child. For an edge within the bag a third slot cannot be collinear because the slots lie on a nondegenerate parabola. This also proves distinctness within bags. The depth and bag separation just proved give distinctness everywhere else. Crossings between edges are permitted.

## Consequence for the lower-bound search

Every family of degree-four graphs with slope number tending to infinity must have treewidth tending to infinity. In particular the two-neighbor enumeration that found the six-slope example cannot, even in principle, prove unboundedness by taking larger and larger graphs of that same form. Its graphs start with a seed edge. At that cut at most six edges leave the seed. Adding a vertex with at least two earlier neighbors cannot increase the cut, by the degree-four bound. At every step form a bag from the next vertex and the previously placed vertices incident to a crossing edge. These bags form a path-decomposition of width at most six: each vertex persists from its insertion through its last later neighbor, and each edge is covered at insertion of its later endpoint. Consequently W = 203 and D = 14 give a single palette of at most 577,329 rational slopes for this entire search class, including its disjoint unions.

The treewidth restriction matters. A host of the stated kind itself has a tree-decomposition of width at most 2W−1: index a decomposition by the same tree and at each nonroot node take its bag together with its parent's bag. Thus fixed W cannot contain all square grids, whose treewidth grows with side length even though their degree is at most four. Grids themselves need only horizontal and vertical edges. Large treewidth is a necessary condition for this lower-bound search, insufficient by itself.

## Sources and verification

Dujmović, Suderman and Wood proved an order-dependent O(log n) slope bound for fixed maximum degree and treewidth using a tree-partition and a drawing with few edge lengths. The construction above scales the slots together with the outgoing edges of each bag. Consequently each parent-to-child slope depends on three finite indices even as the tree uses arbitrarily many lengths. The comparison concerns their stated general bound. Historical priority for the rational construction has not been established. [Graph drawings with few slopes, Theorems 11, 16 and 18](https://users.monash.edu.au/~davidwo/papers/DSW-Slopes-CGTA.pdf)

The partition input also follows with looser constants from the earlier theorem of Distel and Wood. For any fixed degree d and treewidth k their width is at most 18(k+1)d and host degree at most 6d. More generally the April 2026 partition theorem and the construction above give O(d³(k+1)²) slopes. [Distel–Wood, Theorem 2](https://arxiv.org/pdf/2210.12577) · [Distel–Kaul–Kaul–Wood, Theorem 2](https://arxiv.org/html/2604.05690v1)

Run `python3 tree_palette.py` for the exact rational construction and finite replay. The inequalities above cover every depth. The result is partial for entry 17 because its bound depends on treewidth.
