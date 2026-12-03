# Reduction to 4-edge-connected simple quartic components

**An absolute slope bound exists for all finite simple graphs of maximum degree four if and only if one exists for finite disjoint unions of simple 4-regular, 4-edge-connected graphs.** The hypothesis allows a palette chosen for the whole input. In particular, any unboundedness proof could in principle be witnessed within that narrower class. This does not require that the witness be connected.

Assume the bound in the restricted class is k. The construction below gives O(k²) directions for the full class. The numerical constant in this estimate is absolute and includes the bounded-pathwidth drawing bound.

## What the atom assembly needs

Use the [quartic regularization and two-edge-cut assembly](matching-reduction.md). After splitting into blocks, suppressing paths, and forming the cactus of two-edge cuts, each atom has a loopless quartic multigraph torso T with every nontrivial cut of size at least four. The assembly needs a drawing only of its actual simple internal graph J: discard the virtual occurrences and retain one edge per actual adjacent pair. No torso completion edge is required in the final drawing. If all the J have a common palette of C directions, the cited assembly, path restoration and articulation gluing give at most 2(C+47) for the input.

Write n=|V(T)| and l=2n−|E(J)|. On every proper nonempty subset U, the budget 4|U|−2|E(J[U])| is at least the corresponding cut of T, hence at least four. There are three cases.

- If l≥2 the budget on the whole set is also at least four. The [induced completion criterion](regular-completion.md) embeds J into a simple 4-edge-connected quartic host.
- If l≤1 and T is simple, T itself is a suitable host.
- Otherwise l=1 and T has exactly one doubled edge uv. Its simple support equals J. This is the case treated below.

## Eliminating the double edge

Start W={u,v}. Its cut has size four. While an outside vertex w has at least two incidences into W, absorb it. The change in the boundary size is 4−2|E(w,W)|. If the enlarged set is proper, its boundary has size at least four, so w has exactly two incidences into W and the new boundary is again four. If the last remaining vertex is absorbed, it has four incidences into W and the process ends.

The graph induced on W has pathwidth at most four even when W is the entire torso. Use the absorption order, starting with u,v. After every proper prefix at most four earlier vertices have an edge to the future, by the boundary count (also true after u alone). A bag containing these earlier vertices and the next vertex covers each edge at its later endpoint, and each vertex persists until its last future neighbor. Dropping the duplicate occurrence cannot increase the width.

If W is proper when growth stops, its four boundary edges go to distinct outside vertices. Contract W to x to obtain Q. This is a simple quartic graph: the original double edge was internal, and no outside vertex now has two edges to x. Cuts lift to cuts in T, giving 4-edge-connectivity. Inside W, every boundary vertex has at most two external incidences, since u,v started with two each and each later addition retained at most two. These numbers can only decrease for an already absorbed vertex.

Take the disjoint union of all the needed simple hosts, including one Q per proper exceptional region. Draw this union with the assumed k directions and separate the components by translations. Regions equal to a whole torso can be drawn with a fixed bounded-pathwidth palette. There is at most one region to restore per Q. In particular no restored region shares an exterior neighbor with another one in its component.

## Placing the boundary vertices

Write the four outward unit rays from x as d₁,…,d₄. They are distinct as rays; opposite directions are allowed. An external incidence group is the set of rays assigned to a single boundary vertex of W. Group sizes are at most two. Replace x by one port per group. Use coordinates x+εLz where L>0 is common to that region and ε>0 is common to the finite input. The following configurations specify z.

1. Four single groups. Put each port on its unit ray (z=dᵢ), taking L=1.
2. One double group (a,b) and two singles. Put the double port on ray a, with z=a and L the old length from x to the neighbor on b. Put each single on its own ray at a generic positive radius in these normalized coordinates. Choose the two radii so the three ports are noncollinear: the three rays are distinct, at most two lie on one line, and the single radii vary independently. For nonparallel a,b also avoid a single offset whose difference from a is parallel to b. This excludes at most one radius per single (if its ray is parallel to b, the offset from a is already transverse). Use the same radii for each occurrence of a given ordered ray pattern.
3. Two double groups. If some pair (a,b) is nonparallel, move that port to z=a with L the length to the b-neighbor, leaving the other port at z=0. If both pairs are straight through x, their lines are distinct. Put each port at one unit offset along its own line, taking L=1.

The exterior edges to the singles retain their slopes. For a moved double port, its a-spoke stays on the old line. Its b-spoke either stays there too (opposite rays), or has vector L(b−εa). Thus at most O(k²) exterior directions occur even though the original lengths may vary arbitrarily. The stationary endpoint x in case 3 is behind the moved port on its a-spoke and off its b-spoke. A ray from the stationary port cannot contain the moved port, since the four original rays were distinct. In case 2, an opposite single ray on the same line as a points away from the double port. If the double uses two opposite rays, neither single lies on their line. These observations and the transverse differences required in case 2 keep other ports off the exterior segments for sufficiently small ε. With at most two ports in case 3, there is no third port to block an internal port edge.

## Filling W

Use the [bounded-treewidth port construction](clique-free.md). Delete the ports temporarily, mark their at most sixteen remaining neighbors, and complete the marks to a clique. Adding all marks to every path-decomposition bag increases width by at most sixteen, and the degree bound increases by at most fifteen. The [tree-partition drawing](tree-partitions.md) gives the remaining vertices a bounded palette. Its root can be chosen so the marked clique lies in the root bag and at most one neighboring bag. Their positions therefore lie in a fixed finite list of slots.

In the normalized port coordinates place these interior drawings with a generic common rotation and translation. They avoid the port-to-port lines, and differences from each port to every interior point can be made transverse to each limiting exterior ray there. Translation also avoids a third point on a port-to-interior edge: when the third point is interior, its nonzero difference from the interior endpoint is fixed, and the translated line in that direction can avoid the port. For a third port the two port positions are already fixed. The resulting spokes have directions from the finite marked-slot and port lists. The choices concern finitely many proper exclusions in each input. Now shrink by εL about x. All nonincident old vertices and segments clear the old site and the old exterior segments wherever required by properness. Inside its neighborhood the normalized transversality and the explicit port checks give the remaining clearances. Crossings between segments away from vertices are permitted.

For a quadratic count, the positive radii in case 2 may actually be chosen as **two common scalars for all ordered patterns in the finite input**, since each pattern excludes only proper algebraic conditions on that pair. The total port-offset list then has O(k) entries. Its chords use O(k²) directions and lines to the fixed marked slots use O(k). All other internal directions have an absolute bound. Hence the assembled atom palette has C=O(k²). Applying the assembly bound proves the asserted implication; the reverse implication follows by inclusion.

Nazeeh Abdul-Hadi selected the original problem and conventions. Codex developed this reduction using the prior atom assembly and tree-partition results. The exceptional-region cut count and port cases were independently reviewed. The new reduction is a written proof; the full degree-four dichotomy remains unresolved.

Run `python3 double_torso.py` in the problem folder for exact finite growth controls. The script exhausts all cuts of its example torsos and checks simplicity and edge connectivity of the contraction.
