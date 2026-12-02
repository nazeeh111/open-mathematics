# Descent across a two-vertex separator

**Partial theorem.** Every strongly 2-connected tournament that loses strong connectivity after deletion of two vertices has an edge whose reversal strictly decreases the total simple directed cycle count. In combination with the [one-vertex comparison](cut-vertex.md), a smallest counterexample would be strongly 3-connected.

Delete pivots x → y and choose a nonempty directed cut A → B in the remainder. Write O_z for the out-neighbors of pivot z within A, and I_z for its in-neighbors within B. Strong connectivity after deletion of the other pivot ensures all four sets are nonempty. The following argument completes the small terminal-set cases of the [two-pivot comparison](separator-two.md).

## The additional mark

Suppose |I_x|≥3 and I_y consists of b₀ → b₁ with x → b₀ and b₁ → x. We show that the sum of the changes on all arcs from either pivot into A is strictly negative.

Use the augmented-gain injection from the two-pivot comparison. A gain for z → a is represented by a simple path from z to a, allowing the direct path as an extra input. Its terminal A-run starts after pivot r. In the two-pivot case r is the other pivot. The injection retains that A-run and supplies a B-path R from its end to z. It normally marks the original entrance from r to the first vertex of the terminal A-run. Single-pivot inputs, direct pivot transitions and restricted-start B-runs are handled by the combined one-pivot and two-pivot construction in [the preceding argument](separator-two.md#combining-one-pivot-and-two-pivot-cycles). Their outputs have one pivot, at most one A-run, or at most one B-run.

It remains to map inputs for which the z-to-r segment first uses an A-run and then a nonempty B-run P ending in I_r. The other segment consists of the terminal A-run and the formal closing step into z. The output preserves both A-runs and both pivot positions. Replace P by a nonempty B-path Q ending in I_r and insert a disjoint nonempty B-path R ending in I_z after the terminal A-run. Both new B-runs follow A, so their initial vertices are unrestricted. The result is an original cycle, and either of its two pivot-to-A arcs is an eligible loss mark.

Apply the following choices in order.

1. If P misses a vertex of I_z, take Q=P and R a missed singleton. For z=x, prefer a missed vertex of I_x outside I_y whenever one exists. Retain the normal mark at r.
2. If some vertex of I_z is interior to P, split just after the first such vertex, let R be the prefix and Q the suffix, and use the normal mark. Here R has at least two vertices.
3. Otherwise all of I_z lies among the two endpoints of P. Since |I_x|≥3, we have z=y, r=x. Both endpoints are in I_y. P ends in I_x, and I_y∩I_x={b₁}, so P starts at b₀ and ends at b₁. Take R=(b₀), let Q be the remaining suffix, and **mark the entrance at y**. This is the entrance of the first A-run after z, so it is an actual loss mark.

For a fixed choice of z, the normal-mark cases recover P from the two output B-runs. A singleton R means Q was P; for longer R concatenate R then Q. The exceptional case likewise recovers P by concatenation. It remains to check that its altered mark cannot duplicate an output from a normal-mark input. All exceptional outputs have two pivots, two A-runs and two B-runs. A normal-mark collision would therefore have r=y, z=x. The B-run immediately before y is the singleton b₀. The B-run immediately before x ends at b₁. A normal split at z=x would need the latter run followed by the former to form a directed path, which requires b₁ → b₀. The given edge goes the other way. A normal singleton insertion at z=x would require that the B-run before x be just (b₁) and that the retained P be (b₀). This P misses every member of I_x. Since I_x has at least three vertices and only one lies in I_y, the singleton preference chooses a vertex outside I_y. Thus this output cannot insert b₁. These checks prove injectivity across all marks and cases. The direct paths were additional inputs, and O_x and O_y are nonempty, so the actual gains are strictly fewer than the marked losses.

## A singleton early set

There is a simpler way to finish the (1,2) residual size pattern. Suppose O_x={a₀}, |I_y|=2 and |I_x|≥3. In the difficult two-A-run inputs, z=x would force the first A-run to start at a₀ and the terminal A-run to end at a₀. Simplicity excludes that input. Thus all such gains have z=y and r=x. If P misses an I_y vertex insert the singleton normally and mark the entrance at x. Otherwise split just after the first vertex of I_y, place the prefix in R and the suffix in Q, and mark the entrance at y. Since both members belong to P, the suffix is nonempty. The two marks directly distinguish insertion and splitting, including a singleton prefix. The reversed argument handles (2,1). This paragraph does not impose an orientation on the two terminal vertices relative to x.

## Exhausting the possibilities

Suppose all reversals are nondecreasing. The [sink and source argument](separator-two.md#residual-incidence-patterns) gives |I_x|≥3 and |O_y|≥3. If both late terminal sets have size at least three, the combined comparison already gives descent. Its dual applies if both early sets have size at least three. We may thus assume |O_x|≤2 and |I_y|≤2.

Every sink b of I_y must beat x. Otherwise the arc b → y has no shortcut, since B cannot enter A, the other members of I_y beat b, and x beats b. A return triangle exists via any a in O_y. Likewise every source of O_x must lose to y. Consequently, if the arc x → y has a two-edge shortcut in B, the set I_y must have two members with precisely the incidence pattern b₀ → b₁, x → b₀, b₁ → x used above. A shortcut in A gives that same case upon reversing the tournament and exchanging early and late parts and pivot names. In either case some reversal decreases. If there is no shortcut, there is a return triangle through any vertex in O_y outside O_x, a nonempty difference. The [shortcut-free injection](structure.md) then gives descent directly. This proves the theorem.

## Consequence for a minimum directed cut

If a smallest counterexample has a minimum directed cut of size four, at least one shore must be a singleton. Indeed, when both shores have at least two vertices the [minimum-cut classification](minimum-arc-cut.md) leaves a three-edge star with one leaf extended by a fourth edge. Deleting the star center and that leaf removes every backward edge while leaving both shores nonempty. This would be a separating pair, already excluded. The argument permits singleton shores of degree four.

## Direct check of the collision argument

The [finite control](separator-two-complete-check.py) enumerates all augmented gains for 576 eight-vertex inputs with two early vertices and four late vertices. It fixes the prescribed orientation b₀ → b₁ and the two terminal sets I_y={b₀,b₁}, I_x=B minus {b₀}. It varies both nonempty early out-neighbor sets and every unconstrained internal edge on the two shores. For every image it checks all cycle edges, absence of repeated vertices, the marked entrance, and uniqueness after rotation to the marked pivot. All six branches occur, including 448 images using the different mark. Run `python3 separator-two-complete-check.py` to reproduce the [transcript](separator-two-complete-check.txt). The unbounded result uses the explicit inverse and collision argument above.

[Lean verification of the exceptional mark](lean/separator-marks.md) checks its noncollision with the normal split and insertion branches for arbitrary run lengths. The other branches and the graph-level conclusion are proved in prose.
