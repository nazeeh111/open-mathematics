# What survives at a two-vertex separator

Let deleting x and y leave two nonempty sets A and B with A → B. The [cut-vertex comparison](cut-vertex.md) for a single deleted vertex forces descent across one side of the cut at that vertex. With two deleted vertices, both sides can fail at the same designated pivot even if the tournament remains strong after every single-vertex deletion.

## Smallest failure for a designated pivot

Take ten vertices with outgoing-neighbor bit masks

```text
254 508 1016 112 480 448 384 776 9 379
```

Bit j records an arc toward vertex j. Delete pivots 8 and 9, put vertex 0 in A and vertices 1 through 7 in B. Every edge across these sets goes from A to B. The tournament is strongly connected after deleting any one vertex. At pivot 9, the changes on 9 → 0 and 2 → 9 are +8 and +30. Thus there is a nondecreasing arc on both sides of the pivot. The other pivot has a decreasing reversal at 8 → 0, with change −774. Reversing 0 → 2 gives change −276. There are 1,035 cycles initially.

The [checker](separator-two.cpp) exhausts smaller orders. Generate one representative of each tournament type in A and in B by single-vertex extension and the [canonical adjacency word](tournament_canonical.hpp). Enumerate both part sizes and all incidences of y, followed by all incidences of x, including the edge to y. In a strongly 2-connected tournament each pivot must beat some vertex of A and lose to some vertex of B, since deleting the other pivot leaves a strong tournament. The filter uses only these necessary conditions. For each fixed extension by y, enumerate simple paths in the tournament with x deleted and apply the [cut formula](pivot-cut.md) to all out-neighbor masks of x. Retain a failure when some x → a and b → x have nonnegative changes and every single deletion passes forward and backward reachability. The designated pivot is the last vertex in the labeling, so allowing both directions to the other pivot covers any designation.

```sh
c++ -std=c++17 -O3 separator-two.cpp -o separator-two
./separator-two > separator-two-replay.txt
diff -u separator-two.txt separator-two-replay.txt
python3 separator-two-recount.py
```

The [transcript](separator-two.txt) exhausts orders four through nine and stops at the first failure of order ten. A tournament of smaller order cannot leave two nonempty parts after deleting two vertices. The Python check directly recounts cycles before and after each indicated reversal.

Running `./separator-two both` tests the stronger obstruction in which both pivots simultaneously have a nondecreasing arc to A and a nondecreasing arc from B. When the first pivot qualifies, a separate direct path enumeration checks the other one. The [second transcript](separator-two-both.txt) exhausts order ten, with 43,561,344 marked encodings at that order. In every strongly 2-connected tournament through order ten and every such cut, at least one pivot retains the one-sided conclusion: all its arcs to A decrease, or all its incoming arcs from B decrease. This finite check permits any nonempty part sizes and any internal orientations.

## A class with a decreasing cross-edge

Suppose the whole tournament consists of three nonempty blocks joined cyclically. If the largest size n is at least twice the smallest size minus one, one cross-edge reversal strictly decreases the total. Internal orientations are arbitrary.

For any digraph D on n vertices write hₖ for its number of ordered k-tuples of pairwise vertex-disjoint nonempty directed paths, including singleton paths, and set h₀=1. Then

$$k h_k\;\ge\;(n-k+1)h_{k-1}\qquad(1\le k\le n).$$

In a (k−1)-tuple, mark a vertex other than the k−1 starting vertices. If unused, append the vertex as a singleton last path. If used, split its path immediately before the marked vertex, preserving the order of the two pieces. To recover an input, either delete a singleton final path, or join two consecutive paths across an available arc. In the latter case the second starting vertex was marked. These options give at most k preimages. Thus hₖ≥hₖ₋₁ whenever n≥2k−1.

Rotate the block names so that A is largest and A → B → C → A. Let aₖ, bₖ, cₖ be their path counts. The sum of changes on all B → C edges is

$$- |B|\,|C| + \sum_{k\ge1}(a_{k-1}-a_k)b_kc_k.$$

Indeed the total number of paths from B to C with k B-runs is aₖ₋₁bₖcₖ. Such a path has k C-runs, and its ordered lists of disjoint runs in all three blocks can be chosen independently. Subtract the direct paths. In the opposite direction a C-to-B path has k runs in each block. This is the same distinguished-edge count used in the [cyclic-block comparison](cyclic-unequal.md). Every nonzero bₖcₖ has k at most the smaller of those two block sizes. The assumed size inequality gives aₖ≥aₖ₋₁ throughout that range, so the displayed sum is strictly negative.

This covers A → B → {x,y} → A for arbitrary A and B whenever some block has at least three vertices or the smallest block is a singleton. The remaining sizes (2,2,2) give three identical transitive blocks, covered by the identical-block comparison. The general case with arbitrary incidences continues in the following sections and the [completed argument](separator-two-complete.md).

## Arbitrary incidences with the early part

Suppose x and y both have an out-neighbor in A. For z in {x,y} put I_z={b in B : b → z}. Suppose that either I_x and I_y are disjoint and each has at least two vertices, or their intersection has at least three vertices. Then some arc from a pivot to A has a strictly decreasing reversal. All incidences between the pivots and A are arbitrary subject to the stated out-neighbor condition. Reversing every arc gives the dual test at B.

Sum changes over the arcs z → a from the pivots to A. Lost cycles are counted with a distinguished original entrance arc from a pivot to A. For each such z → a, count every simple path from z to a as an augmented gain. The true gains omit the direct path. It suffices to inject augmented gains into the lost cycles with their entrance arc distinguished.

Write an augmented gain as a cyclic word by adding the formal closing step a → z. The last run of A vertices ends at a and immediately follows some pivot r, since B cannot enter A. We keep this entire run and mark the edge from r to its first vertex. We replace the formal closing step by a passage through a nonempty B-path ending at a vertex of I_z. This gives an old directed cycle. To keep the cycle simple, we may also replace the B-run on the other segment, as follows.

If r=z, the path visited no other pivot after r and before a. If it visits the other pivot at all, that visit must occur before r, which is impossible since z starts the path. Thus this path uses no B vertices. Insert any fixed singleton from I_z. If r differs from z, the segment from z to r has at most one B-run, necessarily at its end. If it has none, again insert a fixed singleton from I_z. Otherwise call that B-path P. It ends in I_r. We replace P by Q ending in I_r, and insert a second path R ending in I_z after a. Require Q and R to be disjoint. If P was preceded by a vertex of A, Q can start anywhere in B. If P was preceded directly by z, Q must start outside I_z.

Use the following deterministic choices, breaking ties by fixed vertex labels or path order.

* If P misses a vertex of I_z, take R to be such a singleton and keep Q=P.
* Otherwise P contains all of I_z. For the unrestricted start, take an interior vertex of P in I_z and split immediately after it. Put the prefix in R and the suffix in Q. The required interior vertex exists when the intersection has size at least three. In the disjoint case P ends in I_r outside I_z, and at most its first vertex can prevent a split after an interior vertex of I_z.
* For the restricted start, P starts outside I_z. If it has a transition from I_z to the outside, split at such a transition, again using R as the prefix and Q as the suffix. R contains at least two vertices and starts outside I_z.
* Otherwise P consists of an outside prefix followed by all of I_z in a terminal run. Its last vertex belongs to the intersection with I_r. Only the large-intersection case is possible. Select a vertex of the intersection different from the last two vertices and split immediately after it. Here Q is the prefix and R is the suffix. R lies in I_z and has length at least two vertices. Q starts outside I_z and ends in I_r.

For inversion, r is the tail of the marked edge. If both pivots occur, z is the other pivot. Otherwise z=r. The marked A-run determines a uniquely as its last vertex and the newly inserted B-run R follows it. In the two-pivot case the segment from z to r determines whether an old P existed, since Q is always nonempty when P existed. Its A content determines whether Q had a restricted start. A singleton R encodes insertion. For a longer R, concatenate R,Q in the unrestricted case. In the restricted case concatenate R,Q if R starts outside I_z, or Q,R if it starts in I_z. This recovers the unique original path with its formal closing step. Thus the sum of actual changes is at most minus the number of pivot-to-A arcs, which is strictly negative.

The cases of overlap one or two can obstruct the restricted-start splitting step. For example, in the directed triangle o → i → j → o with I_z=I_r={i,j}, there are two paths from outside I_z to I_r, namely oi and oij. Only oi has a disjoint nonempty additional path ending in I_z. This shows why extending this counting argument to arbitrary terminal sets requires an additional comparison.

## Combining one-pivot and two-pivot cycles

For a strongly 2-connected tournament the disjointness or overlap condition above can be removed whenever each of I_x and I_y has at least three members. Again some pivot-to-A reversal decreases, with arbitrary incidences in both parts.

Let C be the last strong component of T−{x,y}. It lies in B, since no vertex of B can reach A in this deletion. Both terminal sets I_z meet C: after deleting the other pivot, strong connectivity requires a way to leave C by reaching z. Inside C choose, for each r, a fixed B-path starting in the other pivot's terminal set I_z and ending in I_r. Permit a singleton when the selected endpoints agree.

Modify the injection as follows. For a single-pivot augmented gain based at r, append this fixed B-path. Its initial B vertex belongs to I_z. For a two-pivot gain in which the z-to-r segment consists of z, a B-run P and r, delete z and join the terminal A-run directly to P. The resulting old cycle uses only r. Its distinguished entrance r → A is preserved, and its B-run starts outside I_z because z originally beat that first B vertex. The start of the B-run now separates the two kinds of one-pivot output. Recover the second kind by reinserting z before the B-run and restoring the formal step into z. For the first kind simply remove the fixed B-path.

All other two-pivot gains use the previous construction. Whenever an existing B-path must be split, it follows a nonempty A-run on the z-to-r segment. Its replacement can therefore start anywhere in B. At least three vertices of I_z ensure that if P uses all of them, some such vertex is interior, permitting the unrestricted split with a nonsingleton prefix. No restriction on the overlap of I_x and I_y occurs in this case.

## Residual incidence patterns

Write O_z for the out-neighbors of z in A, and name the pivots x → y. Both O_z and I_z are nonempty by strong connectivity after deleting the other pivot. If some sink b of the subtournament on I_x exists, the arc b → x has no shortcut: vertices in A beat b, its possible intermediates in B must lie in I_x, and y cannot be an intermediate since x beats y. For any a in O_x the return triangle is x → a → b → x. The [edge injection](structure.md) gives strict descent. By reversing all arcs and exchanging part and pivot names, a source in O_y likewise yields descent. Thus a counterexample must have |I_x| and |O_y| at least three. The combined injection and its dual leave only |I_y| and |O_x| in {1,2}.

A source a of O_x must be beaten by y: otherwise x → a has no shortcut, since intermediates in A must lie in O_x, B cannot enter A, and y would fail to reach a. Any b in I_x gives a return triangle. Likewise a sink b of I_y must beat x. Each of these size-one or size-two sets has such a source or sink. Consequently there is at most one shortcut x → a → y in A and at most one x → b → y in B. If both small sets are singletons, x → y has no shortcut. It has a return triangle since |O_y|≥3 and |O_x|=1, so some a in O_y beats x. This removes the (1,1) case. The [additional-mark argument](separator-two-complete.md) handles the three remaining patterns (1,2), (2,1) and (2,2).

There is an additional choice of cut in the singleton cases. If O_x={a} and A has at least two vertices, deleting a and y instead leaves the cut (A minus a) → (B together with x). If I_y={b} and B has at least two vertices, deleting x and b leaves (A together with y) → (B minus b). Each assertion follows by checking the new cross edges to the transferred pivot. Thus minimizing the size of the early part among all two-vertex cuts excludes a singleton pivot out-neighborhood in that part, unless the early part itself is a singleton. The latter supplies a vertex of indegree at most two and hence descent in a strong tournament. The reversed statement applies to a smallest late part.
