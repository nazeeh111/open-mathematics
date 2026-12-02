# A separator of one vertex forces descent

**Theorem.** Let T be a strong tournament on at least three vertices. If deleting x destroys strong connectivity, some edge incident with x has a reversal that strictly decreases the total simple directed cycle count. In particular, a smallest counterexample to the tournament conjecture would be strongly 2-connected.

Partition T−x into nonempty parts A,B with every interpart edge directed A → B. Such a partition exists because the strong components of a tournament are totally ordered by their edges. Let O be the vertices beaten by x, and I the vertices beating x. Put U equal to the number of nonempty simple directed paths in A starting in O∩A, and V equal to the number in B ending in I∩B. Single-vertex paths count toward U and V. Strong connectivity gives O∩A and I∩B both nonempty: without the former no path from x could enter A, and without the latter no path starting in B could leave B.

Consider any x → a with a in A. After reversal the created cycles correspond to indirect paths from x to a. Dropping the initial x leaves a positive-length path counted in U, since no such path can travel back from B into A. The singleton a cannot be obtained, so at most U−1 cycles are created. For every path counted in V prepend a and append x. The result is a return path from a to x. Its first transition goes from A into B and its last vertex before x belongs to I. These paths are distinct and supply at least V destroyed cycles. Thus the signed change is at most U−V−1. By global reversal, every b → x with b in B has change at most V−U−1. All cycle correspondences use the distinguished edge to fix rotation.

If U ≤ V, **every** indicated arc from x to A gives descent. If V ≤ U, **every** indicated arc from B to x gives descent. This proves the theorem. Selecting the part by this comparison matters; an arbitrary incident arc is not asserted to work.

There is a further consequence for the [graph of nondecreasing arcs](potential-order.md). It cannot contain a directed cycle meeting both A and B: such a cycle must use x and both an arc from x to A and an arc from B to x. This statement holds without assuming that T is strong. It localizes every cycle of nondecreasing arcs to x together with one strong component of T−x, by applying the comparison at each cut between successive components. A comparison of edges inside that component can still depend on the rest of T.

[Lean verification of the path inequalities](lean/cut-vertex.md)
