# M. Separate sharp thresholds

Work on outerplane, simple, subcubic graphs of girth at least six. All marks have an external port. Use four separate uniform upper bounds on arbitrary positive edge activities. The independent reader found the first threshold and a three-mark witness at 33/50. The other proposed thresholds and the two new witness geometries are follow-ups to that result.

Let z be the smaller root of z=x+x³z², y=xz, b=z−x. Let d be the positive root of d²+(y²−y)d−x²y³=0. The proposals in increasing order are

* Z(a,b)Z(b,c)≤Z(a,c) fails above the root of 1−3x²+2x⁴−x⁶=0.
* Z(a,b)≤1 fails above the root of x+x³=1.
* For four ports in cyclic order the crossing product is the smaller one up to d+xy=1, near 0.68545.
* Avoiding a connected deletion is ordered in the target up to 1/sqrt(2).

Start with a hexagon with one base and decorate the second and fourth steps of the five-link detour recursively. Keep the mark closest to the first terminal in the first child. Use the two base endpoints and this mark for the first two tests. For the third put four copies on the second and fourth steps of both detours of a pair of fused hexagons. Each mark faces its nearest common terminal. For the fourth take the hexagon in order v,s,t,a,b,u and insert the piece on a,b. Test deletion of v. In the first two cases expect violations at 0.66 and 0.69. In the latter cases expect violations at 0.70 and 0.75, respectively. For each, find the first violating depth and check the previous and failing graphs using direct exact contraction on the explicit graph. For closer weights use outward bounds on the recursion and report any unresolved case. Reference x=1/sqrt(2+sqrt(2)) should pass throughout. Do not use a recursion to validate itself.

These are finite network statements. They do not assert an inequality in filled two-dimensional domains.
