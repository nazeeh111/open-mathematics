# A unique longest backward edge that increases the cycle total

For every m≥9 there is a tournament of order 2m+7 with a median order whose backedge graph contains **exactly one triangle**. Reversing its unique longest backward edge decreases the triangle count by two but *increases* the total number of simple cycles by

$$3^{m-1}-23\cdot 2^{m-1}+4.$$

At m=9 the reversal gains 59,957,006 cycles and loses 59,956,329, a net increase of 677. This rules out the longest-first median-order rule for the unrestricted count, including with just one backward triangle. The tournament has a different decreasing edge.

## Order and optimality certificate

Use the order v, O₀,…,O_(m−1), x, Y₁,Y₂,Y₃, z, H₀,…,H_(m−1), u. All arcs point forward except for u → v, u → O_i for all i, u → x, u → z, x → v, H_i → v for all i, and H_(m−1) → z. The only triangle of the undirected backward graph is on v,x,u. The arc u → v is uniquely longest.

Let π permute indices 1,…,m−1 cyclically by one place. The following are edge-disjoint directed triangles, written in cyclic order:

* (u,O₀,Y₃) and (u,O_i,H_i) for i≥1;
* (H₀,v,Y₃) and (H_i,v,O_π(i)) for i≥1;
* (x,v,O₀), (u,x,Y₁), (u,v,Y₂), (u,z,H₀), and (H_(m−1),z,H₁).

Each displayed triangle uses a different backward edge, and the forward edges are distinct (π has no fixed point). They certify 2m+5 backward edges in every order, attained by the specified one. In particular reversing u → v does move one step closer to a nearest transitive target.

## Counting all lengths

Delete u,v. The remaining tournament consists of a forward prefix O,x,Y followed by a block W on z,H, with every cross edge pointing toward W. Within W only its extreme arc is reversed from the forward order. To count gained cycles, the nonempty ordered interior must start at a vertex beaten by u and finish at a vertex beating v. Lost cycles exchange u and v in these requirements. The distinguished reversal edge accounts for rotation.

For interiors entirely in the prefix, gains must end at x and can use any subset of O, giving 2^m. Losses end in a nonempty subsequence of Y. They start in O or Y, and x is optional exactly when some O vertex was chosen. This gives (2^(m+1)−1)·7 losses. For interiors entirely in W the boundary conditions agree, since z loses to both endpoints and all H vertices beat both. For interiors crossing from the prefix to W, gains and losses must both end at H. The difference between the numbers of eligible prefix portions is one: starts in O cancel, starts at x give eight choices, and starts in Y give seven.

In W there are 2^(m+1)−1 increasing nonempty subsequences before reversing its extreme arc. Exactly one of these uses the extreme arc. Reversal adds 3^(m−1) paths because each intermediate vertex may lie before the new backward step, after it, or outside the path; both selected portions are increasing. Among the resulting paths exactly 1+2^(m−1) end at z: the singleton, or an increasing H subsequence ending at the last H vertex followed by z. Thus W supplies 3·2^(m−1)−3+3^(m−1) possible endings in H. Adding the prefix difference proves the formula. Positivity follows from (3/2)^(m−1)>23 for m≥9.

The only two-edge shortcut for u → v goes through x; its three two-edge returns go through the Y vertices. A separate arc O_(m−1) → x has no shortcut and has the return x → v → O_(m−1), so its reversal strictly decreases the full total by the [lengthwise injection](structure.md). Thus the construction is an obstruction to a selection rule only.

The [direct verifier](median-longest-obstruction.cpp) checks the edge-disjoint triangle packing, the sole backward triangle, and the separate decreasing-edge certificate. It enumerates simple paths from each endpoint independently in both directions for m=3,…,9. Run `c++ -O3 -std=c++17 median-longest-obstruction.cpp -o median-longest-obstruction.local`, then `./median-longest-obstruction.local | diff - median-longest-obstruction.txt`. [Exact counts](median-longest-obstruction.txt)
