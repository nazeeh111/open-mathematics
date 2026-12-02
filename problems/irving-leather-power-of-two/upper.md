# A necessary rotation condition at order eight

A complete strict profile of order eight with at most nine rotations of length two has at most **265 stable matchings**. Every profile with at least 268 stable matchings therefore needs at least ten such rotations. This argument leaves the unrestricted maximum open.

## Fixing incomparable rotations

Call a rotation of length two a swap and any longer rotation long. We use the rotation theorem. Stable matchings correspond bijectively to ideals of the rotation poset and hence to antichains via the maximal elements of an ideal. A linear extension lists eliminations from the men-optimal to the women-optimal matching. Each elimination cyclically permutes the current partners of the participating men. Each affected man strictly worsens his partner and each affected woman strictly improves hers. Rotations sharing a participant are comparable. [Irving and Leather](https://doi.org/10.1137/0215048) and [Karlin, Oveis Gharan and Weber, §2](https://arxiv.org/abs/1711.01032).

For an antichain $S$ of swaps, count antichains with exactly those swaps by counting long-only antichains in the subposet of rotations incomparable with every member of $S$. These rotations act on a residual market of size $m=8-2|S|$. Indeed, first eliminate all strict predecessors of $S$ and then $S$. Next eliminate the incomparable subposet in a linear extension. Each predecessor of any of its elements is either already eliminated or belongs to that subposet. Throughout this segment the agents in $S$ keep their partners. Each remaining man visits at most $m$ partners, giving at most $m(m-1)$ male participations in the segment.

Let $B_m(d)$ bound the number of long-only antichains in such a segment with $d$ swaps.

* At order eight there are at most $r=\lfloor(56-2d)/3\rfloor$ long rotations. Three of these cannot be pairwise incomparable because that would require nine men. By Dilworth's theorem two chains cover the long subposet. Choosing at most one element of each chain gives $B_8(d)=(1+\lfloor r/2\rfloor)(1+\lceil r/2\rceil)$.
* At order six put $c=\lfloor(30-2d)/3\rfloor$. Two incomparable long rotations must each use three men and three women. Their male triples are complementary, as are their female triples. At most two rotations can use a specified pair of triples. Each participation of a particular man in such a rotation gives him a new partner from the female triple, and his partner before the first such rotation also belongs to that triple. Every connected component of the long incomparability graph with an edge thus lies in a $K_{2,2}$ between complementary support types. With $h$ vertices, this graph has at most $h$ edges. Equality requires every component to be a 4-cycle, so $4$ divides $h$. There are no larger cliques. Counting the empty antichain, singletons and edges and using $h\le c$ gives $B_6(d)=1+2c-\mathbf{1}_{4\nmid c}$.
* At order four the long rotations are totally ordered. Starting with the identity, enumerate all sequences of 2-, 3- and 4-cycles in which no man revisits a partner after changing partners. Every interval of eliminations considered here gives such a sequence after relabeling women. Recording the maximum number of long moves for each swap count $d=0,\ldots,6$ and adding one for the empty antichain gives $B_4(d)=(4,4,3,2,2,1,1)$. The script checks this by traversing all admissible prefixes.
* At orders two and zero there are no long rotations and one long-only antichain.

## Summing over the swap graph

Let $G$ have one vertex for each of the $t$ swaps and an edge for each incomparable pair. Write $d_i$ for a vertex degree, $x_{ij}$ for the number of common neighbors of adjacent vertices $i,j$, and $q_j$ for the number of $j$-cliques. Different members of a clique use disjoint men and women, so cliques have size at most four. The number of stable matchings is at most
$$
B_8(t)+\sum_i B_6(d_i)+\sum_{ij\in E} B_4(x_{ij})+q_3+q_4.
$$
The degrees and common-neighbor counts give exactly the numbers of swaps in the respective residual segments. An edge has at most six common neighbors by the participation budget at order four.

Any triangle extends to at most one 4-clique. The other two men and two women determine the only possible support of a fourth swap, and a second swap with that same support would revisit a partner. Consequently the graph induced on the common neighborhood of an edge has maximum degree one. Count triangles over their three edges and 4-cliques over their six edges to obtain
$$
q_3=\tfrac13\sum_{ij\in E}x_{ij},\qquad
q_4\le\tfrac16\sum_{ij\in E}\lfloor x_{ij}/2\rfloor.
$$

For adjacent vertices of degrees $a,b$, their common-neighbor count $x$ belongs to $[\max(0,a+b-t),\min(a-1,b-1,6)]$. Let $w(a,b)$ be the maximum of $6B_4(x)+2x+\lfloor x/2\rfloor$ over this interval. It bounds twelve times the contribution per endpoint from the edge and its shares of the two clique sums. The script enumerates sorted lists of $t$ degrees between zero and $t-1$. It skips lists with odd sum and lists whose largest $k$ entries sum to more than $k(k-1)+\sum_{j\le t-k}\min(k,d_j)$ for some $k$. The latter inequality follows by counting incidences inside and outside the set of those $k$ vertices. At vertex $i$ it takes the $d_i$ largest weights over all possible other vertices, using $-1$ for an impossible neighbor. For an actual graph the sum of those largest weights dominates the sum over its neighbors. Dividing the total weight by twelve and rounding down after adding the integral terms gives the reported bounds.

| Number of swaps | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Upper bound | 100 | 120 | 130 | 145 | 172 | 187 | 205 | 228 | 247 | 265 |

Run `python3 upper-rotations.py` from this folder. All arithmetic is integral. A degree-list bound can exceed what any realizable poset achieves. Applying the same relaxation at ten swaps already gives a bound above 268. Exploiting the common-neighbor choices jointly or the partner changes between cliques would require further arguments.
