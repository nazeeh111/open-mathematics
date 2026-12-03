# A decreasing incident edge after a random fixed-degree attachment

Fix an arbitrary tournament and add one vertex $x$. Fix its incidences to any chosen subset of the old vertices. On the remaining $r$ vertices prescribe that $x$ beats exactly $k$, where $0<k<r$, and choose its $k$ out-neighbors uniformly. With probability at least
$$1-\frac{1}{1+\max(k,r-k)}$$
**some single reversal among those $r$ free incidences strictly reduces the total number of simple directed cycles**. The bound holds even with adversarial choices of the base and the frozen incidences. A transitive base with all incidences free attains it for $k=1$ and $k=r-1$: exactly one attachment then extends the transitive order, and each other attachment has an incident descent (as follows either from the bound and integrality or the linear ordering).

## Exchanging two neighbors

Let $P_{ij}$ count nonempty simple paths from $i$ to $j$ in the base, putting $P_{ii}=0$. If $S$ is the full out-neighbor set of $x$, its incident cycles number $f(S)=\sum_{i\in S,j\notin S}P_{ij}$ by rooting at $x$. All other cycles are fixed. Put $w_{ij}=P_{ij}+P_{ji}$. Then $w_{ij}\ge1$ for distinct vertices because a direct arc joins them. The change in $f$ when $i$ is added, computed with $i$ absent, is
$$g_i(S)=\sum_j P_{ij}-\sum_{j\in S}w_{ij}.$$
This quantity is insensitive to membership of $i$ itself, and deletion of $i$ changes $f$ by $-g_i(S)$. Call an attachment stable if none of its free incident edges has a strictly decreasing reversal. Thus stability forces $g_i(S)\le0$ for included free vertices and $g_j(S)\ge0$ for excluded free vertices.

Suppose $S$ is stable, and exchange an included free vertex $i$ for an excluded free vertex $j$, producing $S'$. At $S'$ the marginal at $i$ has dropped by $w_{ij}$ and that at $j$ has increased by $w_{ij}$. **Both exchanged edges now individually give strict descent**, each by at least $w_{ij}$. In particular two stable free $k$-sets cannot share a $(k-1)$-subset, or both lie in the same $(k+1)$-subset. If there are $N$ stable sets, counting these lower and upper neighbors gives
$$kN\le\binom r{k-1},\qquad(r-k)N\le\binom r{k+1}.$$
Dividing by $\binom rk$ proves the probability bound.

## More than one decreasing reversal

Let $D$ count the free incident edges whose individual reversals decrease the total. For integers $0\le t<k$ one has
$$\Pr(D\le t)\le\frac{k(t+1)}{(k-t)(r-k+1)}.$$
The bound with $k$ replaced by $r-k$ also holds when $t<r-k$, by reversing all arcs. In particular, at balanced degree the probability that at most $t=o(r)$ edges work tends to zero, uniformly in the fixed data.

Count pairs consisting of an attachment with $D\le t$ and an included free vertex whose removal is nondecreasing. Each such attachment contributes at least $k-t$ pairs. Fix the lower set $L$ obtained by removal, retaining the frozen out-neighbors. Let $H$ consist of the possible additions $i$ for which $g_i(L)\le0$. Only $i\in H$ can produce one of the counted pairs. At $L+i$, every other $j\in H$ has strictly negative addition marginal since $w_{ij}>0$. Hence if $|H|>t+1$ no counted attachment occurs above $L$, and otherwise at most $t+1$ occur. There are $\binom r{k-1}$ lower sets. Combining the bounds and dividing by the size of the level gives the inequality.

Run `python3 pivot-shadow.py`. The [checker](pivot-shadow.py) directly enumerates cycles up to rotation for every labelled base of orders two through five and every free attachment, with no frozen edges. It checks both exchanged directions and the frequency bounds. [Transcript](pivot-shadow.txt)

These results permit stable attachments at particular pivots. In a [known eight-vertex example](pivot-cut.md#why-an-arbitrary-pivot-does-not-suffice), all reversals at the specified pivot are nondecreasing, and another edge decreases the total. The unrestricted question asks whether every cyclic tournament has such an edge somewhere.

[PivotExchange.lean](lean/PivotExchange.lean) verifies the two simultaneous strict inequalities and their quantitative margins for the two-coordinate integer cut polynomial. Its coefficients follow by expanding the displayed directed cut. The counting argument over subsets is proved above.

## Uniqueness on a degree level through nine base vertices

For every base of order at most nine, with all pivot incidences free, **at most one** attachment at each prescribed outdegree has no decreasing incident reversal. This gives an exceptional fraction of at most $1/\binom rk$ on these bases. This finite statement includes labelled attachments: the enumeration reduces only the base up to isomorphism, keeping every individual out-neighbor set on each representative.

Compile `c++ -std=c++17 -O3 pivot-levels.cpp -o pivot-levels` and run `./pivot-levels 9`. The [checker](pivot-levels.cpp) generates each base by all single-vertex extensions of representatives from the preceding order, using the existing [canonical adjacency encoding](tournament_canonical.hpp) to merge isomorphic bases. A depth-first search enumerates every positive-length simple directed path with fixed endpoints. Starting at the empty cut, the checker obtains every cut value by removing its least-indexed member and applying the exact addition marginal above. It compares every cut to every one-bit neighbor and counts the stable cuts separately by cardinality. Integers fit comfortably: the total number of positive-length ordered vertex lists of distinct vertices on nine labels is less than one million. The [transcript](pivot-levels.txt) includes all 191,536 nine-vertex isomorphism classes. The direct cycle recount above independently gives the same bound through order five.

For larger orders two different stable sets $S,T$ of the same size would require disjoint nonempty sets $A=S\setminus T$ and $B=T\setminus S$ of equal size. At each $i\in A$ the sum of $w_{ij}$ over $j\in A$ must be at least its sum over $j\in B$. Indeed $g_i(S)\le0\le g_i(T)$, and subtracting cancels the common neighbors. The corresponding inequalities with $A,B$ exchanged hold at every vertex of $B$. Thus $z=1_A-1_B$ satisfies $z^t Wz\ge0$ for $W=(w_{ij})$ with zero diagonal. In particular strict negativity of this quadratic form on all nonzero balanced ternary vectors suffices for uniqueness. Whether uniqueness holds on every strong base remains unresolved. The [component reduction](cut-vertex.md#strict-descent-on-both-sides-and-classification-of-stable-attachments) explains why strong bases suffice for this question.
