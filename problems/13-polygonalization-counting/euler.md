# Relative Euler weights for polygonalizations

Let $P$ be a planar point set in general position, with $n\ge3$ points and $h$ convex hull vertices. Its noncrossing complex $\mathcal T$ has the segments spanned by $P$ as vertices and the pairwise noncrossing edge sets as faces. Each maximal face is a triangulation, with $m=3n-h-3$ edges. Lubiw, Masárová and Wagner prove that $\mathcal T$ is a piecewise-linear ball. They also characterize its interior faces: an edge set $G$ is interior if it contains the hull edges and every bounded complementary region of $(P,G)$ is convex. Here a convex subdivision means an interior face in this sense. [Lubiw, Masárová and Wagner, Theorem 12 and Proposition 13 in the preprint](https://arxiv.org/abs/1710.02741).

## The sum over a triangulated ball

For any face $C$ of a pure piecewise-linear simplicial ball whose maximal faces have cardinality $m$,
$$
\sum_{\substack{G\supseteq C\\ G\ \mathrm{interior}}}(-1)^{m-|G|}=1.
$$

Write $D=m-|C|-1$ for the dimension of the link of $C$. The faces of the link are the sets $G\setminus C$. If $C$ lies on the boundary, its link is a piecewise-linear $D$-ball, and the eligible sets are exactly the interior faces of the link. By the relative Euler characteristic of the ball and its boundary, their signed sum with sign $(-1)^{\dim(G\setminus C)}$ equals $(-1)^D$. If $C$ is interior, its link is a piecewise-linear $D$-sphere and all link faces qualify. In this case use the reduced Euler characteristic, which includes the empty face with sign $-1$. It also equals $(-1)^D$. In both cases,
$$
(-1)^{m-|G|}=(-1)^D(-1)^{\dim(G\setminus C)}.
$$
For a maximal face the link has only the empty face and the sum is directly one.

Apply this to every Hamilton cycle face $C$ and interchange the finite sums. With $H(G)$ the number of undirected Hamilton cycles of the straight-line graph $(P,G)$, the exact count is
$$
N(P)=\sum_{G\text{ a convex subdivision}}(-1)^{m-|G|}H(G).
$$
This weighting removes the unequal multiplicities obtained by summing over triangulations alone. When $P$ has interior points, the cycles are boundary faces, so using the absolute face sum instead loses the contributions. In fact each cycle then lacks at least one hull edge. Toggling that missing edge pairs all its arbitrary noncrossing supersets with opposite signs. The interior restriction in the identity is essential.

## Exponentially many triangulations can be necessary

A second exact identity partitions the cycles by a chosen triangulation containing each cycle, for example the constrained Delaunay triangulation with the cycle edges constrained and ties broken consistently. The partition corrects unequal support counts but can require exponentially many separate triangulations.

For a strip use the five points below, labeled $0$ through $4$.
```text
(0, 0), (1, 2), (2, 3), (3, 7), (4, 0)
```
The two paths `0,2,1,3,4` and `0,3,2,1,4` are individually simple and visit all five points. Edge `0–2` of the first path properly crosses edge `1–4` of the second. Use $k$ copies translated by $(5i,0)$, $0\le i<k$. Concatenate one path per strip with bridges between adjacent strips. Close this path through two additional points $(-1,-1)$ and $(5k,-1)$ below the original strips. Each of the $2^k$ choices is a simple spanning polygon. Two choices differing at any strip contain mutually crossing edges, so no triangulation supports both.

For general position, replace each point $(x,y)$ by $(x,D_0 y+x^2)$ with $D_0=1+(5k+2)^3$. All abscissas are distinct. A new orientation determinant equals $D_0$ times its old integer value plus the signed product of the three pairwise abscissa differences. The signed product is nonzero and has magnitude smaller than $D_0$. Thus all nonzero signs persist, and every zero becomes nonzero. Within a strip no three old points are collinear. The bridges are disjoint from strip interiors by their abscissas. Before the replacement, the closing edge between the added points has both endpoints strictly below every strip point, and its disjointness from all other edges follows from the preserved strict orientation signs with those points. The other closing edges are separated from strip interiors by abscissa. Consequently the $2^k$ polygons remain simple and pairwise incompatible. The $5k+2$ points use $O(k\log(k+2))$ bits.

Any partition of these polygons by a supporting triangulation has at least $2^k$ nonempty classes. For the relative Euler formula there are also at least $2^k$ distinct triangulation summands with $H(G)>0$. This bounds the cost of explicitly listing the contributing terms. It leaves open whether a polynomial-time algorithm could evaluate the signed sum implicitly. The identity uses the link Euler characteristic separately for each polygon and gives no way to compute the sum without obtaining the Hamilton counts or organizing cancellations across subdivisions.

Run `python3 -B verify_euler.py` to check the identity by enumerating small convex and nonconvex fixtures, and to check the construction on four strips.

## Local convex dissections do not give the same cancellation

One possible implicit shortcut is to work on an abstract boundary word and sum its rooted dissections into empty, positively oriented convex faces. Weight a face of size $r$ by $(-1)^{r-3}$. The total sign on an $n$-vertex disk with $f$ faces is $(-1)^{n-2-f}$. Convexity and emptiness are checked separately on each face, so this avoids checking the global embedding.

On the [eight-point crossing word](two-sided.md#adding-local-emptiness-still-permits-four-crossings), there are two such dissections with four faces, seven with five, and six with six. Their signed sum is one even though the boundary self-crosses. Cancellation across different words also fails on that same input: over all normalized words respecting the hull order the signed sum is 172, while there are 140 polygonalizations. [Exact enumeration](verify_signed_disk.py) recursively chooses the convex face incident to the root edge and independently dissects each of the induced intervals. This counts each abstract dissection once. The relative Euler identity above uses actual embedded subdivisions; omitting that requirement changes the numerical answer.
