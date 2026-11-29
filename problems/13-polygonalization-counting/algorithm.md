# Counting by residual edge conflicts

This exact dynamic program counts undirected simple polygonalizations of distinct binary integer points, allowing a straight angle at an input vertex. It includes a counterexample to a smaller prefix state. The state bound is superpolynomial and gives no resolution of [TOPP 16](https://topp.openproblem.net/p16). For the published subexponential counting algorithm, see [Marx and Miltzow](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SoCG.2016.52).

## State and recurrence

Fix the start vertex $s$. For a simple directed path prefix ending at $t$, let $R$ be the unvisited points and let $U=R\cup\{s,t\}$. Keep the state $(t,R,B)$, where $B$ consists of the edges on $U$ that either contain another input point in their relative interiors or properly cross an edge in the prefix.

Banning edges that contain another input point preserves every simple polygonalization. Among the remaining edges, a nonincident intersection must be a proper crossing. A nonproper intersection would put an endpoint in another edge's relative interior, since the endpoints are distinct. For the same reason incident edges cannot overlap along a segment. Thus one can use strict orientation-sign tests to detect all prohibited crossings after banning the initial edges.

Initialize at $t=s$ with every other point in $R$ and the initial forbidden edges in $B$. For every $v\in R$ with $tv\notin B$, add the count for
```text
(t', R', B') = (v, R minus {v}, (B union crossings(tv)) restricted to R' union {s, v}).
```
When $R$ is empty, contribute one precisely when $ts\notin B$. Return zero for fewer than three points. Divide the result by two because every simple cycle appears in both orientations starting at $s$.

All vertices in a prospective suffix belong to $U$. The new active set is a subset of $U$, so any discarded edge stays irrelevant. The update bans exactly the new crossings against the appended edge, and testing each subsequent edge against the updated state also catches crossings within the suffix. Each permitted step covers a different next vertex, and the closing-edge check completes the test of simplicity. These facts prove the recurrence by induction on $|R|$.

The implementation uses exact integer arithmetic, and precomputes $O(n^4)$ pairwise edge tests. A bound on reachable states comes from the number of rooted path prefixes, $\sum_{j=0}^{n-1}(n-1)!/(n-1-j)!<e(n-1)!$. Processing each state takes polynomial time in the input bit length, and the implementation actually visits at least $2^{n-1}$ states on strictly convex inputs. For every subset of the non-root vertices, start at the root and visit that subset in cyclic hull order. The resulting chain is simple, so the recurrence reaches its state. Distinct subsets have distinct unvisited sets. Points $(i,i^2)$ for $1\le i\le n$ give such a family with $O(n\log n)$ input bits. This lower bound concerns this recurrence alone.

## A smaller state loses completion counts

Label the points $0$ through $7$ in the order below.

```text
(0, 5), (1, 0), (2, 1), (3, 6), (4, 7), (5, 3), (5, 5), (10, 0)
```

The simple prefixes $0,3,2,4,7,6$ and $0,3,4,2,7,6$ use the same points, share their first and last edges, and leave points $1$ and $5$ unused. For each prefix, the end $6$ can be extended to $5$ only, and the start $0$ can be extended backward to $1$ only. The sole candidate suffix is therefore $6,5,1,0$. It succeeds for the first prefix. For the second, edge $(5,1)$ crosses prefix edge $(2,7)$. The completion counts are $1$ and $0$. No three points in the example are collinear.

This rules out a completion-count state consisting solely of the visited set, the first and last edges, and the visible unused vertices from both endpoints. The full conflict state retains the status of edge $(5,1)$.

## Exponentially many conflict sets for one unused set

For each $k\ge1$, there is a general-position integer input with $6k$ points on which the recurrence reaches at least $2^k$ distinct conflict sets $B$ with $s,t,R$ fixed. Use the following strip of six points labeled $0$ through $5$.

~~~text
(0, 5), (1, 5), (2, 0), (3, 0), (4, 4), (5, 4)
~~~

The paths $0,1,2,5$ and $0,2,1,5$ are simple and leave vertices $3,4$ unused. Edge $(3,4)$ crosses $(2,5)$ of the first path and crosses no edge of the second. These checks follow from the integer orientation test. Use $k$ copies translated by $(6i,0)$ for $0\le i<k$. Concatenate any choice of local path in every strip, joining vertex $5$ of one strip to vertex $0$ of the next. The interior of each joining edge lies in the open vertical gap between the strips. Consequently all resulting prefixes are simple, share both endpoints and have the same unused set. The $k$ within-strip edges $(3,4)$ record the $k$ choices in the conflict set.

To put the combined point set in general position, replace $(x,y)$ by $(x,Dy+x^2)$, where $D=1+(6k)^3$. Each new triple orientation is $D$ times the old integer orientation plus the product of the three signed differences of its $x$ coordinates. That product is nonzero and smaller than $D$ in absolute value. Every nonzero orientation keeps its sign and every collinear triple becomes noncollinear. Within each strip the relevant crossing and noncrossing tests already hold with strict signs for the disjoint edges. The transformation preserves those tests and horizontal strip separation. Thus all $2^k$ prefixes are reachable and have distinct $B$ under this perturbation, with $O(k\log k)$ input bits. This is a lower bound for the explicit conflict states, without asserting that they all have different completion counts.

### All of these prefixes have zero completions

In the perturbed construction every point lies on or above the parabola $Y=x^2$. The points labeled 2 and 3 in the first strip lie on it. The tangent at each of their abscissas strictly separates that point from every other point, so both are exposed vertices on the lower hull. The unique leftmost point $s=0$ and unique rightmost point $t=6k-1$ are also exposed. These four occur in hull order $s,2,3,t$.

Every simple spanning polygon visits hull vertices in their cyclic order, up to reversal. Indeed, two disjoint polygonal subpaths joining alternating boundary points of the convex hull would intersect by the Jordan curve theorem (one may enlarge the hull slightly between the four selected points so the path interiors lie in the disk interior). Applied to four vertices, any other cyclic order would give two such disjoint subpaths.

Every displayed strip prefix begins at $s$, visits 2, and ends at $t$ with 3 still unused. Closing it would put the four vertices in order $s,2,t,3$, violating the hull condition. Thus **every one of the exponentially many conflict sets constructed above has completion count zero**. Tracking hull order permits a counter to discard this entire family. The fixed-unused-set construction consequently provides no lower bound on the number of different completion counts after hull-order pruning.

## Reproduce

Run `python3 count.py` in this directory with Python 3.10 or newer. The check verifies both prefixes and independently compares permutation enumeration with the recurrence on the full example. Both give 125 polygonalizations. It also checks convex, interior-point and collinear inputs and verifies the strip construction for $k=4$. Supply a JSON file of integer coordinate pairs as an argument to count another point set and add `--cross-check` to run the permutation count as well.
