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

## Reproduce

Run `python3 count.py` in this directory with Python 3.10 or newer. The check verifies both prefixes and independently compares permutation enumeration with the recurrence on the full example. Both give 125 polygonalizations. It also checks convex, interior-point and collinear inputs. Supply a JSON file of integer coordinate pairs as an argument to count another point set and add `--cross-check` to run the permutation count as well.
