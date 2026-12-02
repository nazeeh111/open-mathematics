# Six backward arcs forming a bipartite cycle

**Theorem.** A strongly connected tournament with a partition into shores A and B whose B-to-A arcs form a bipartite cycle of length six has a reversal that decreases the total count of simple directed cycles. When all six backward arcs have a two-edge shortcut and there is a vertex outside their six endpoints, one of the six backward arcs itself supplies the decrease.

Label the exceptional arcs bᵢ → aᵢ and bᵢ → aᵢ₊₁, with subscripts taken modulo three. Every two-edge shortcut on an exceptional arc must use another exceptional arc incident at its tail or head. As in the [cut argument](minimum-arc-cut.md), orient the line graph of the exceptional arcs toward an arc when the adjacent arc supplies a shortcut. At a common B-tail the orientation follows the orientation between the A-heads. At a common A-head it reverses the orientation between the B-tails. The line graph is itself a six-cycle, so if every vertex has positive indegree the orientation goes all the way around it. Choosing the direction in which we label the bipartite cycle gives aᵢ → aᵢ₊₁ and bᵢ₊₁ → bᵢ for all i.

## The orientation with six shortcuts

Let D be the sum of the six individual reversal changes. Partition cycles by their distinguishable maximal runs of vertices outside the six terminals. The [five-edge comparison](five-fork.md) gives the counting argument for the same three-terminal shore sizes. In brief, an exterior run stays on A, stays on B, or crosses from A to B. A run on A can be entered from a subset of A-terminals and can exit to any B-terminal or a permitted A-terminal. A run on B has the dual boundary conditions. A crossing run can be entered from a subset of A-terminals and can exit to a subset of B-terminals. Every nonzero group expands, by linearity in each boundary mask separately, into elementary groups drawn from the same 57 types. Distinct runs remain distinct when their types coincide.

The two enumerators independently give these extrema of D on elementary patterns.

| Exterior runs | Patterns | Minimum | Maximum |
|---:|---:|---:|---:|
| 0 | 1 | 0 | 0 |
| 1 | 57 | −42 | −10 |
| 2 | 1,653 | −62 | 0 |
| 3 | 32,509 | −120 | 0 |
| 4 | 487,635 | −40 | 0 |

For five or more runs there is room for at most one terminal-to-terminal arc. A created cycle would need both the newly reversed A-to-B arc and a separate B-to-A arc, which must also join two terminals. Such a group therefore cannot increase D.

If an exterior vertex exists, strong connectivity gives an arc from a terminal into the exterior. From the head of that arc take a shortest path back to the set of terminals. Its nonempty exterior portion is a simple run with at least one permitted predecessor and successor. The group with just this run expands into at least one elementary one-run group, each contributing at most −10. All other groups contribute at most zero, including the core. Consequently D < 0. In the core alone the six exceptional changes are zero; the established [finite check](bounded.txt) supplies a decreasing edge there.

## When a shortcut is missing

Suppose b → a has no shortcut. If it has a return triangle, reversing it gives strict descent by the [path injection](structure.md). Otherwise every third vertex has identical relations to a and b. Inside A, b beats exactly a and its other exceptional neighbor, so a has exactly one out-neighbor in A. Moving a to B removes the two exceptional arcs entering a and adds exactly one backward arc to its former A-out-neighbor. This leaves a five-edge cut. The A-shore retains at least two vertices because it originally contained all three A-terminals. Thus the [five-edge bound for nonsingleton shores](minimum-cut-ratio.md#every-two-nonsingleton-shore-cut) yields a decreasing edge.

## Reproduction

The [cycle enumerator](five-fork.cpp) counts cycles visiting every marked run before and after each individual reversal. The [terminal-order enumerator](five-fork-orders.cpp) instead classifies cyclic terminal words and their occupied gaps. Use the optional mode below to reproduce the [six-cycle transcript](six-cycle-cut.txt).

```sh
c++ -O3 -std=c++17 five-fork.cpp -o five-fork.local
./five-fork.local --six-cycle > six-cycle-replay.local
diff -u six-cycle-cut.txt six-cycle-replay.local
c++ -O3 -std=c++17 five-fork-orders.cpp -o five-fork-orders.local
./five-fork-orders.local --six-cycle | diff - six-cycle-cut.txt
```
