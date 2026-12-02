# A decreasing exceptional edge in the four-edge fork

**Theorem.** Partition a strongly connected tournament into A and B. Suppose its only arcs from B to A are y → a₀, y → a₁, y → a₂ and x → a₀, where x → y and a₀ → a₁ → a₂ → a₀. If there is any vertex outside these five terminals, reversing y → a₂ or x → a₀ strictly decreases the total count of simple directed cycles.

For an arc e write Δ(e) for the total after reversal minus the original total. Both totals count cycles up to rotation. Consider the linear combination

$$D=\Delta(y\to a_2)+2\Delta(x\to a_0).$$

## Partition by runs

A cycle using at least one terminal determines a set of exterior paths, its maximal nonempty consecutive runs of vertices outside the five terminals. These runs are ordered internally and are pairwise disjoint. Fix such a set of k distinguishable paths without fixing their cyclic order. A cycle using exactly these runs corresponds to a simple cyclic word on terminals and k marked symbols in which all marked symbols appear and none are adjacent. Replacing each symbol by its path gives the inverse correspondence. Since only a terminal-to-terminal arc is changed, the same grouping applies before and after either reversal. Cycles entirely outside the terminals cancel.

Write N⁻ for the terminals permitted immediately before a run and N⁺ for the terminals permitted immediately after it. Empty sets contribute zero. An exterior arc cannot go from B to A. This leaves the following possibilities.

| Sequence of shores visited | N⁻ | N⁺ |
| --- | --- | --- |
| Only A | nonempty subset of {a₀,a₁,a₂} | {x,y} together with any subset of {a₀,a₁,a₂} |
| Only B | {a₀,a₁,a₂} together with any subset of {x,y} | nonempty subset of {x,y} |
| A followed by B | nonempty subset of {a₀,a₁,a₂} | nonempty subset of {x,y} |

These three lists have 56, 12 and 21 entries, respectively. Overlap of entries across the lists only repeats checks. For k ≥ 4 at most 5−k ≤ 1 consecutive terminal-to-terminal edges occur in a word, since a marked symbol needs a following terminal. A newly created cycle would traverse the new A-to-B edge and subsequently cross from B back to A. That second crossing must use a distinct direct terminal edge. Hence no group with k ≥ 4 can give a positive contribution.

## Finite comparison for at most three runs

Form the graph on the terminals and one new vertex per marked symbol. Insert arcs to and from it according to N⁻ and N⁺. Distinct marked vertices have no connecting arcs. Count simple cycles visiting every marked vertex, and compare the counts under the two separate flips. If a symbol is present, rooting at one designated symbol eliminates rotation. In the core alone root at the least terminal. A compressed two-vertex cycle consisting of a terminal and a symbol uses no direct terminal edge, so cancels in the comparison.

The [direct checker](fork-pattern.cpp) exhausts multisets from the 89 listed types. Even two symbols of the same type stand for distinct paths, and occupy distinct vertices in the computation. It enumerates each simple path from the root by adjoining an unused out-neighbor; each prefix with a closing edge contributes if all the required symbols have occurred. The extremal observed contributions to D are:

| k | Type multisets | Minimum | Maximum |
|---|---:|---:|---:|
| 0 | 1 | +2 | +2 |
| 1 | 89 | −27 | −1 |
| 2 | 4,005 | −68 | 0 |
| 3 | 121,485 | −108 | 0 |

Thus the entire core costs two units, every possible nonempty group has nonpositive contribution, and every one-run group with nonempty boundary sets contributes at most −1. The [independent enumeration](fork-pattern-search.cpp) instead lists terminal orders and all positions splitting them into nonempty segments between consecutive symbols. It records all four individual change vectors, with extremes for D agreeing with this table.

## Accounting for the core

Suppose B has an additional vertex. Some such vertex z beats x or y, since otherwise no vertex in B outside {x,y} has an arc leaving that set of exterior vertices, violating strong connectivity. Fix the single run (z). For a singleton the outgoing terminal mask is the complement of its incoming mask. Encode the incoming mask in the bit order a₀,a₁,a₂,x,y. In this case it is 7, 15 or 23. The contributions of this single-run group to D are −22, −9 and −8 respectively. Every other nonempty group contributes at most zero. Thus D < 0.

Suppose instead that every additional vertex belongs to A. Strong connectivity requires some A-terminal to beat an exterior vertex. Any such singleton has incoming mask 1 through 7, with respective contributions −15, −3, −16, −2, −20, −6 and −22. If there are at least two such vertices or one with mask different from 4, the total D is negative. The remaining case has a unique such vertex z, beaten just by a₂ among the terminals. If there is any other exterior vertex, strong connectivity gives an arc z → z′ to another exterior vertex: otherwise all the other exterior vertices can only send arcs to the terminals and z. The separate one-run group (z,z′) has nonempty boundary sets because a₂ beats z and z′ beats both x and y. It contributes at most −1, giving D < 0. If z is the only exterior vertex, its group and the core together give Δ(y → a₂) = −4 by the direct count. This proves the theorem.

Consequently the [minimum-cut classification](minimum-arc-cut.md) rules out a four-edge cut with two nonsingleton shores in a smallest counterexample. A dual fork has the identical conclusion by global reversal. In the exceptional five-vertex core the four exceptional changes in the displayed order y → a₀, y → a₁, y → a₂, x → a₀ are +3,+1,0,+1. The need to offset that core is why treating every pattern as individually nonpositive, including the empty pattern, would fail.

## Reproduction

```sh
c++ -O3 -std=c++17 fork-pattern.cpp -o fork-check.local
./fork-check.local | diff - fork-pattern.txt
c++ -O3 -std=c++17 fork-pattern-search.cpp -o fork-search.local
./fork-search.local > fork-vectors.local
```

Each row of the second output gives k followed by k pairs of terminal masks and four changes in the core arc order above. For each k it retains one input for each distinct four-vector. [Direct transcript](fork-pattern.txt)
