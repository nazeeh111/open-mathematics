# Lean checks for the five-arc fork

Run `lean FiveFork.lean` with Lean 4.19.0. Terminals 0 through 5 are a₀,a₁,a₂,b₀,b₁,y. A run has its own vertex and has arcs only to or from terminals, specified by two six-bit masks. The search counts directed closures through all run vertices. With no run it starts at the least terminal, and otherwise starts at the first specified run. At each extension the available mask excludes every vertex already visited. Including two-vertex compressed cycles involving a run has zero effect on the five reversal differences, since such cycles contain no terminal edge.

Lean checks the two internal core differences, −14 and −12, and the upper bound −4 for every elementary single-run type in both orientations. For two runs it checks a nonpositive difference for each unordered pair of types, including equal types represented by distinct run vertices.

For the high-run case, record the shore of each successive terminal and whether the transition to it is direct or passes through a run. The predicate `valid` imposes that a B-to-A transition must be direct. The kernel proves that a closed sequence of at most six transitions with at least five runs has zero direct A-to-B transitions. It sums the two shore crossing counts and proves the direct-edge budget by induction on the actual step sequence. A newly created cycle must use the newly reversed A-to-B edge, so this excludes every such cycle.

The finite computations use compiled evaluation (`Lean.ofReduceBool`, `propext`). The high-run proof uses only `propext` and `Quot.sound`. The correspondence to cycle groups, the elementary mask expansion and the three- and four-run exhaustive comparisons are supplied by [the argument and independent C++ enumerations](../five-fork.md).
