# Ádám’s conjecture for tournaments

**Partial results, 2 December 2026.** Every nontransitive tournament on at most nine vertices has a cycle-reducing reversal. The same conclusion holds at arbitrary order if the vertices split into two transitive sets, if deleting at most three vertices leaves a transitive tournament, or if the tournament is round. The structural proofs produce a strict decrease for triangles and a weak decrease separately at each greater length. For cyclic Cayley tournaments the exact computation reaches order 19.

The unrestricted question remains unresolved in this investigation. The status check found the tournament statement listed as open. Thomassen's Theorem 1 gives counterexamples among oriented graphs. His construction leaves pairs nonadjacent, and his introduction explicitly singles out the tournament restriction. Adding the missing edges changes the cycle and reversal counts. [Open Problem Garden](https://www.openproblemgarden.org/op/adams_conjecture) · [Left to Solve, exact statement](https://lefttosolve.com/p/opg-adams-conjecture) · [Thomassen (2023)](https://doi.org/10.1016/j.jctb.2023.01.005)

## Structural results

The [edge comparison and round tournament proof](structure.md) inject newly created cycles into destroyed cycles of the same length. The [feedback vertex and partition arguments](feedback.md) locate an edge for which the injection misses a triangle. The Paley tournament of order seven shows why existence of such an edge fails in general.

## Exhaustion through nine vertices

A smallest counterexample is strongly connected. All cycles are internal to strong components, and reversing an edge inside one component leaves every intercomponent edge pointing forward in the original condensation order. A decreasing reversal in any cyclic component therefore suffices.

For a strong tournament of order at least three, put a minimum-outdegree vertex first. Its outdegree lies between one and ⌊(n−1)/2⌋ for order n, by averaging. Place its out-neighbors next, followed by its in-neighbors. Order each group along a directed Hamilton path. Such a path exists by insertion. Insert a new vertex before the first vertex it beats, or append it if it beats none. All edges incident to vertex zero and all successive edges within either group are now fixed. Enumerating all other bits covers a labeling of every strong tournament. Rejecting an orientation when another vertex has smaller outdegree preserves coverage. The reflected Gray code toggles the bit indexed by the trailing-zero count of each successive positive integer.

For an arc from v to w, count all simple paths from w to v to obtain the number of destroyed cycles. Count paths from v to w and subtract the direct edge to obtain the number created. Distinguishing the reversed edge removes cyclic rotation ambiguity. The recursion takes the direct final edge when present and otherwise or additionally branches over each possible next unused internal vertex. The maximum possible path count for one ordered pair through order nine is at most 13,700 (sum of ordered subsets of seven vertices), so signed integer arithmetic suffices.

Compile the [checker](tournament_check.cpp) and compare its output to the [saved transcript](bounded.txt). The second column counts tested encodings, including isomorphic repetitions. At order nine, all 9,124,765 tested encodings admit a strict reduction. The program prints outgoing adjacency masks and exits with failure if the test ever finds a candidate.

```sh
c++ -O3 -std=c++17 tournament_check.cpp -o check.local
./check.local > replay.local
diff -u bounded.txt replay.local
```

The [circulant calculation](circulants.md) uses a separate subset recurrence and records the extremal changes. [Lean verification](lean/README.md) documents its scope and trust assumptions.

## A failed averaging argument

Choose a directed triangle uniformly and reverse one of its three edges uniformly. This always reduces the *expected* triangle count by exactly one. Indeed, for an edge u → v the triangle-count change is outdegree(u) − outdegree(v) − 1: the old and new triangles correspond to the two opposite kinds of two-edge paths between its endpoints. Summing around any triangle cancels the degrees.

For the total count this averaging argument fails. The [nine-vertex fixture and independent cycle enumerator](triangle_drift.py) give 198 cycles and 14 triangles. Across the 42 equiprobable triangle-edge choices the sum of changes is +162, so the mean is +27/7. Reversing 1 → 4 nevertheless destroys a net 122 cycles. Run `python3 triangle_drift.py` to reproduce the [counts](triangle-drift.txt). Thus even a distribution that guarantees an expected triangle decrease can increase the expected total.

## Remaining question

A smallest counterexample would have at least ten vertices. Every vertex in it would have cyclic in- and out-neighborhoods, by the transitive-neighborhood argument and its edge-reversed dual. The missing step is to compare paths in opposite directions when every candidate edge has competing shortcuts. The seven-vertex example already requires a different comparison from the length-preserving injection. None of the finite enumerations bounds the order of a smallest counterexample.

Nazeeh Abdul-Hadi specified the research question, cycle convention and verification requirements. Codex developed the partial arguments and implementations and ran the checks.
