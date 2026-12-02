# Reducing reversals in transitive substitutions

Replace every vertex of a tournament by a nonempty transitive chain. Orient all edges between two chains as in the quotient. For each quotient arc, call the arc from the **last** vertex of its source chain to the **first** vertex of its target chain its boundary representative. A chain is ordered from its source to its sink.

**Proposition.** An expanded tournament has a cycle-reducing arc if and only if it has a cycle-reducing boundary representative. For each pair of chains and at every length, the representative minimizes the signed change (new count minus old count) among individual reversals between those chains.

To see this, count paths with distinct vertices and at least one interior vertex. For an arc from u to v, the change at length ℓ equals the number of u-to-v paths of length ℓ−1 minus the number of v-to-u paths of that length. Each is completed by the distinguished edge in its corresponding orientation, which fixes cyclic rotation.

Within a chain, if u precedes v then outside these endpoints every out-neighbor of v is an out-neighbor of u and every in-neighbor of u is an in-neighbor of v. Keeping the ordered interiors therefore injects v-to-u paths into u-to-v paths. An internal reversal has nonnegative change at every length.

For paths starting in one chain and ending at a fixed exterior vertex, moving the starting vertex one place earlier weakly increases the count at each length. Exchange the labels of the two consecutive chain vertices throughout a path that starts at the later vertex. This exchange preserves all arcs except the arc between the exchanged labels. The path cannot use that arc because its head is the starting vertex, which cannot recur. The exchange is injective. In the reversed tournament the same argument shows that moving an ending vertex one place later weakly increases path counts. Thus moving the tail of a cross-chain arc later and its head earlier weakly decreases the forward-path count and weakly increases the return-path count. Iteration proves the proposition.

## A decreasing quotient arc whose change becomes positive

Take a quotient on 0 through 4 with outgoing neighbor sets

| vertex | outgoing neighbors |
| --- | --- |
| 0 | 1, 2, 4 |
| 1 | 2 |
| 2 | 3 |
| 3 | 0, 1, 4 |
| 4 | 1, 2 |

Expand vertex 0 to a transitive chain of size m, leaving the other four vertices single. The change for reversing 3 → 4 is **2ᵐ − 3**. Every indirect path from 3 to 4 ends with a chain vertex, since only 3 and the chain beat 4. Only 3 beats the chain from outside, so its interior is exactly a nonempty increasing subsequence of the chain. There are 2ᵐ − 1 choices. A path from 4 to 3 cannot enter the chain before reaching 3. The two possibilities are 4 → 2 → 3 and 4 → 1 → 2 → 3. Subtraction gives the formula. The quotient has change −1 and every expansion with m ≥ 2 has positive change at this boundary representative.

A different representative does decrease the expanded count: reversing 2 → 3 removes all cycles because 3 is the only out-neighbor of 2 and the remaining tournament after deleting 2 is acyclic (order 3, chain, 4, 1). Before the reversal there is the cycle 3 → 1 → 2 → 3. The example obstructs lifting an arbitrarily selected descent edge. Whether every expanded nontransitive quotient has some decreasing boundary representative remains open here.

The following command directly checks the example for m = 1 and m = 3 using the independent cycle enumerator in this directory.

```sh
python3 - <<'PY'
from triangle_drift import cycle_counts
for rows in ([22,4,8,19,6], [118,4,8,115,6,86,22]):
    before = sum(cycle_counts(rows))
    after_rows = list(rows)
    after_rows[3] ^= 1 << 4
    after_rows[4] ^= 1 << 3
    after = sum(cycle_counts(after_rows))
    print(before, after, after-before)
PY
```

The output rows are `7 6 -1` and `31 36 5`.

## A sufficiently large single chain always yields descent

**Theorem.** Fix a tournament Q and a vertex x on a directed triangle. Replace x by a transitive chain of size m, leaving all other vertices single. There is a single boundary representative, selected from Q independently of m, whose reversal strictly decreases the expanded total for all sufficiently large m.

Let O and I be the out-neighbors and in-neighbors of x. Form the bipartite graph on O and I whose edges are the arcs a → b with a in O and b in I. Its maximum matching size t is positive by the triangle hypothesis. By König's bipartite matching theorem there is a vertex cover of size t. Every maximum matching saturates every vertex of this cover, since its t disjoint edges all need covering. Select a vertex v of the cover. By reversing the entire tournament, if necessary, take v in O. Global reversal preserves all cycle and reversal counts and interchanges the bipartite sides.

Let z be the last vertex of the chain, let M = m − 1, and call the other M vertices the residual chain. Consider the arc z → v. For each indirect path from z to v, compress each nonempty run of residual-chain vertices to one marker. To enter the first such run, the path must first go from z to O, then pass from O to I. Between successive runs it must likewise leave the chain for O and reach I. These disjoint exterior segments each contain an O-to-I arc. They all avoid v, the final vertex. Thus their chosen arcs form a matching avoiding v, and the number k of runs is at most t − 1.

For a fixed compressed path with k runs there are at most (k+1)ᴹ expansions. Assign each residual vertex either to one of the k runs or to the unused set. Its order within a run is then forced. The number of possible compressed paths has a bound C depending only on Q. For example, if Q has n vertices, sum the numbers of ordered lists of j distinct vertices among n−2, multiplied by 2 to the power j+1 for the choices of gaps carrying a marker, over j from 0 through n−2. Hence at most C tᴹ cycles are created.

Choose a maximum matching (a₁,b₁), …, (aₜ,bₜ) with a₁ = v. For every assignment of residual-chain vertices to the unused set or one of t **nonempty** runs, construct the path from v to z given by

    a₁, b₁, run₁, a₂, b₂, run₂, …, aₜ, bₜ, runₜ, z.

Each displayed transition follows an arc. Each run uses its assigned vertices in increasing order, and its final vertex precedes z. Distinct assignments give distinct paths. There are at least (t+1)ᴹ − t·tᴹ such assignments by excluding those missing a run. These paths count destroyed cycles, so the signed change is at most (C+t)tᴹ − (t+1)ᴹ. This is negative whenever (1+1/t)ᴹ > C+t. For v in I the dual proof selects the arc from v to the first chain vertex. The bound holds for one varying chain with all exterior data fixed.

## An arbitrarily oriented large module

**Theorem.** Fix an exterior tournament, including the orientation of each exterior vertex relative to a distinguished module. Suppose a directed triangle uses one module vertex and two exterior vertices. Then one fixed edge *outside* the module strictly decreases the total cycle count after reversal, for every sufficiently large module and every tournament orientation inside it.

Use the same bipartite graph from O to I, with O beaten by every module vertex and I beating every module vertex. Fix an edge a → b of a maximum matching of size t ≥ 1. Let M be the module size. For 0 ≤ k ≤ M write Fₖ for the number of ordered k-tuples of nonempty, mutually vertex-disjoint directed paths in the module, allowing singletons. Thus F₀ = 1.

An indirect a-to-b path with k nonempty module runs can use at most t−1 such runs. If k ≥ 1, the exterior segment before the first run begins at a in O and reaches I. Between consecutive runs the path exits into O and reenters from I. The exterior segment following the last run begins in O and ends at b in I. These k+1 vertex-disjoint segments exhibit k+1 disjoint O-to-I edges. The bound for k = 0 follows from t ≥ 1. After recording the ordered exterior vertices and which gaps contain module runs, a path of that shape permits exactly Fₖ fillings whenever its exterior edges and transitions are admissible. Thus the number of gained cycles is bounded by C max(F₀,…,Fₜ₋₁), where for n−1 exterior vertices we can take

    C = sum over 0 ≤ j ≤ n−3 of (n−3)ⱼ · 2^(j+1),

with (s)ⱼ counting ordered lists of j distinct elements from s. The endpoints a and b account for the difference from the preceding bound.

In the reverse direction b beats every module vertex and every module vertex beats a. Order the other t−1 matching edges arbitrarily. Start at b, use one module run before each of these edges, and use one final run before arriving at a. This single exterior pattern contributes Fₜ destroyed cycles.

For k < M one has

    (M−k) Fₖ ≤ (k+1) Fₖ₊₁.

Indeed, a tuple occupying h vertices permits h−k splits at arcs inside its paths and M−h choices of an unused vertex to append as a singleton path. For a split, keep the two pieces adjacent in the tuple. Each resulting tuple has at most k possible preimages obtained by joining two successive paths and at most one obtained by removing the final singleton. This also proves the k = 0 case. When M−t+1 > C t, these inequalities show Fₜ > C max(F₀,…,Fₜ₋₁). The claimed strict descent follows. This argument gives a computable size threshold independently of the module's internal orientations.

In a strongly connected tournament every proper module whose contraction lies on a directed triangle fits the hypotheses. In particular, in a strongly connected counterexample, every proper module with s exterior vertices must satisfy the necessary size bound M ≤ C t + t − 1 above. To check applicability, contraction preserves strong connectivity since directed paths project to walks. Every vertex of a nontrivial strong tournament belongs to a triangle: its out-neighbors and in-neighbors are nonempty, and absence of an edge from the former to the latter would prevent the former from reaching it.
