# A linear size bound for a module in a counterexample

Let M be a module in a finite tournament. Partition the remaining vertices into A, which beat M, and S, which M beats. Let F be all arcs from S to A and t their bipartite matching number. If F is nonempty and

$$|M| \ge 2t-1,$$

at least one edge of F strictly reduces the total cycle count when reversed. The internal orientations of M, A and S, and the other incidences between A and S, are arbitrary.

**Proof.** For j ≥ 0 let h(j) count ordered j-tuples of vertex-disjoint nonempty directed paths in M. Singletons are allowed; h(0)=1. In fact it suffices that h(j+1)≥h(j) for every 0≤j<t.

For each arc z → a of F, count all simple paths from z to a, including the direct path. Call these augmented gains; excluding the direct path gives the actual number of created cycles. Mark each old cycle once for every F edge it uses. Summing the number of marks gives the total number of destroyed cycles over all the proposed reversals, with their multiplicities.

In an augmented gain replace each maximal run in M by a placeholder, keeping all other vertices in their order. Each M-run is entered from A and left into S. The A-run immediately before it must start after an S vertex, since an M vertex cannot enter A. The terminal A-run has the same property. If there are j placeholders, these j+1 entrances use distinct tails and heads, by simplicity, and form a matching in F. Hence j<t.

For each fixed outside word with these j placeholders there are exactly h(j) input paths. A filled run is compatible with both its neighbors by the module property. To obtain an old cycle, occupy one extra M slot after the terminal A-run and return to z. Mark the entrance edge of that terminal A-run. Each such output description gives h(j+1) marked cycles, with slots ordered by reading from z. Different input descriptions cannot share an output: start at the marked edge, traverse its A-run, remove the following entire M-run and open the cycle at the S vertex immediately following that run. This recovers the original outside word and its ordered placeholders, even if that S vertex is the marked edge's own tail. Thus the number of augmented gains is at most the total number of marks whenever the stated inequalities for h hold. Subtracting the |F| direct paths gives a sum of signed changes at most −|F|.

For completeness, $(j+1)h(j+1) \ge (|M|-j)h(j)$. Mark a vertex other than the j initial vertices of the input paths. If unused, append it as a singleton path; if used, split its path immediately before the mark. Inverting a split joins one of j consecutive path pairs, and inverting an append removes the final singleton. There are at most j+1 preimages. The linear size hypothesis makes every required factor (|M|−j)/(j+1) at least one.

**Consequence.** In a strong counterexample a nonempty proper module has both A and S nonempty, and some S → A edge exists (otherwise S cannot reach A or M). Therefore |M|≤2t−2≤2min(|A|,|S|)−2≤|T|−|M|−2. Every proper module has size at most floor((|T|−2)/2). Together with the [nontransitive-module exclusion through nine](module-bound.md), every proper module of a strong counterexample of order at most 21 would have to be transitive. The bound gives an exterior descent edge; it does not assume a decreasing internal edge of M.

At t≥3, [averaging the inverse multiplicities](module-tuple-bound.md) improves the sufficient threshold to 2t−2 and extends the transitive-module conclusion to order 22.
