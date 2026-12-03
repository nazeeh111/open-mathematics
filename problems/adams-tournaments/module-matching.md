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

## High cycle lengths and arbitrary upper tails

Let the tournament be strong of order $n$ and let $M$ be a nonempty proper module with $F$ nonempty (so $t\ge1$). Put $m=|M|$ and retain the matching number $t$ and the set $F$ above. For each length $L$ let $G_L,D_L$ be the gained and destroyed cycle counts summed over the individual reversals in $F$, counting one mark for each tested reversal. The following conclusions concern the **same set of reversals** at every indicated length.

* Put $s_0=m-(n-L)$. If $s_0>2(t-1)$ and $3\le L\le n$, then $D_L>0$ and $(s_0-t+1)G_L\le(t-1)D_L$. In particular the mean change is strictly negative separately at every one of these lengths. Already $m=2t-1$ suffices for Hamilton cycles.
* If $m\ge2t$, every upper tail has strictly negative mean change. More precisely, for $3\le h\le n$,
$$ (m-t+1)\sum_{L\ge h}G_L\ \le\ t\sum_{L\ge h}D_L.$$
Thus every nonzero nonnegative weighting nondecreasing in length has some strictly decreasing single reversal in $F$. The edge may depend on the weighting.

For the first conclusion use the outside word and $j<t$ ordered module paths of the original proof. For a gain at length $L$ these paths use $s\ge s_0$ module vertices, so $j\ge1$. There are $s-j$ ways to split one of the ordered paths immediately before a noninitial vertex, placing the two resulting paths consecutively in the tuple. There are at most $j$ possible inverse joins. The output tuple occupies the $j+1$ slots in the marked loss from the original proof. Although the positions of the paths among the slots can change, module incidence makes all placements valid. The outside word is recovered from the mark, and the number of occupied vertices and the cycle length are preserved. In each word group this bounds the gain-to-loss ratio by $j/(s_0-j)\le(t-1)/(s_0-t+1)$. When $t=1$ there are no eligible gains at these lengths.

For positivity, take a Hamilton cycle. It has $k\ge1$ module runs since the module is proper. The $A$-run before each such run begins with an arc of $F$, and these arcs form a matching, so $k\le t$. Remove vertices from the ends of the module runs, keeping each nonempty. The module's uniform exterior incidence preserves each join, including the marked edges of $F$. Every deficit from zero to $m-k$ is possible. The hypothesis $s_0>2(t-1)$ ensures $m-s_0\le m-k$, giving a marked loss at length $L$.

For the tail inequality, use the original split-or-append operation with all $m-j$ possible marks. Splitting preserves length and appending an unused singleton increases it by one. Thus restricting the input to an upper tail keeps every output in the same tail. A given output has at most $j+1$ preimages, including inputs of either length. Grouping by the recoverable outside word bounds the gain-to-loss ratio by $(j+1)/(m-j)\le t/(m-t+1)$. The Hamilton cycle supplies a marked loss in every tail. Summing the strict tail inequalities against the successive increments of the chosen weights proves the weighted assertion.

Run `python3 module-tails.py`. The [checker](module-tails.py) directly recounts cycles with each tested arc removed, restored and reversed, checking the ratios as integer inequalities on [196 strongly connected fixtures](module-tails.txt).

### Extending the sharper short-path threshold to weighted counts

Put $c=\sqrt8-1$. The strict mean inequalities themselves hold under the smaller thresholds **$m\ge ct$ for every upper tail**, and **$m-(n-L)\ge ct$ for a separate length $L$**. These statements use the strict sign and do not assert the preceding explicit ratios at the smaller thresholds.

Here is why the [short-path multiplicity estimate](module-short-paths.md) survives both restrictions. Fix an outside word, put $k=j+1$, and consider its module tuples. For the tail comparison restrict both tuple counts to those using at least $h$ vertices, where the outside word determines $h$. Marking a noninitial vertex or an unused vertex of a $(k-1)$-tuple still produces an eligible $k$-tuple. Some inverse operations at the cutoff may cease to qualify, which only lowers their multiplicity. The estimate for an unordered output collection, averaged over its orderings, is still bounded above by $k-1+(l-D)/k$, where $l$ counts singleton paths and $D$ counts failed directed joins between distinct paths. The conditioning in the short-path proof fixes the longer paths and the union of vertices in short paths. It therefore fixes the number of occupied vertices and never changes eligibility for the tail. Its bound on the mean inverse multiplicity remains strictly below $m-k+1$ for $m\ge ck$. This proves strict growth of the eligible tuple count whenever there are eligible input tuples. For $m\ge2k$ the elementary inverse bound $k<m-k+1$ already suffices, including the small values $k\le3$ allowed by the threshold.

For an exact length, also fix the set of $s$ occupied module vertices. There are now $s-k+1$ marks per input, all of which split paths, and the mean inverse multiplicity per output ordering is $k-1-D/k$, since deleting a singleton changes the support. This is at most the expression in the short-path proof with $s$ in place of $m$. Its conditional estimates apply on this fixed support for exactly the same reason. Hence there are strictly more output tuples whenever there is an input and $s\ge ck$. For $k=1$ the only zero-tuple occupies no vertices, so there is no input on a nonempty fixed support.

Sum over words (and, for the individual length, supports). Every eligible input group with gains has a strict surplus of losses. If there are no gains, positivity of losses suffices. The Hamilton trimming argument supplies it, since $s_0\ge ct\ge t$ in the exact-length case. The Hamilton cycle itself supplies it for tails.

A separate Codex reviewer checked the split multiplicities, fixed-support conditioning, tail cutoff and Hamilton-cycle trimming.
