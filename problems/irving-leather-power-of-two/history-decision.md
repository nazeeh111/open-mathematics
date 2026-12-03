# An unrestricted finite threshold decision

For a fixed order n and positive threshold K, the [SMT-LIB generator](history-decision.py) produces a satisfiable formula exactly when some complete strict profile has at least K stable matchings. This applies to all profiles at the specified order. Solver timeouts leave the decision open.

## Histories and counting

Relabel the initial matching to the identity. A history is a sequence of permutations. Each participant may keep a partner for successive steps and may never return to one after leaving. A nonempty step changes at least two men. There are at most floor(n(n−1)/2) such steps because each changed man consumes a previously unused pair. Pad the sequence at the end with identical rows. A maximal chain of any profile gives such a history of single cycles, visiting all its stable pairs. Normalizing the history ranks encountered partners forward for men and backward for women and puts unencountered partners last. This preserves every original stable matching. The normalized count for single cycles equals the number of ideals of events ordered by successive occurrences of a shared man. [Ghorbani and Mnich, Propositions 2.5 and 3.5](https://arxiv.org/html/2611.06494v1)

The formula also allows several disjoint cycles to move as a single event. Its ideal count still gives a lower bound for an actual profile. In fact any ideal can be moved to the start of the history by interchanging consecutive independent events. An adjacent interchange of disjoint male supports operates on disjoint current partners and preserves everyone's partner order. The matching after the ideal is stable with the normalized lists: any previously visited woman preferred by a man has already moved on to a partner she prefers. Unvisited pairs rank below the assigned pairs. Different ideals give different matchings because their restrictions to each man's events are prefixes and that man's successive partners are distinct. This proves soundness of satisfiability. Completeness follows by choosing a maximal chain of single rotations. Relabeling a single initial cycle gives the first-step symmetry used by the formula.

Let B(S) count upward-closed sets of events whose moved men all belong to S. Initially B(S)=1. Appending a nonempty event on T gives

    B_new(S) = B_old(S minus T) + 1[T contained in S] B_old(S).

An upward set omitting the last event must avoid earlier events touching T. Any earlier upward set can include the last event if its support is permitted. Thus B(full) counts all upward sets and, by complementation, all ideals. Empty padding leaves the array unchanged. All entries may be capped at K throughout because all updates are nonnegative additions. Bit-vector subtraction in the overflow guard is from K down to a value already bounded by K.

## Two conditions for an extremal history

With `--extremal` the decision may select a normalized market attaining the global maximum. Two additional restrictions hold for such a market.

1. At either endpoint, identify each woman by her current partner. Direct an edge from i to j if man i never visited j's woman. This directed graph is acyclic. Otherwise prepend or append the cycle to the history (use the inverse step to prepend it). Its new pairs have never been visited. The new normalized market preserves at least as many matchings as before, through ideals excluding the last appended event or including the first prepended event. It also realizes the new endpoint containing an unused pair, strictly increasing the count. The formula expresses acyclicity by a topological rank at each endpoint.
2. For every single rotation on men C, **every pair in C times their current women has been visited**. Label the participating men cyclically so each receives the next man's partner. If man 0 never visited woman j of that cycle, j is neither 0 nor 1. Replace the single cycle by two cycles, first (0,j,j+1,…,last), then (0,1,…,j−1). The intermediate assignment contains the new pair (0,j); other men only change to their intended partners, and the second cycle restores the original exit assignment. This gives a no-return history. Each old ideal lifts by selecting both replacement events or neither. Their supports are contained in the old support, so no required predecessor of a selected event is lost, and the lifted assignments reproduce the old matchings. The intermediate matching is additional. This contradicts maximality. The solver may therefore impose the full rectangle condition at every event since a maximizing profile has a representative consisting of single rotations.

Endpoint and rectangle constraints restrict the search to possible maximizers. A positive threshold has a witness exactly when the maximum meets the threshold, so the strengthened decision is equivalent. These arguments alone do not bound that maximum by a_k.

## Replay

Supply the path to a Z3 executable. Omitting `--z3` writes the entire self-contained QF_BV problem to standard output. A satisfiable run independently reconstructs complete strict rankings, enumerates every bijection, and checks for blocking pairs. With `--certificate FILE` it writes the rankings and all distinct stable matchings as JSON.

```sh
python3 history-decision.py 4 10 --z3 z3
python3 history-decision.py 4 11 --z3 z3
python3 history-decision.py 8 268 --xor-control --z3 z3
python3 history-decision.py 8 269 --z3 z3 --seconds 90
python3 history-decision.py 8 269 --z3 z3 --seconds 90 --extremal
```

Z3 4.15.5 found ten stable matchings at order four and returned unsatisfiable for eleven. The pinned XOR control at order eight returned satisfiable and direct enumeration of all 40,320 bijections confirmed 268. The size-four replay also has an [independent exhaustive proof](size-four.md).

Both unrestricted order-eight searches for 269, with and without the extremal constraints, returned `unknown` with reason `timeout` at 90 seconds on the reported run. They supplied neither a witness nor an unsatisfiability certificate.

The optional `--ordered-events` constraint selects the lexicographically least ordering of support masks among commuting events. A later support that could move ahead of an earlier larger one must encounter an intersecting support in between or at that earlier event. Applying these comparisons cannot remove every representative: reorder a single-rotation maximal chain by sorting its independent events. The canonical first cycle uses the lowest labels, hence any nonempty disjoint support has larger numerical mask and cannot replace it in first position. The combined XOR, extremal and ordering control again gives exactly 268 by direct enumeration.

With both extremal and event-order constraints the 120-second search for 269 also returned `unknown` with reason `timeout`.

A normalized history exceeding 268 has a four-swap antichain by the [width-three calculation](sparse-width3.md). Such an antichain can be consecutive in a linear extension. Reverse the history if necessary so that at most twelve events precede it, and label its pairs (0,1), (2,3), (4,5), (6,7). The `--four-cut` option implements this reduction. The initial run required at least 44 partner changes. The [first-rotation refinement](refined-four.md) raises the required number to 51 on the rounded cost grid and 52 using the exact costs, since 59 stable pairs allow at most 268 stable matchings. In the pinned XOR control the reconstructed rankings yielded exactly 268 stable matchings among all 40,320 bijections. The size-eight searches at threshold 269 timed out at 120 seconds both before and after imposing the 51-change condition. With 52 changes required the solver again returned unknown at 90 seconds.

The additional `--split-costs` option implies `--four-cut` and reads the [aligned table of possible most-balanced cuts](aligned-tail-splits.json). Choose the smaller cost first by reversing the history if needed. At most 24 changed partnerships occur on that side, so at most twelve rotations precede the cut. The solver equates the prefix and total costs at the selected cut to one of the tabulated pairs with a sufficient upper bound. The exchange of four middle swaps costs eight. This reduction applies at thresholds above 268. As a positive control the pinned XOR instance satisfies the retained cut restrictions and direct enumeration once again returns exactly 268 matchings. The extremal threshold-269 run with all 35 cost pairs returned unknown at 90 seconds.

The `--second-cut` option requires a second four-swap antichain distinct from the marked block. Give each event a phase (before, on, or after this cut) that is nondecreasing along every participating man's chain. Require each man to occur on precisely one marked event, every marked event to swap two men, and a marked event outside the original block. The marked events form an antichain: any chain connecting two would have only marked events between them, whereas consecutive shared-man comparisons between marks are impossible. Conversely a full antichain supplies these phases by its strict head and tail. The [single-cut bound](unique-cut.md) justifies imposing the restriction above 268. The pinned XOR control satisfied the additional constraints and directly yielded 268 matchings. The threshold-269 search with extremality, the earlier 35 split-cost pairs and the second cut timed out at 120 seconds.

With the 34 aligned cost pairs, the pinned two-cut XOR control also gave 268 by direct enumeration. The unrestricted extremal run at 269 returned unknown at 120 seconds.

The [paired side calculation](paired-survivor.md) raises the necessary change count to 55 and leaves 19 of the cost splits at threshold 269.

The [four-coefficient side enumeration](four-side-exact.md) now requires all 56 changes for an excess and leaves eleven most-balanced cost pairs.
