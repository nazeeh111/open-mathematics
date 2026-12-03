# Finding an unknown middle-row order

Given the original MV labels, consider a fold and delete at most $k$ middle cells **from its readout only**. Number the retained middle cells by their physical order. Their permutation in rank order is a sequence of **runs** if each run traverses consecutive retained numbers forwards or backwards. Neither the omitted cells, the run boundaries, the permutation of the runs, nor their orientations are provided.

**Theorem.** One can decide whether any valid fold has such a readout with at most $r$ runs in time $n2^{O(r+k+t)}$. Here $t$ counts physical columns that center three equal consecutive directed signs on either seam, as in the [middle-chain algorithm](damaged-spine.md). All physical constraints remain in effect. One can require every run to point forward with the same bound. For $r=1$ this decides the actual increasing-subsequence threshold in a fold. [Implementation](middle_runs.py)

There is also an unrestricted decision bound $n2^{O(u+t)}$ on the MV input alone. Here $u$ counts adjacent middle pairs that some third middle cell can separate in a topological order of the directed hinge graph. Both $u$ and $t$ are computable in linear time. This gives polynomial recognition for $u+t=O(\log n)$. Both parameters can be large.

## Why a small representation exists

Start from any witnessing fold, without assuming that the directed graph forces its particular readout. In retained physical order each run occupies an interval because the runs cover the retained permutation and each has consecutive values. Cut each run wherever an omitted physical column breaks physical adjacency. The at most $r+k$ resulting pieces are called slabs. Each is a closed rank interval between its first and last retained middle cell, possibly containing omitted middle cells. Its middle order follows consecutive actual columns, in either physical direction. The slabs are disjoint and their rank order can be any permutation.

Mark the omitted columns, both sides of every switch of run in retained physical order, the $t$ triple centers, and the two grid ends. Set aside the omitted middle cells and outer cells within physical distance three of a mark. There are at most $e=k+14(k+2r+t+2)$ such cells. This count concerns their description in the stack. They remain present in every hinge test. Unmarked neighborhoods in use lie inside one physical piece with a known orientation *in this fold*. The neighboring middle hinges point along that orientation because the fold respects them.

Orient physical column coordinates locally so that the middle cells in a given slab increase in rank. In these coordinates the [gap-mate and short-run argument](short-seam-runs.md) applies verbatim: a first minus and a last plus are bracketed by neighboring middle cells. A second minus or first plus placed in an ordinary gap inside a slab must share it with its anchored neighbor. A gap on another slab cannot contain this pair, since that anchored neighbor is in the home slab. These facts also hold for the physical neighbors of a retained outer port by the margin around the marks. Thus every localized mate is within two physical columns of its middle brackets, in its own slab. A nonlocalized outer port between slabs has both longitudinal mates outside the gap on the same side of it, and at least one in a slab.

There are at most $z=2(r+k)+1$ slab and gap regions. On each longitudinal page, links between distinct regions form a noncrossing chord graph. The target region along a fixed page partitions the list of ports in any gap into contiguous parts. Refining the two partitions costs at most the sum of the two region degrees. Summing over all gaps and the two pages gives at most $8z$ parts, as in the [region counting proof](damaged-spine.md). In each joint part a common page has its mates in a single slab. For physical columns more than six apart their relative order is determined by that slab's orientation; the order of their matched ports is reversed. This works also for a decreasing target slab. Within each slab the distant localized cells follow its physical orientation. Reinsert the exceptions as singletons. The full order now has at most $9z+2e$ successive lists, each oriented either way and ordered in that direction at all physical distances greater than six. The empty retained readout is covered by treating all cells as exceptions.

Use $b=2(9z+2e)$ [bands](band_orders.py), permitting each list to choose either orientation. The key of a cell in column $j$ is (band, $\pm j$ plus offset, tie index), with offsets 0 through 6 and tie indices 0 through 20. Such keys represent the witnessing fold by the running-maximum construction. Existence of some band order alone need not certify the readout bound. The following test checks that extra requirement on the very same order.

## Counting omissions during the scan

Give each retained middle cell a slot between 1 and $r$. Slot numbers give the order of the runs in the final stack. In a physical left-to-right scan, continue the current slot or open a previously unused one with a chosen orientation; skip a cell at cost one. A closed slot cannot reopen. Keep the smallest and largest key of each occupied slot. A new retained key must exceed every upper bound in lower-numbered slots and precede every lower bound in higher-numbered slots. To extend its own slot, compare it to the appropriate extremum and update that extremum. These conditions are necessary and sufficient by induction: physically consecutive retained cells in each slot now occur monotonically and no two slots interleave in rank. Conversely, assign the actual rank slots of the runs of any qualifying witness.

Store the tag and capped physical age of each extremum. Once an endpoint is more than six columns old, its comparison with a new key in the same band depends only on band orientation. Age seven suffices thereafter. At each combined geometry and slot state retain the minimum number of omissions. Acceptance requires cost at most $k$.

The geometry contributes $2^{O(b)}$ reachable states by the retired-chord bound. In increasing slot number the band IDs of the minima and maxima form a **weakly increasing** list of length at most $2r$. There are at most $2^{O(b+r)}$ such lists by stars and bars. The choice of occupied slots and the remaining bounded offset, tie, and age data give $2^{O(r)}$ more possibilities. The current slot and direction cost a polynomial factor. Thus the slot monitor preserves the claimed single-exponential time bound, even though the chosen run permutation is unknown. A fixed finite small-width front end uses direct stack enumeration. The explicit general finite-state tables have large constants.

## An input-only bound on the number of runs

In a permutation of all $n$ middle cells the number of maximal runs is one plus the number of physical neighboring pairs that are nonconsecutive in rank among the middle cells. Indeed the path of successive rank positions and the path of successive physical columns each have $n-1$ edges, and their common edges are exactly the within-run steps. Consequently every fold has at most $u+1$ runs. Apply the geometric search with $r=u+1$ and $k=0$; the slot test can be omitted here.

For a middle hinge $x\to y$, a third middle cell $w$ can be placed strictly between its endpoints in a topological order precisely when there is neither a path $w\to x$ nor a path $y\to w$. Under those conditions adding $x\to w\to y$ preserves acyclicity: any new cycle using both edges would need an old path from $y$ back to $x$. Thus the hinge is unsplittable precisely when the numbers of inclusive middle ancestors of $x$ and inclusive middle descendants of $y$ sum to $n$. The two sets are disjoint.

Compute all these counts in linear time. Use the [three-port separator relations](damaged-spine.md) in each column. Sweep left to right. Group earlier middle sources by the three-bit mask of ports they can reach in the current column, maintaining a count per mask. Insert the current middle cell's mask. Transfer across each rightward bridge and close the reachable ports under the full relation in the next column. Every path from a processed source has a first crossing into that column and conversely these transfers compose actual paths. Count before inserting the current source to obtain the contribution from strictly earlier columns. A right-to-left sweep supplies the later sources; count the middle cell itself once. Transposing all relations and bridge directions gives descendant counts. This computes the parameter after rejecting a directed cycle.

## A sharp gap between a topological order and a folding order

On a fully labeled $3\times13m$ family, the largest forward middle subsequence over all hinge-respecting orders has length **$7m$**, whereas the largest attainable in a fold has length **$5m$**. This concerns the forward physical direction. A separate width-six example in the checker has $t=0$ and respective optima three and two. A topological optimum can substantially overestimate what is attainable even on feasible inputs.

Take $m$ copies of the existing [type-two clause frame](column-logic.md), alternating the original with its horizontal reflection and reversal of rank directions. Direct all joins forwards. In the width-13 frame the following groups partition physical middle columns. Each group, listed by increasing physical column, has strictly decreasing rank in every hinge-respecting order:

~~~text
0 | 1 | 2 3 4 | 5 7 8 | 6 9 | 10 | 11 12
~~~

Directed paths prove the comparisons. The explicit topological order in the [checker](check_middle_runs.py) attains length seven. For every valid fold, noncrossing strengthens the partition to five such groups:

~~~text
0 | 1 | 2 3 4 7 8 9 | 5 10 | 6 11 12
~~~

The additional comparisons follow by testing four same-page hinge pairs. The [Lean proof](lean/MiddleSubsequence.lean) derives the inequalities from the physical MV assignment. An increasing subsequence uses at most one element of each group. Lean verifies the length-five upper bound for every increasing list in any valid rank assignment and checks an attaining rank assignment. The exposed 000 witness attains five, using columns 0, 1, 2, 5, 6. Reflection of columns together with reversal of the rank list preserves increasing-subsequence length. Restriction gives the sum of the local upper bounds in any global order. Concatenate the local topological orders to attain $7m$. Concatenate the exposed witnesses using the frame gluing proof to attain $5m$. All instructions on this family are original MV labels.

## Reproduction and remaining question

Run `python3 check_middle_runs.py`. It checks the separator counts against independent transitive closure through width four, the constrained and unconstrained decisions on small grids against full enumeration, the slot recurrence against explicit deletions, and certificates using reversed slabs and omitted cells. It verifies the two chain partitions and the concatenated positive witnesses. A fold with a reversed interior packet of 25 middle cells at width 51 exercises a long change of physical orientation. The general geometric decomposition, runtime, and repetition theorems have written proofs.

Nazeeh Abdul-Hadi directed the investigation and specified the input model and verification requirements. OpenAI Codex developed the algorithm, arguments, and verification artifacts. Neither a logarithmic bound on these parameters for general inputs nor a hardness reduction excluding polynomial recognition has been established. [Eppstein's statement of the three-row question](https://ics.uci.edu/~eppstein/pubs/ACM-UCI-2026.pdf#page=10)
