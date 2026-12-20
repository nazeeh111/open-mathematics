# What Lean verifies

Use Lean 4.36.0 and its bundled library. From the directory containing `checks/` and `lean/` (in the source bundle, `anc/removal/`), run

```sh
sh lean/verify.sh
```

The script makes a new build directory, treats warnings as errors and runs `leanchecker` on each of twelve modules. It reads [Linear.lean](../../lean/Linear.lean) and [Cycles.lean](../../lean/Cycles.lean) from the earlier quartic development. The source archive includes these two files in `anc/lean/`. The audit lists in [RCheck.lean](RCheck.lean) and [PCheck.lean](PCheck.lean) print dependencies for 32 named claims.

To check their exports independently, use `leanexport` and `nanoda_bin` from a compatible distribution on the command path. Use the output directory printed by the first script.

```sh
python3 -B lean/recheck.py /path/to/that/directory
```

[recheck.py](recheck.py) exports only the selected roots with their dependencies, requires Nanoda to print each requested name and permits only `propext`, `Classical.choice` and `Quot.sound`. No project declaration is admitted or postulated.

## Cuts and flows

The vertex type in these arguments is arbitrary. Edges are a finite list of ordered pairs. Repeated entries represent different copies. The cut of a Boolean shore counts entries with ends on opposite sides.

* [Flow.lean](Flow.lean) models net flow by cut identities on a list of oriented edges. `restore` and `reroute` use two circulation equations to restore net flow and bound the capacity after exchanging edge lists. `tightOrReturn` gives a tight separating cut at a used edge or a directed return route between its end classes. Its input includes a component map constant on unused edges. `allTight` handles the acyclic case.
* [Transfer.lean](Transfer.lean) treats the change of protected class. The lists in `Move` represent the edges remaining after both deletions, the restored cycle and the newly deleted cycle. The inputs include the connectivity inequality on the protected region, the boundary budget for direct edges and two original cut bounds. `transfer` charges a separating cut to a possible lost vertex. `uniqueLoss` proves that all such charges select the same vertex.
* [Reconnect.lean](Reconnect.lean) proves the cut difference identity, consistency of the endpoints for shared cuts of size four and the existence of a reconnection of two edges preserving every cut bound of four. The graph for `someReconnection` has all cuts even and every proper cut of size at least four.
* [Marks.lean](Marks.lean) uses the internal edge list of the shore remaining after removing a parallel pair and its ends. It treats the two pairs of exposed ends as given. `nested` proves inclusion in one direction for any two of the indicated small shores. In `bothSides` each marked edge is represented by its ends. Given marks inside both shores of each cut and the two cuts forced by the separate replacements, it locates a mark from each specified class on the required side at every such cut.

These proofs work directly with the stated cut and circulation hypotheses. The extraction of complementary paths from an unused component, path decomposition of a flow, choice and lifting of cycles, and application to the full graph are paper arguments.

## The two obstructions

[PairBase.lean](PairBase.lean) specifies the ten-vertex signed multigraph. The two pentagons use edge tags 0 and 1, and the column pairs use tags 2 and 3. `graph` certifies slot injectivity and incidence at precisely two distinct vertices for each edge label. `evenTotal` checks the six unit weights. A cycle is a nonempty edge set connected under edge adjacency with degrees zero or two. `noDouble` shows that any such balanced cycle uses at most one edge of each column pair.

[PairParity.lean](PairParity.lean) proves a statement for **every** partition in the inductive type `CyclePartition`, which allows empty, single and disjoint joins with no bound on the number of cycles. At each vertex the number of column incidences is at most the number on the pentagons. Equality everywhere forces even parity on the first pentagon. At the full edge set equality holds and this parity is odd. The theorem `Removal.Pairs.noPartition` rules out the partition. [PairCuts.lean](PairCuts.lean) proves the cut bound on the actual endpoint list. Triangle-freeness is checked separately by hand and in Python.

[Projection.lean](Projection.lean) proves `Removal.Project.noCover` for lists of any size. Each row records horizontal edge use on the two pentagons and arbitrary internal edge counts for the five columns. Each horizontal edge is used once, each column has odd total, a cycle crosses a cut evenly, and any cycle using an odd number of edges in a column traverses its two different attachment vertices. The last implication in the graph follows from even length and simplicity. The proof deduces that all rows alternate where they visit a column, then contradicts parity on the first pentagon. This checks the projection step of the infinite family. The construction, its cuts, reduction to these rows, and the displayed positive partition are established in the manuscript.
