# Connected middle graphs at order eight

Among all complementary-rank Latin profiles of order eight whose first four round matchings form a connected bipartite graph, the maximum number of stable matchings is **250**. Consequently every such Latin profile with more than 250 stable matchings has two disjoint copies of the complete bipartite graph on four vertices per shore in its first half. The second half then consists precisely of the complementary two copies. This conclusion applies to the arrangement of whole rounds in a complementary-rank profile.

A degree-four bipartite graph needs at least four vertices on each shore of every component. If such a graph on eight vertices per shore is disconnected, it therefore consists of two complete four-by-four components, represented by graph 1 in the [graph list](latin-half-graphs.txt). The other 193 representatives are connected. The [restricted calculation](latin-connected.cpp) sorts their valid [pointwise bounds](latin-half-results.txt) in decreasing order. For each graph whose bound can still improve the incumbent it computes the maximum with the same [nested-set formula and undominated-vector reduction](latin-half.md). The componentwise reduction preserves attainable maxima. To obtain a schedule, the program recovers an actual ordered decomposition producing each of the two maximizing vectors. Six graph bounds exceed 250. Graph 190 attains 250, and every graph whose pointwise bound exceeds 250 was evaluated.

The [recorded rounds](latin-connected.txt) give the woman assigned to each man in order from 0 to 7. Men prefer earlier rounds and women prefer later rounds. The [independent verifier](latin-connected-verify.py) checks connectivity directly, materializes all sixteen rankings and counts stable matchings over all 40,320 bijections.

To test nearby complete strict profiles outside the complementary-rank class, the [two-list search](latin-connected-edit.cpp) fixes each of the 64 ordered choices of a man and a woman. It enumerates the man's 40,320 rankings and optimizes the woman's arbitrary ranking by the [subset recurrence](schedules/dual-edit.md). It gives equal consideration to retaining and changing each list. In the [output](latin-connected-edits.txt), the six columns give the edited man, edited woman, best possible count, best count when the man actually changes his ranking, one optimizing male order and one optimizing female order. A [separate single-list calculation](latin-connected-one.py) forbids the original order during the subset optimization and computes each participant’s genuine one-list optimum. Its [results](latin-connected-one.txt) give 236 for every man and every woman. For all 64 choices of edited participants, the joint maximum is 250 and the maximum with a genuinely changed male ranking is 236. If only the woman changes her list, the separate one-list check gives 236 as well. Thus every genuine edit in this two-list neighborhood falls to at most 236, attained by swapping man 0’s first two choices. These counts concern the displayed seed, since different maximizers of the connected subfamily can have different neighborhoods.

From the problem directory, reproduce the results with

```sh
c++ -O3 -std=c++17 latin-connected.cpp -o latin-connected.local
./latin-connected.local > latin-connected-replay.local
cmp latin-connected.txt latin-connected-replay.local
c++ -O3 -std=c++17 latin-connected-edit.cpp -o latin-connected-edit.local
./latin-connected-edit.local > latin-connected-edits-replay.local
cmp latin-connected-edits.txt latin-connected-edits-replay.local
python3 latin-connected-one.py
python3 latin-connected-verify.py
```
