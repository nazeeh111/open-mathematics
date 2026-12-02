# Reversing the edge contained in the most cycles

Even when a unique arc lies on more simple directed cycles than every other arc, reversing it can preserve the total. The [direct order-17 census](peak-edge.txt) compares this maximum with the runner-up. Every cycle is rooted at its least vertex, and the [checker](peak-edge.cpp) increments the incidence of each of its arcs. Compile with `c++ -O3 -std=c++17 peak-edge.cpp -o peak-edge.local` and run the executable.

## Construction and proof

Take two disjoint copies A,B of an arc-transitive tournament Q of order q ≥ 11, and three vertices u,v,y. Set u → v and let both u,v beat A and y and lose to B. Direct the remaining interpart arcs B → A → y → B. This tournament is strong. Swapping the labels of u and v identifies it with the tournament after reversing u → v, since every other vertex has the same incidence with both.

Let h be the number of nonempty directed simple paths in Q, including singletons, and C the total number of cycles in the constructed tournament. Any excursion from the pair {u,v} back to that pair must pass through y: it leaves for A or y and must return via B, and the only way from A into B without the pair uses y. Thus a mixed cycle meeting the pair uses one increasing run of its vertices. It takes an optional A path, then y, then a nonempty B path. The count per choice of the run in {u,v} is H=(1+h)h. Exactly H cycles contain u → v. The other cycles either lie inside A or B or go from y through B and A back to y. Hence C = 2C(Q)+h²+3H ≤ 4h²+5h, since opening a cycle at its least vertex injects cycles into directed paths of Q.

Independent automorphisms act on A and B. Within a block all its arcs are equivalent. Their total incidences are at most qC, so each has at most 2C/(q−1) < H for q ≥ 11. Every interpart arc with one endpoint in A or B belongs to an orbit of at least q edges. In these orbits a cycle uses at most one arc: a mixed cycle traverses each visited block in one run. Each such arc therefore has at most C/q < H incidences. The remaining arcs u → y and v → y have h and 2h incidences, respectively. Both values are below H. This makes u → v the unique maximizer, with signed reversal change zero. The smaller directly checked example uses the seven-vertex Paley tournament for Q.

The construction still has decreasing reversals. For example, deleting y disconnects the strong tournament, so the [cut-vertex argument](cut-vertex.md) supplies one. The example rules out using the largest destroyed-cycle count alone to choose a decreasing reversal.
