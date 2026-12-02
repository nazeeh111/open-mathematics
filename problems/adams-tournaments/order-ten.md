# Exhaustion at order ten

Every nontransitive tournament on ten vertices has an arc whose reversal strictly decreases the total number of simple directed cycles, counted up to rotation. In fact the completed search found a decreasing incident reversal at every positive minimum-outdegree vertex, even in extensions that are not strongly connected. Every one of the 15,581,512 retained extensions passed the incident test. Thus any tournament counterexample has at least eleven vertices.

It suffices to check strongly connected tournaments. Otherwise every cycle lies in a strong component of order at most nine. A cyclic component admits a decreasing reversal by the [smaller-order exhaustion](potential-order.md). Intercomponent arcs continue to point forward in the original condensation after that reversal, so all cycles outside the chosen component have the same contribution.

In a strongly connected tournament of order ten, choose a vertex x of minimum outdegree. Its degree d lies between one and four, since the mean outdegree is 4.5. Deleting x gives some nine-vertex base R. The [checker](order-ten.cpp) uses the same [canonical adjacency word](tournament_canonical.hpp) as the smaller-order exhaustion and constructs one representative of every nine-vertex tournament. It enumerates every nonempty subset X of R of size at most four as the out-neighbors of x. Every i in R has extended outdegree equal to its base outdegree plus the indicator that i lies outside X. Discarding extensions with any extended degree below d preserves the chosen labeling of every strongly connected ten-vertex tournament. A retained extension need not be unique up to isomorphism.

## Incident reversals

For a base the depth-first enumeration computes the simple directed path counts Pᵢⱼ with zero diagonal. Let rᵢ be the sum of row i. The [pivot identity](pivot-cut.md) gives the number f(X) of cycles containing x. If i is in X and U is X with i removed, then

$$f(X)=f(U)+r_i-\sum_{j\in U}(P_{ij}+P_{ji}).$$

Indeed, adding i to the outgoing side of the cut adds its row to targets outside X, and removes each old contribution from U to i. Computing the table by this recurrence gives all 512 cut values. An incident reversal toggling i decreases the total precisely when its new entry is smaller than f(X).

## Surviving extensions

For an extension passing all incident tests, the program checks forward and backward reachability from x. In a strong extension it checks all remaining arcs until it finds a strict reduction. For the arc u → v it counts all paths from u to v and from v to u by recursion on unused internal vertices; closing a path with the distinguished arc fixes cyclic rotation. The numbers of created and destroyed cycles are therefore Pᵤᵥ−1 and Pᵥᵤ respectively. A candidate surviving all tests is printed by outgoing adjacency masks and triggers a nonzero exit. The endpoint counts fit signed integers since they are bounded by the number of ordered subsets of eight vertices. The base cut values fit as well by bounding each of the at most 20 crossing terms by the number of ordered subsets of seven vertices.

The [full transcript](order-ten.txt) reports counts of the retained minimum-degree extensions and distinguishes the three exit cases. Run from the problem directory.

```sh
c++ -O3 -std=c++17 order-ten.cpp -o order-ten.local
./order-ten.local > order-ten-replay.local
diff -u order-ten.txt order-ten-replay.local
```
