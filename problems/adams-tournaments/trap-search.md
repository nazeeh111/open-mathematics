# Searching for a local minimum among prime tournaments

The search maximizes the smallest relative change over a tournament's edges. For an arc, let G and L count cycles gained and lost. Its score is (G−L)/max(1,G+L). A nonnegative minimum would certify the conjecture's failure on the given prime tournament. Normalizing by the affected cycles gives small cycle counts and large cycle counts the same score when they change in the same proportion. The minimum sign is exactly the sign required by the conjecture.

The [optimizer](trap_search.cpp) enumerates all simple paths from each starting vertex. Paths from the arc head to its tail count lost cycles. Paths from tail to head, excluding the direct arc, count gained cycles. Each cycle is cut at its distinguished changed arc and therefore contributes once. Signed 64-bit path counts suffice through order 16 since the number for fixed endpoints is bounded by the number of ordered subsets of 14 vertices. Cross multiplication in 128-bit arithmetic orders scores exactly. Floating-point arithmetic enters only the acceptance probability of a worse move.

Every accepted tournament is prime. For each vertex pair, its smallest containing module is formed by successively adjoining any outside vertex distinguishing two current members. Comparing each member to one fixed member detects every such distinguisher. A set left by this process is a module and every containing module contains it. Testing all pairs therefore recognizes all proper modules of size at least two. At the orders searched, primality implies strong connectivity. If the strong components are not all singletons, some nontrivial component would be a proper module. Otherwise the tournament is transitive and two consecutive vertices form a module.

Each seeded run starts with either a random tournament or a random circulant (with an extra randomly joined vertex at even order), retrying until it is prime. Proposals reverse one arc or all three arcs of a directed triangle. The annealing temperature drops from 0.035 to 0.035 exp(−4) within each run. The strongest visited state and the strongest starting state use the same exact objective. A repeated state is counted each time it is evaluated. These runs are a targeted finite search and give no exhaustive lower bound on the order of a counterexample.

The [subset recurrence](trap_search_gradient.hpp) evaluates all the changes jointly. Give each possible directed arc a formal weight, set to its zero-or-one indicator after differentiation, and sum the products of weights along all simple cycles. The derivative in an existing arc counts lost cycles. The derivative in the opposite arc counts gained cycles. A cycle of length at least three cannot use both orientations of a pair, so reversing one pair changes the value by the difference of these derivatives.

Fix the least cycle vertex r. A state (S,j) has visited the higher vertices in S and ended at j in S. The forward count sums directed paths reaching that state. The backward count sums completions to r through unused vertices, allowing immediate closure only if at least two higher vertices have been visited. Forward values process increasing subsets and backward values process decreasing subsets. For each internal transition j → k, whether present or absent, add the forward count at (S,j) times the backward count at (S∪{k},k) to the derivative of j → k. The entering and closing arcs use the analogous one-sided count. Each differentiated cycle has one split at its marked arc. Summing the table sizes over roots gives O(n² 2ⁿ) operations and O(n 2ⁿ) storage for all edge differences. The [search program](trap_search.cpp) selects this evaluator with `-DCYCLE_GRADIENT`; the direct endpoint recursion replays the first four orders.

An [independent checker](trap_search_verify.cpp) tests each reported tournament for primality by inspecting every proper subset. Through order 13 it lists every simple cycle rooted at its least vertex, obtains baseline edge incidences and directly recounts the cycles after each reversal. At higher orders it merges paths with equal visited set and endpoint, and uses separate counts for the original, arc-deleted and arc-reversed graphs. This gives the full change vector and the worst relative score by a second method.

Replay from this directory using a C++17 compiler supporting 128-bit integers. The [search transcript](trap-search-gradient.txt) gives the order, number of restarts and steps per restart for each invocation. The seed is 12119 plus the order.

```sh
c++ -O3 -std=c++17 -DCYCLE_GRADIENT trap_search.cpp -o trap-search.local
c++ -O3 -std=c++17 trap_search_verify.cpp -o trap-search-verify.local
./trap-search.local 10 12 500
./trap-search.local 11 12 500
./trap-search.local 12 8 240
./trap-search.local 13 4 100
./trap-search.local 14 6 120
./trap-search.local 15 4 100
./trap-search.local 16 3 60
./trap-search-verify.local < trap-search-gradient.txt | diff -u trap-search-census.txt -
```

## Trying to eliminate the remaining decreasing edges

A second run minimizes the number of decreasing edges and breaks ties by the minimum relative change. It discards any orientation with a shortcut-free edge on a triangle, since that edge is already known to decrease the total. In this mode the acceptance score is minus the number of decreasing edges plus one half the minimum relative change. The initial temperature is 0.8. Run the same executable with a fourth argument `count` and the order, restart and step settings in the [second transcript](trap-search-count.txt). The [complete census](trap-search-count-census.txt) gives every reversal difference at the four selected states.

| Order | Fewest decreasing edges among starts | Fewest found | Total edges |
| ---: | ---: | ---: | ---: |
| 10 | 30 | 21 | 45 |
| 11 | 31 | 23 | 55 |
| 12 | 35 | 24 | 66 |
| 13 | 42 | 31 | 78 |

The two searches evaluated 15,094 and 3,784 eligible proposals, respectively. All selected states retained decreasing edges. At order 12 the second objective found only 24 decreasing edges among 66. Its worst relative change was −20217/25887, whereas optimizing the minimum relative change gave −17543/48215 at that order. Thus the search's most favorable single-edge margin and the fewest violations of the counterexample condition occurred at different witnesses.

At orders 11, 13 and 15 the first objective's selected tournaments have 55, 78 and 105 decreasing edges, respectively: every edge decreases. These structured starts explain why increasing the worst relative score alone can steer search toward states with many violations. The second objective and its structural exclusions address that particular failure mode.
