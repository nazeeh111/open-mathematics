# Asynchronous exchange windows at size eight

Start from the eight perfect matchings of the XOR profile, in which round t assigns woman i XOR t to man i. Fix two endpoint matchings separated by two or three transitions. Keep the entire trajectory outside this window and substitute a sequence of arbitrary single-cycle partner exchanges inside it. A man may use any of his women from the window, in any order, subject to retaining his current partner between exchanges and never returning to a partner after leaving her. The final matching must equal the prescribed endpoint. An exchange can involve two through eight men. Intermediate rounds may be skipped, and exchanges need not be simultaneous. Window edges that a trajectory skips are appended to the end of each affected preference list in increasing partner-label order. Men rank visited partners by visit order and women rank them by reverse visit order.

Every woman ranks her final-round partner first. A man assigned any unvisited partner would prefer his final-round partner, who would also prefer him. Hence every stable assignment uses only visited edges. An unvisited pair then has both participants ranked below their assigned partners and cannot block. This proves the result for every ordering of the unvisited partners at the end of each list.

**The maximum is 268 for every one of the eleven windows.** For each of the six windows of width two, exactly one of the 100 exchange histories up to commutation attains this value. For width three, the results by starting round are

| Start | End | Histories | Maximizers |
|---:|---:|---:|---:|
| 0 | 3 | 25,921 | 1 |
| 1 | 4 | 39,945 | 2 |
| 2 | 5 | 25,921 | 1 |
| 3 | 6 | 39,945 | 2 |
| 4 | 7 | 25,921 | 1 |

The search enumerates the window's perfect matchings by filtering all 8! permutations. It joins two matchings when their relative permutation has one nontrivial cycle. During traversal, the edge mask rejects a repeat of any changed partnership. Locking a man who has reached his endpoint loses no sequence because any later departure would require a return. Two consecutive exchanges with disjoint man sets involve disjoint women as well and commute, preserving both preference tables. The code keeps the lexicographically least sequence of support masks in each commutation class. It rejects an appended mask if it can move left past a larger mask using only adjacent commutations. Indeed, any lexicographically improving reordering has a first smaller mask, movable across all intervening masks because their relative precedence with it was unconstrained. This removes no attainable preference table.

Each retained trajectory receives two independent counts. The first orders all exchanges chronologically whenever they share a man, taking the transitive closure. For a set S of men, B(S) counts order ideals of the events processed so far whose omitted events have support contained in S. Initially B(S)=1. Appending support X changes B(S) to B(S minus X) plus B(S) if X is contained in S. The first term includes the event, requiring every omitted predecessor to avoid X. The second term omits it. The [direct checker](window-blocking.hpp) materializes the complete male and female preferences of every terminal history, then enumerates one partner per man. It removes an assignment whenever a previously assigned woman is reused or either cross-pair blocks. Every full bijection surviving these tests is stable, and every stable bijection satisfies all tests. The [search](window-search.cpp) stops on any difference between the ideal count and this direct count.

The [output](window-results.txt) includes one maximizing sequence of window matchings for each pair of endpoints. Each eight-digit word gives the women assigned to men 0 through 7. Reproduce all eleven windows from this folder with

```sh
c++ -O3 -std=c++17 window-search.cpp -o window-search.local
./window-search.local > window-replay.local
diff -u window-results.txt window-replay.local
```

For a single window, pass its starting and ending rounds, for example `./window-search.local 1 4`. The computation covers the specified replacements of the canonical profile. For the unrestricted maximum at eight see [Johnson’s earlier proof and the separate replay](../prior-work.md).
