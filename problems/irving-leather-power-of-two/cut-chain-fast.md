# Fresh-edge cut-chain implementation

The [optimized search](cut-chain-fast.cpp) preserves the choices, order and cap convention of the [cut-chain search](rank-ten.cpp). It keeps the same cut bounds and optional cover and actual-rank tests. At rank nine the plain search reproduces the [6,351,255-prefix output](cut-chain-nine.txt), including all 602,204 scored histories, histogram and witness. The cover-plus-exact search reproduces the [3,203,221-prefix output](rank-nine-exact.txt), exact maximum 230, and all 219,179 scored histories.

## Generating fresh moves

Each byte of a 64-bit word contains one man's available partners, indexed by their current owners. Bit (i,j) is set precisely when man i has never visited the current partner of man j. Rotating partners permutes the corresponding columns and then clears the diagonal. The fixed partner table and individual visited sets are retained for direct readback.

A recursive walk follows fresh directed arcs from the least participant on a cycle, visiting each other label at most once. A closing arc emits the corresponding cycle. A trie translates the sequence of men to the move's index in the original enumeration. Sorting these indices restores the order used by the reference search, including for truncated runs. Fresh pairings use only mutually fresh arcs and cover the smallest unpaired man first.

All internal moves before a new pending cut take place among the changed men and the women they currently hold. Every changed man and every one of these women must still make a fresh terminal exchange. If an affected row or column has no available edge, the entire internal continuation is impossible. A participant with only one remaining partner in this group cannot make an internal move: doing so uses up the partner required for the terminal exchange. Thus an internal cycle may use only vertices whose man and currently held woman each have two or more available partners. This excludes dead internal walks without changing which cut prefixes are entered.

Prefix ideal vectors are cached through the longest common support prefix of consecutive evaluations. The [packed EXCESS test](cut-chain-fast-room.hpp) performs the same reachability calculation as the [reference](cut-chain-room.hpp). It swaps the columns for all four pending pairs, clears the diagonal, computes transitive closure one intermediate vertex at a time, then intersects fresh arcs with reverse reachability to count arcs internal to strongly connected components.

The [local differential test](cut-chain-fast-test.cpp) exhausts all 4,096 directed freshness graphs on four labels and samples 2,048 reproducible eight-person graphs with arbitrary partner permutations. It independently checks the legal cycle and pairing lists **including their order**, compares the updated packed graph to full reconstruction, tests depletion of a row or column after each reserved-partner conflict, and compares both reachability calculations. [Control result](cut-chain-fast-local.txt)

## Optional side-cap test

With `CUT_CHAIN_SIDE_CAP`, the [gate](cut-chain-fast-side.hpp) reads `side-cap.txt`, or the path supplied by `CUT_CHAIN_SIDE_TABLE`. Each nonempty row has six labeled coefficients followed by 49 integer bounds at budgets 0 through 48. A missing key or negative bound leaves the existing search in force. The gate is intended for a search for counts exceeding 268.

At the current cut, order its four pending pair supports as in the existing sorted pending array. For each of the 16 subsets T of these units take the union M(T) of their men. The cached prefix counter B(M(T)) counts original prefix ideals whose omitted supports lie within M(T). Complementing the event set gives exactly the supported ideals of the reversed prefix. Write these sixteen values as H(T). The key is H({i,j})−1 in order 01, 02, 03, 12, 13, 23. The known contribution is the sum of all H(T). If the head has participation cost h, the remaining side can spend at most 48−h. The gate skips the subtree only if its known contribution plus the matched table cap at budget 48−h is at most 268. This is a threshold-specific pruning step; a histogram produced with it cannot establish an exact maximum below the threshold.

The [side-input audit](cut-chain-fast-side-test.cpp) checks all 822 full cuts from the 38 archived high-count Latin profiles. It directly enumerates the prefix ideals as subsets of events, independently tests each omitted union against each unit subset, and checks the six labels, known contribution, and head cost. Synthetic rows test the equality cutoff, one above the cutoff, and the fallback on a missing key. With the supplied table all 822 keys were found, the smallest bound minus the profile's directly verified stable count was zero, and 326 attained equality. A neutral table with the same keys and uniformly large positive bounds reproduced the ordinary rank-eight 100,000-node output exactly. [Synthetic audit](cut-chain-fast-side-input.txt) · [Real-table audit](cut-chain-fast-side-real.txt) · [Neutral pilot counts](cut-chain-fast-neutral-check.txt)

From the problem directory, reproduce the independent checks and full reference comparisons with

```sh
c++ -O3 -std=c++17 cut-chain-fast-test.cpp -o cut-chain-fast-test.local
./cut-chain-fast-test.local
c++ -O3 -std=c++17 cut-chain-fast-side-test.cpp -o cut-chain-fast-side-test.local
./cut-chain-fast-side-test.local
./cut-chain-fast-side-test.local real
c++ -O3 -std=c++17 -DCUT_CHAIN_RANK=9 cut-chain-fast.cpp -o cut-chain-fast-nine.local
./cut-chain-fast-nine.local 20000000 | diff - cut-chain-nine.txt
c++ -O3 -std=c++17 -DCUT_CHAIN_RANK=9 -DCUT_CHAIN_COVERS -DCUT_CHAIN_EXACT cut-chain-fast.cpp -o cut-chain-fast-nine-exact.local
./cut-chain-fast-nine-exact.local 20000000 | diff - rank-nine-exact.txt
c++ -O3 -std=c++17 -DCUT_CHAIN_RANK=7 -DCUT_CHAIN_COVERS -DCUT_CHAIN_EXCESS cut-chain-fast.cpp -o cut-chain-fast-seven.local
./cut-chain-fast-seven.local 3000000 | diff - excess-seven-pilot.txt
c++ -O3 -std=c++17 -DCUT_CHAIN_RANK=7 -DCUT_CHAIN_COVERS -DCUT_CHAIN_EXCESS -DCUT_CHAIN_SIDE_CAP cut-chain-fast.cpp -o cut-chain-fast-seven-side.local
./cut-chain-fast-seven-side.local 3000000 | diff - cut-chain-fast-seven-side.txt
```

## Bounded performance measurements

On this host using Apple clang 21.0.0, C++17 and `-O3`, the identical 500,000-node rank-seven COVERS+EXCESS prefix used 88.78 user CPU seconds with the [original implementation](rank-ten.cpp) and 1.81 with the fresh-graph implementation. Both scored 21,788 histories and recorded the same maximum of 172 in that traversal prefix. The 100,000-node rank-eight comparison used 2.18 and 0.17 user CPU seconds respectively and reproduced the same intermediate output. CPU time is reported because wall time included other running jobs. Neither interval closed its rank case.

With the real side-cap table, the rank-seven three-million-node pilot queried 1,033 cuts and pruned 1,028. The rank-eight 500,000-node pilot queried 35 and pruned 30. All queried keys were present. These counts concern surviving cuts only: the earlier EXCESS and participation-room conditions run first. The table changes which subtrees are visited, so its capped node indices cannot be interpreted as a fixed fraction of the original traversal. [Rank-seven pilot](cut-chain-fast-seven-side.txt) · [Rank-eight pilot](cut-chain-fast-eight-side.txt)

## Optional internal feasibility checks

`CUT_CHAIN_FAST_INTERNAL_ROOM` enables a separate [pre-pairing test](cut-chain-fast-inner.hpp). Immediately after executing the old changed marks, let q be the number of *further* advances needed after the fresh cut under construction. Every man must reserve one fresh partner for his final marked exchange. If the sum over men of the smaller of q and his remaining unreserved partners is below 4q, no continuation can succeed. Further internal events can only decrease that capacity.

There must also be a perfect matching of the changed men to the women currently held by them, using still-fresh edges: the assignment immediately after their eventual terminal cut is one such matching. Intermediate exchanges merely permute these women and delete newly visited edges. An augmenting-path check tests this necessary condition directly. The local differential test additionally compares this perfect-matching decision with brute-force permutations.

This option can discard an interval *before* the reference solver calls `advance` for a child that immediately fails its room check. Full outcomes remain comparable. A cap on the old prefix counter can stop at a different place. For a like-for-like capped comparison, `CUT_CHAIN_FAST_LIVE_BUDGET` moves the counter below the existing room and reachability checks and before the optional side-table gate. Use the same live-budget switch on both sides of such a comparison, at ranks seven or eight.

The complete rank-nine cover-plus-exact control with this option still scores 219,179 histories, gives the same histogram and retains exact maximum 230 with the same witness. Visited prefixes fall from 3,203,221 to 3,163,155. User CPU time was 10.32 seconds without the extra checks and 10.84 with them. On the rank-seven 300-live-cut prefix both configurations queried 300 keys and pruned 295; they used 4.95 and 5.05 user CPU seconds respectively. These results leave the stricter checks default-off. The room-only subvariant uses `CUT_CHAIN_FAST_INTERNAL_ROOM` together with `CUT_CHAIN_FAST_NO_HALL`. [Complete internal-room control](cut-chain-fast-inner-nine.txt)

The rank-eight 500,000-node comparison also matched through 3,088 scored histories and used 5.80 versus 1.09 user CPU seconds. The side-cap table used for these controls has SHA-256 `4522c9076662fa1a4d542c71b18c1f1dd4f5a15db33a090fd3828fdec6f3548b`. The reference `rank-ten.cpp` used for the implementation comparison has SHA-256 `a398dc7ce659565a246cbac9779146119def3982943b49ad5a3a615311c3aad5`.
