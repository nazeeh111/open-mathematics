# Six fixed men's rankings and two free men

Fix the XOR rankings of six men at size eight and allow the two remaining men and every woman arbitrary complete rankings. The pair of free men's XOR difference is invariant under simultaneous XOR translation of both shores. Thus a pair of difference d can be represented by men 0 and d. The searches here treat d=1 and d=4. The [canonical witness](schedules/best.json) gives a lower bound of 268 in both cases.

**Two stable rounds suffice for a sharp bound in the difference-one case.** If the identity and the round i ↦ i XOR 1 are both stable, the exact maximum is 268. Independently, for every difference d the maximum is 268 among profiles having at least 26 rotations. General six-fixed profiles can fall outside both conditions.

## Exchange normalization

Use the [rotation-chain argument](fixed-xor.md) and allow any single-cycle exchange that worsens the assignment of every moving fixed man. Each free man must avoid returning to a partner after leaving her. Any path satisfying these conditions defines a legal preference list for each free man by visit order, followed by all unvisited women. Women rank their visited men in reverse order and unvisited men last. The same commuting-ideal argument as for [one free man](fixed-xor-seven.md) gives stable matchings for each ideal.

The height is the sum of the six fixed men's ranks. Each exchange increases height except the transposition of the free pair. Within a single height two consecutive such swaps would repeat partners. Moreover the free swap commutes with every adjacent exchange involving fixed men alone, since disjoint supports commute. Move each free swap right past fixed-only exchanges until it is last or immediately precedes a move involving at least one free man. This process preserves partner histories and ideal counts. Two free swaps cannot become adjacent this way because neither free man could have changed partners between them.

For an allowed matching p, let P(p) bound the coordinate vector of prefix ideal counts ending without a final free swap, and U(p) the corresponding unrestricted vector. Write X for the free pair, q for the matching interchanging their wives in p, and L for the [ideal-count update](fixed-xor.md). At a height, first set U(p) to the pointwise maximum of P(p) and L_X P(q). For each positive-height edge of support Y, update P at its destination with L_Y U(p) when Y meets X and L_Y P(p) otherwise. This implements the commutation normalization. Empty paths can start anywhere in the full search. The [generator](fixed-six.cpp) records the two vectors separately and checks arithmetic before storing them.

Any actual path may be extended at its far end by fixed-only worsening exchanges until none exists. It can then be normalized by the same commutations. Thus it suffices to start backward searches at endpoints with no such positive move. Simultaneous XOR translation by d preserves the free pair as a set and gives a two-element symmetry on endpoints. During the backward search, separate visited-women masks for the two free men prohibit repeats. At the same matching with the same suffix functional and boundary condition, smaller visited sets dominate larger ones. Dropping an edge with a computed bound at most the threshold certifies only that this edge cannot exceed that threshold.

## Computation

The [initial best-first search](fixed-six.txt) for d=1 generated more than 300,000 queued suffixes after 527 expansions. The largest bound on that frontier was 966. The [depth-first search](fixed-six-bounds.cpp) caps expanded states and separately records whether every endpoint was finished at each threshold. Its outputs give lower bounds witnessed during traversal and valid upper bounds for completed thresholds. The incomplete thresholds carry no such upper-bound conclusion. [Difference 1 runs](fixed-six-bounds-1.txt) · [Difference 4 runs](fixed-six-bounds-4.txt)

A [four-by-four control](fixed-six-control.py) independently enumerates every feasible path using arbitrary starting matchings. It counts each path's ideals by brute-force event subsets. The unrestricted traversal and the traversal with late free swaps and fixed-only terminal extensions both give 10. [Control output](fixed-six-control.txt)

A second family fixes the beginning of the path to the canonical swaps from round zero through a specified round t. For this family the prefix vector is computed by applying the known exchanges, and all other starting vectors are zero. Earlier partners for the two free men are forbidden in every continuation; the no-repeat masks handle their remaining visits. Every fixed man starts the continuation at rank t, and every free man has already visited all partners of ranks below t. Hence an exchange path need only consider matchings at which all eight natural XOR ranks are at least t. The score of a backward search is evaluated on the fixed prefix vector when it reaches the specified boundary matching. The full canonical path supplies the lower bound of 268 in every case. [One transition](fixed-six-prefix1.txt) · [Two transitions](fixed-six-prefix2.txt) · [Three transitions](fixed-six-prefix3.txt)

For d=1 and t=1, the [refined search](fixed-six-prefix-tight.cpp) bounds prefixes by forbidding one specific later woman at a time for man 0. XOR translation by d gives the corresponding bounds for the other free man. The canonical initial prefix is invariant under this translation up to commutation. A prefix preceding a suffix cannot assign one of the suffix's strictly later partners to the same free man. Both the ordinary and the pre-free-swap phase use the restricted envelope. The [first refined pass](fixed-six-prefix-tight.txt) completed the first 419 of 420 endpoint representatives before reaching its resource limit. The [last endpoint replay](fixed-six-prefix-last.txt) covered the final representative in 548,480 states. These runs together give the upper bound 268.

Here this computation applies whenever the identity and first XOR matching are both stable. On each alternating cycle comparing two stable matchings, all its men prefer the same matching and all its women the opposite one, as in the [gap argument](gap-search.md). In particular the free men agree on the ordering of the two matchings on their own two-cycle. Taking the men's lattice join and meet selects the better and worse partnerships on each cycle and gives two stable matchings. Interchanging the two free men's names when they prefer the swapped pair makes that join the identity and the meet the first XOR matching. The six fixed men already have their top choices at the join. With the remaining two partners restricted to the free men, neither can improve to the other's wife. The join is therefore men-optimal. In a rotation chain from join to meet, each fixed man can only change directly from his first to his second woman. His paired fixed man must simultaneously vacate that second woman for his own second choice, namely the first man's former wife. The three resulting two-cycles close separately and cannot involve a free participant. The free men can only exchange the two remaining partners. Thus the first four exchanges are exactly the canonical disjoint swaps, in some order. A maximal chain can continue through the meet to the women-optimal endpoint.

## Deleting a known partnership

Fix the woman matched to free man 0 in a stable matching and delete them. The remaining assignment is stable in the induced seven-by-seven profile, since a blocking pair among retained participants would already block the full matching. Distinct assignments sharing the fixed partnership yield distinct retained assignments. The [deletion calculation](fixed-six-delete.cpp) upper-bounds each of the eight fibers independently by allowing every remaining woman's list and the other free man's list to vary. It pins the deleted pair in the permutation representation, excludes moves involving it, and disables the symmetry exchanging the two free men. For d=1 the eight residual maxima in woman-label order are 61, 61, 59, 59, 59, 59, 61, 61. Their sum gives **480**. For d=4 the [unthresholded attempt](fixed-six-delete-4.txt) reached its one-million-state cap in the first fiber. A completed threshold of 72 for each fiber gives **576**. These are bounds for this deletion method. They can be superseded by bounds for all eight-by-eight markets. [Difference 1](fixed-six-delete-1.txt) · [Difference 4](fixed-six-delete-4-bound.txt)

## Long rotation chains

The [long-path search](fixed-six-long.cpp) targets trajectories with at least L events. Each man can move at most seven times, giving 56 available participations. A fixed man's initial rank consumes that many possible participations. In a cycle of length k, deduct k−2 plus the number of skipped ranks of its moving fixed men from the remaining allowance 56−2L. An arbitrary final segment need not use every remaining participation, so every path of length at least L passes these necessary tests. Each candidate move strictly worsens every fixed mover and never returns either free man to a previous woman. All initial matchings satisfying the participation allowance are considered. The search retains the least support order under commutation of disjoint events, checking the complete path objective at every qualifying endpoint.

For L=26 and L=27 all seven possible differences were exhausted. Each gives maximum **268**. The histories include exchanges longer than two and do not require either canonical endpoint. Every stable-marriage profile with at least 26 rotations supplies such a path through its rotation poset, and the canonical example supplies the lower bound. The [27-event table](fixed-six-long-all.txt) and [26-event table](fixed-six-long26-all.txt) give the number of histories examined and scored for each free-pair difference. An [initial 30-million-prefix attempt](fixed-six-long26.txt) was superseded by the completed difference-one run. Results from a traversal that hits its specified cap are labeled incomplete. [26-event search for difference 1](fixed-six-long26-1.txt) · [Difference 2](fixed-six-long26-2.txt)

The optional construction mode also seeks paths on which **each free man** actually takes a later partner ahead of an earlier partner in his original XOR order. It constructs both resulting free lists in visit order with unvisited women appended, and all women’s lists in reverse visit order with unvisited men appended. It retains a construction only when its full rank table violates complementarity. The [independent checker](fixed-six-witness.py) enumerates every complete bijection for the archived profiles and emits a full certificate on any excess. The [direct checks](fixed-six-witness.txt) give 248 distinct stable matchings for each complete 26-event construction at differences 1 and 4 and 234 for the sample at 25 events and difference 2. Reoptimizing all eight women’s rankings for each of these three specific men’s tables also gave 248, 248, and 234, respectively. The 25-event traversal was capped after 120,000,001 calls, and the 100,937 qualifying histories it scored do not exhaust that family. The [general fixed-side solver](fixed-xor-sides.md) separately reoptimizes all eight women's lists for each of the three chosen men's tables. [Difference 1](fixed-six-reoptimized-1.txt) · [Difference 4](fixed-six-reoptimized-4.txt) · [Shorter-path sample](fixed-six-reoptimized-25.txt)

From the problem directory, reproduce with

```sh
c++ -O3 -std=c++17 fixed-six.cpp -o fixed-six.local
./fixed-six.local > fixed-six-replay.local
cmp fixed-six.txt fixed-six-replay.local
c++ -O3 -std=c++17 fixed-six-bounds.cpp -o fixed-six-bounds.local
./fixed-six-bounds.local 1 > fixed-six-bounds-1.local
./fixed-six-bounds.local 4 > fixed-six-bounds-4.local
./fixed-six-bounds.local 1 300000 -1 650 600 550 > fixed-six-tight-1.local
./fixed-six-bounds.local 4 120000 -1 1050 950 900 850 > fixed-six-tight-4.local
./fixed-six-bounds.local 1 800000 1 > fixed-six-prefix1.local
./fixed-six-bounds.local 1 120000 2 > fixed-six-prefix2.local
./fixed-six-bounds.local 1 120000 3 > fixed-six-prefix3.local
c++ -O3 -std=c++17 fixed-six-prefix-tight.cpp -o fixed-six-prefix-tight.local
./fixed-six-prefix-tight.local 1 1 1000000 > fixed-six-prefix-tight.local.txt
./fixed-six-prefix-tight.local 1 1 2000000 419 > fixed-six-prefix-last.local
c++ -O3 -std=c++17 fixed-six-delete.cpp -o fixed-six-delete.local
./fixed-six-delete.local 1 > fixed-six-delete-1.local
./fixed-six-delete.local 4 72 > fixed-six-delete-4-bound.local
c++ -O3 -std=c++17 fixed-six-long.cpp -o fixed-six-long.local
for d in 1 2 3 4 5 6 7; do ./fixed-six-long.local "$d" 27 12000000; done > fixed-six-long-all.local
./fixed-six-long.local 1 26 250000000 > fixed-six-long26-1.local
./fixed-six-long.local 2 26 90000000 > fixed-six-long26-2.local
for d in 1 2 3 4 5 6 7; do ./fixed-six-long.local "$d" 26 120000000; done > fixed-six-long26-all.local
./fixed-six-long.local 1 26 60000000 outside > fixed-six-outside-1.local
./fixed-six-long.local 4 26 120000000 outside > fixed-six-outside-4.local
./fixed-six-long.local 2 25 120000000 outside > fixed-six-outside25.local
python3 fixed-six-witness.py
c++ -O3 -std=c++17 fixed-xor-sides.cpp -o fixed-six-women.local
sed -n '3s/^rankings //p' fixed-six-outside-1.txt | ./fixed-six-women.local profile 248
sed -n '3s/^rankings //p' fixed-six-outside-4.txt | ./fixed-six-women.local profile 248
sed -n '3s/^rankings //p' fixed-six-outside25.txt | ./fixed-six-women.local profile 234
python3 fixed-six-control.py
```
