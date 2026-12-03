# Extending the full-cut chain enumeration

At eight participants per side, the maximum over profiles whose normalized cut lattice has rank at least nine is **268**. At rank exactly nine the maximum is **230**. The [rank-ten proof](rank-ten.md) gives the higher exact ranks.

For r strict advances at least 4r changes occur before the last four marked swaps. There are at most 56 changes overall. Thus the total available cost for the two ends and for internal costs beyond the minimum four per advance is 48−4r. By reversal take the shorter end first, so its cost is at most half that allowance. The [enumerator](rank-ten.cpp) exhausts its cycles, the intermediate advances, and the tail as in the rank-ten argument. In a state with q advances still required every man must reserve one fresh partner for his terminal mark. With d partners already seen he can belong to the changed group in at most min(q,7−d) of these advances. Each advance needs four such participants, so the sum across the men must reach 4q. This is an upper estimate on available participations and is safe when other intermediate changes are also possible.

For rank nine the unrestricted chain search closed 6,351,255 prefixes, scored 602,204 completed histories and gave 268. To find the maximum at rank *exactly* r, use a maximal chain. In particular each of the r transitions is a cover in the cut lattice. The [cover test](cut-chain-cover.hpp) forms the local event sequence of old changed marks, interposed cycles and new changed marks. It discards a transition if those events contain a third antichain of swaps covering the changed men. With the shared marks this gives an intermediate cut: everything outside this convex interval lies before its entry cut or after its exit cut, and shared marks are incomparable with the local events. Disjoint four-man advances commute in a square of the cut lattice, preserving the cover property. Every exact-rank profile still has a representative among the surviving chains. The end portions may contain additional cuts; therefore the solver tests the actual rank of a completed word whenever it can improve the exact-rank incumbent.

The [rank test](cut-chain-rank.hpp) enumerates all full antichains by successively covering the first unused man. It builds their heads using transitive shared-man predecessors. It computes the longest chain of head inclusions in integer mask order, which is a linear extension of strict inclusion. The [exact run](rank-nine-exact.txt) closed 3,203,221 prefixes. Its attaining word gives 230 stable bijections and sixteen different full cuts with a longest chain of nine advances in the [independent direct verification](rank-nine-verified.txt).

From this folder, the integer argument caps prefix nodes. A completed proof run prints `complete 1`.

```sh
c++ -O3 -std=c++17 -DCUT_CHAIN_RANK=9 rank-ten.cpp -o rank-nine.local
./rank-nine.local 20000000 | diff - cut-chain-nine.txt
c++ -O3 -std=c++17 -DCUT_CHAIN_RANK=9 -DCUT_CHAIN_COVERS -DCUT_CHAIN_EXACT rank-ten.cpp -o rank-nine-exact.local
./rank-nine-exact.local 20000000 | diff - rank-nine-exact.txt
python3 rank-twelve-check.py rank-nine-exact.txt | diff - rank-nine-verified.txt
```

## Reachability test in threshold searches

With `CUT_CHAIN_EXCESS`, the solver commutes the four pending swaps forward at each cut and tests the fresh partner graph. Its vertices are the eight men with their current partners. An arc i→j means i has never visited the woman currently assigned to j. A first future exchange must be a directed cycle. Therefore it permutes partners within one strongly connected component. Contracting the components gives an acyclic graph; subsequent internal permutations and deletion of newly used edges can never create a cycle between these original components. By induction, every future assignment is internal. This bounds both the attainable number of stable pairs and each man's remaining cut advances. Fewer than sixty attainable pairs are sufficient to exclude a 269-matching history, by the [aligned cost bound](aligned-tail.md). This option is for excess searches; the exact-rank maxima above use all admissible stable-pair counts.

A seven-advance exploratory run used both the cover and fresh-pair tests with a three-million-node cap. It scored 24,700 histories and stopped at the cap. This run leaves the seven-advance case open. [Capped output](excess-seven-pilot.txt).

The alternative fresh-edge implementation also computed actual ranks without the cover filter. It checked all 602,204 completed histories and again found 230 at exact rank nine. [Independent unrestricted-chain check](rank-nine-full-check.txt).

The plain eight-advance run stopped at its 160-million-node cap. It scored 7,132,463 complete histories and reached 268. Its output is a partial search, not an upper bound. [Capped run](cut-chain-eight.txt) · [Disjoint search partitions](cut-chain-shards.md).
