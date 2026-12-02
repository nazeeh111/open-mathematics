# Seven fixed men's rankings at order eight

**The maximum is exactly 268, with nine complete lists unrestricted.** Fix the complete preference list of each man i from 1 through 7 to increasing i XOR w. Man 0 and all eight women may choose any complete strict rankings. By simultaneous XOR translation, the same result holds if any one of the eight men is the participant with a free list.

Every rotation elimination must worsen the partner of each participating fixed man. Also, the free man must never revisit a woman after their partnership ends. Conversely, the visited partners of man 0 on any path with this property can be placed chronologically on his list, followed by the unvisited women. All eight women's lists can be constructed as in the [fixed-side solver](fixed-xor-sides.md). Thus taking the maximum of path ideal counts over these paths gives the maximum number of stable matchings in this family.

The [enumerator](fixed-xor-seven.cpp) relaxes man 0's list during generation and enforces nonreturn in the backward path search. Every nontrivial cycle contains at least one fixed man, so the sum of the seven fixed men's ranks strictly increases. The resulting graph has 17,472,336 edges. Any path can be extended at the end whenever a worsening cycle moves fixed men only. This preserves the free man's partner and every old ideal. It suffices to consider the 128 endpoints with no such outgoing cycle. The search allows arbitrary starting matchings.

The ordinary coordinate envelope omits the free man's nonreturn restriction and gives the initial upper bound 625. For a backward suffix store the set of women already visited by man 0. An incoming event moving him is disallowed if his former partner belongs to this set. At a fixed vertex and suffix objective λ, a search already performed with a subset of the new suffix's visited women covers the new case because every prefix legal under the new set was legal under the smaller set. The search can stop at any vertex, treating it as the initial matching with no prior exchanges. A separate improvement uses eight prefix envelopes. Envelope f is propagated on the graph with all matchings assigning woman f to man 0 removed. Each suffix woman other than man 0's current partner is forbidden in every feasible prefix. Taking the minimum of the corresponding functional bounds preserves an upper bound.

The [full refined run](fixed-xor-seven.txt) closed all 128 endpoints, expanding 179,789 distinct search states and testing 269,120,083 predecessor edges. Its one-million-state cap was never reached. It eliminates every excess-count path and the [direct lower-bound check](fixed-xor-seven-check.py) gives 268.

A [second complete search](fixed-xor-seven-best.cpp) uses only the ordinary envelope and processes the largest remaining bound first. Its priority queue starts with all eligible endpoints, each carrying weight one at the full set. Each expansion replaces a suffix by all admissible predecessors whose objective bound can still beat 268. The heap's largest bound is therefore an upper bound at every checkpoint. A smaller visited set dominates a larger one at the same vertex and objective. The [best-first run](fixed-xor-seven-best.txt) empties the queue after 346,278 expansions and 447,288,085 predecessor checks, giving 268 without any of the eight forbidden-partner envelopes.

The [plain threshold checks](fixed-xor-seven-upper.txt) use the ordinary prefix envelope and the nonreturn mask in the backward search. A fully closed threshold run proves an upper bound by its final threshold. An interrupted run records the number of endpoints completed and does not establish its tested threshold. The [first attempt at 268](fixed-xor-seven-first.txt) was capped at 200,000 backward search states. The canonical profile remains a witness for the lower bound 268.

The [three-by-three control](fixed-xor-seven-control.py) exhausts all rankings for the free man and all women for every one of the 36 possible fixed pairs of male rankings. Separately it enumerates every valid exchange path, counting ideals by direct subset enumeration. Both calculations give the same maximum in all 36 cases.

Run these commands from the problem directory.

```sh
c++ -O3 -std=c++17 fixed-xor-seven.cpp -o fixed-xor-seven.local
./fixed-xor-seven.local 200000 plain > fixed-xor-seven-first.local
cmp fixed-xor-seven-first.txt fixed-xor-seven-first.local
./fixed-xor-seven.local > fixed-xor-seven-replay.local
cmp fixed-xor-seven.txt fixed-xor-seven-replay.local
python3 fixed-xor-seven-check.py
python3 fixed-xor-seven-control.py
c++ -O3 -std=c++17 fixed-xor-seven-upper.cpp -o fixed-xor-seven-upper.local
./fixed-xor-seven-upper.local > fixed-xor-seven-upper-replay.local
cmp fixed-xor-seven-upper.txt fixed-xor-seven-upper-replay.local
c++ -O3 -std=c++17 fixed-xor-seven-best.cpp -o fixed-xor-seven-best.local
./fixed-xor-seven-best.local 800000 > fixed-xor-seven-best-replay.local
cmp fixed-xor-seven-best.txt fixed-xor-seven-best-replay.local
```
