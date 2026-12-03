# Exhausting the pure-six side opposite a three-chain

For the [six/three-chain representative](canonical-three.md), fix the side with pure two-unit coefficient six at one pair of units. The [side-score search](six-side-exact.cpp) allows every no-return outward sequence compatible with that prefix and the seven forbidden opposite-bin edges. It drops the additional side-rank constraints, so its maximum safely bounds each directional rank. At total side cost 20 the exact maximum in this relaxation is **78**. [Scores by budget](six-side-exact.txt)

The original marked partner pairs are 01, 23, 45, and 67. Relabel the rich group to men 4 through 7, with the complementary group 0 through 3. At the start of an outward side each man has already used his own label and the opposite label in his marked pair. The four rich men have exactly eight fresh local partnerships between them. A two-unit prefix at cost eight visits all eight. Seven ideals require at least four events here: three events with any comparability have at most six ideals, and three incomparable events give eight. At cost eight these four events are all swaps. The first swap crosses the two rich units; until the other two men complete the disjoint first-round swap, a man from the first swap cannot take his remaining local woman in a fresh reciprocal exchange. The final two swaps are within the original marked units. Up to labeling within the units the prefix has chronological supports 46, 57, 45, 67. Equivalently, the [existing prefix extractor](sparse-upper.py) gives the single raw coefficient-six boundary row used in the [chain join](paired-survivor-chain.py).

Causal unit supports grow along precedence, so the events with at most two causal units form an ideal and can be placed first; the subsequent search does not require their original chronological order to have been a prefix. After this prefix all sixteen arcs in the rich group are unavailable. Arcs between rich and complementary groups are allowed in both directions. The three-chain on the opposite side consumes seven of the eight directed cross-unit arcs within the complementary group; the previously used own and paired labels account for its other eight arcs. Relabeling within and between the two complementary units acts transitively on the singleton directed edge that may remain. The search uses 0→2. Erasing this edge too can only decrease the set of available paths.

The fresh graph is in current-owner coordinates. A directed cycle on distinct men is legal exactly when each man may take the current woman of his successor. Applying it permutes the graph columns and clears the diagonal. The union of the unit causes of the movers gives the new event's causal support. If that support contains fewer than three units, the principal ideal of the new event would increase a two-unit coefficient, and that coefficient could never decrease on extension. Such branches cannot have the specified final pure coefficient vector. A legal sequence has a lexicographically least support word up to commuting disjoint events; the program rejects a new support if it can move left over a larger disjoint support. Every cost up to the limit is scored, without a required terminal matching.

To update the score, record for each prefix ideal the units it occupies and the men untouched by any omitted event (its live set). Exclusion preserves the occupied units and removes the new event's participants from the live set. Inclusion is possible exactly when all participants are live. It leaves the live set unchanged and adds the units of the participants. The initial seven ideals consist of the empty ideal and six rich-group ideals. Their live masks are 15 for the empty ideal, 15 three more times for nonempty ideals, then 63, 207 and 255. These agree with the extracted prefix's seven records. For an added ideal of support k units, the full term increases by one and the sum over triple terms increases by 4−k. The pure coefficient vector stays fixed, so the total score increases by 5−k.

The [independent checker](six-side-exact-check.py) replays the stored maximizing word at each attainable cost with explicit women's partners and seen sets. It enumerates all subsets of the events and tests predecessor closure to obtain the support-restricted ideal counts directly. For the cost-20 word it finds 43 ideals in all, triple counts 13, 19, 1, 1 and coefficient sum 6, giving score 43+34+6−5=78. [Verification output](six-side-exact-verified.txt)

The C++ and direct Python checks are standalone except that the ranked checker reuses the existing cut-rank verifier. For the join, first prepare the [survivor checkpoint](rank-survivors.md) and the [chain-join executables](paired-survivor.md). From the problem directory reproduce the side calculation with

```sh
c++ -O3 -std=c++17 six-side-exact.cpp -o six-side-exact.local
./six-side-exact.local 20 15000000 > six-side-exact-replay.local
cmp six-side-exact.txt six-side-exact-replay.local
python3 six-side-exact-check.py six-side-exact.txt
python3 six-side-exact-join.py
```

## Directional rank and the joined bounds

The [rank-conditioned run](six-side-exact-ranked.txt) uses the same 2,780,273 suffix search nodes. For a history that can improve the incumbent at its cost and rank, prepend the four initial marks to the actual rich-prefix and suffix events. Compute transitive shared-man predecessors. Enumerate full antichains of swaps by choosing a swap at the least uncovered man, rejecting overlaps and comparabilities. The union of the strict predecessors of the four chosen swaps is its cut head. The longest chain of these heads ordered by inclusion gives the directional rank. An internal event with three or more participants still contributes precedences even though it cannot itself be one of the four marked swaps.

| Directional rank | Prior chain-specific cap at 20 | Exact rank-conditioned score at 20 | Suffix attaining the score |
|---|---:|---:|---|
| 2 | 83 | 60 | 04, 02, 35, 23, 45, 16 |
| 3 | 102 | 67 | 04, 25, 02, 16, 37, 57 |
| 4 | 103 | 72 | 04, 15, 01, 26, 37, 23 |

The word scoring 78 has directional rank five. The [independent rank checks](six-side-exact-ranked-verified.txt) also reconstruct the directional cuts for every recorded row attaining a positive rank-conditioned score.

The [join wrapper](six-side-exact-join.py) runs the original chain-conditioned join, replacing its pure-six cap by the minimum with the completeness-checked side cap through cost 20. For ranked inputs it restricts that minimum to the corresponding directional rank. A negative rank-conditioned entry means no corresponding history at or below that cost. Outside the pure six versus complementary chain-three case the original bounds are used. These are upper bounds for full profiles, and the displayed local suffixes establish attainment only in the stated single-side relaxation.

```sh
./six-side-exact.local 20 15000000 0 2 rank > six-side-exact-ranked-replay.local
cmp six-side-exact-ranked.txt six-side-exact-ranked-replay.local
python3 six-side-exact-check.py six-side-exact-ranked.txt | diff - six-side-exact-ranked-verified.txt
python3 six-side-exact-join.py six-side-exact-ranked.txt | diff - six-side-exact-ranked-join.txt
```
