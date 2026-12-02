# Seven retained matchings and arbitrary insertion gaps

Fix seven edge-disjoint perfect matchings p(0) through p(6) on eight participants per shore. Require that they are stable and ordered from better to worse for each man and from worse to better for each woman. The seven choices leave one missing partner per person, forming a perfect matching Q. The results below maximize over all complete strict profiles satisfying these seven requirements.

The eight deletions of the canonical XOR schedule all give maximum **268**. Restricting to genuinely noncomplementary ranks gives 248 for deletion of round 0, 1, 6, or 7, and 234 for deletion of round 2, 3, 4, or 5. The [connected 250 seed](latin-connected.md) gives maximum 268 for either endpoint deletion and 250 for the other six. Its genuinely noncomplementary maxima, in deletion order, are 248, 224, 224, 208, 208, 224, 224, and 248. The calculation therefore excludes a counterexample sharing any of these sixteen ordered chains.

## Reduction to nine choices per missing edge

For Q(i)=w, let a be the number of retained women man i ranks above w. Let b be the number of retained men woman w ranks below i. Both lie between 0 and 7. The pair would block p(t) whenever a ≤ t < b. Thus b ≤ a. If a=b, use that common insertion gap. If b<a, pick any t between b and a−1. Both endpoints prefer their p(t) partners to one another, and so Q(i) cannot appear in any stable matching.

Indeed, compare any two stable matchings on one alternating cycle of their symmetric difference. If a man prefers the second matching, his second partner must prefer her first husband or they would block the first matching. That first husband must prefer his second partner or they would block the second matching. Propagating around the cycle shows that all its men prefer the second and all its women prefer the first. The same reasoning holds after exchanging the matchings. In particular the endpoints of a pair matched by one stable matching cannot both prefer their partners in another.

For b<a, demote Q(i) to the bottom of both lists as the ninth choice, coded 8. Demoting an unused pair preserves every stable matching because assigned partners keep their relative order and the demoted pair loses any ability to block. The retained rounds therefore remain stable. Common-gap insertions also preserve the retained matchings directly, since a pair cannot be strictly preferred by both participants to the same round. Conversely all profiles encoded by the nine choices satisfy the seven requirements. This proves that the maximum over the nine choices per pair equals the unrestricted maximum conditional on this ordered chain.

## Exact search

For each of eight deletions from each seed, the [solver](gap-search.cpp) enumerates all 40,320 bijections. For a fixed candidate and an unassigned pair (i,w), determining whether i prefers w uses only the variable attached to i's missing partner. Determining whether w prefers i uses only the variable attached to w's missing partner. If neither the proposed partner nor the assigned partner is missing on that side, the comparison is constant. Thus stability of a bijection is the conjunction of unary and binary constraints. The program tests all relevant gap values directly. It repeatedly removes a domain value when another variable's domain has no compatible partner. Any valid complete assignment gives such a partner, so this deletion is sound.

At a partial assignment the candidate bitset satisfies every unary and binary condition whose variables are assigned. Its size bounds the number remaining at every extension, and at a leaf it is the exact stable count. Branches stop when their bound cannot improve any of the stored maxima. For the canonical XOR seed, simultaneous XOR translation preserves every retained round and acts transitively on the men. Hence the first gap may be taken to be minimal. The connected seed search uses all labeled assignments.

For reporting, the solver also computes the maximum under two narrower conditions. A nonconstant vector uses at least two different gap values. Such a vector can still give complementary ranks. The third maximum restricts to profiles with a pair whose two one-based ranks do not sum to nine. Inactive pairs are last on both sides. With all pairs active, the ranks on a retained edge in round t fail to be complementary exactly when one endpoint's gap is at most t and the other endpoint's gap exceeds t. The normalization preserves this restricted maximum too. An original profile with unequal gaps normalizes at least one pair to mutual last, while a profile with all gaps equal at each pair is itself encoded.

The [XOR output](gap-search-xor.txt) and [connected output](gap-search-connected.txt) have columns for the omitted round, count of candidates surviving constraint pruning, internal search nodes, leaves exceeding the pruning threshold, unrestricted maximum and attaining vector, nonconstant maximum and attaining vector, and noncomplementary maximum and attaining vector. Gap digits are in man-label order. The [independent checker](gap-search-verify.py) materializes all complete rankings and inspects each of the 40,320 bijections for blockers at every reported optimizer. It checks noncomplementarity directly from the rank sums.

From the problem directory, reproduce the outputs and [verification counts](gap-search-verified.txt) with

```sh
c++ -O3 -std=c++17 gap-search.cpp -o gap-search.local
./gap-search.local > gap-search-xor.local
cmp gap-search-xor.txt gap-search-xor.local
./gap-search.local latin-connected.txt > gap-search-connected.local
cmp gap-search-connected.txt gap-search-connected.local
python3 gap-search-verify.py
```
