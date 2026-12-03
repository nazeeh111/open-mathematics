# A full-cut chain of eleven advances excludes excess

Cut rank here is measured after the shared-men normalization used in the [cut-lattice proof](cut-lattice.md). The bound applies to an original profile through its normalized history.

**The maximum over profiles whose full-swap-cut lattice has rank at least eleven is 268.** The [rank-twelve witness](rank-twelve.md) attains it. The maximum for **rank exactly eleven is 254**, as the equality classification below shows.

Choose a chain of twelve full swap cuts. Let h and t be the costs of the head before the first and the tail after the last. Each changed cut uses r old pairs and r new pairs on the same 2r men. By the [cut interval lemma](cut-lattice.md), its cost increment is 2r plus the cost of the intervening rotations on these men. At least two pairs must change. Across eleven transitions and the last full cut, at least 52 of the 56 available participations are used. Consequently h+t plus the sum of the eleven increments above four is at most four. Reverse the event history if necessary to ensure h≤t; reverse histories preserve nonreturn, ideal counts, and the cut structure with the order dualized. Thus the head is empty or a single swap. A nonempty head requires a tail of cost at least two.

Start at the identity with the four pairs of the first cut normalized to 01, 23, 45, 67. The [search](rank-eleven.cpp) generates the initial head, then takes any subset of r=2,3,4 pending pairs. It executes these r disjoint swaps, tries every sequence of intervening cycles on the changed men within the remaining cost allowance, and installs any perfect pairing of those men whose swaps give fresh partners. The unchanged pairs stay pending. Every intervening cycle of cost up to four is enumerated from its least cyclic label. At the end, execute the four final swaps and try every remaining no-return tail within the allowance. Once the minimum tail cost is met, every prefix of such a tail is also scored. There is no requirement to use all 56 participations. Each complete word receives its shared-men ideal count by the nonnegative subset recurrence. The rotation-poset count for an arbitrary original profile is bounded by the corresponding shared-men ideal count.

The prefix stabilizer preserves each earlier chosen advance and the head. Within an advance the key uses the changed support, its number of pairs, the chronological cycle codes of the intervening moves and the unordered fresh pairing. Orbits discard only a lexicographically larger key. Disjoint advances can commute, and a lexicographically least representative under commutations and relabelings passes both tests. The [record](rank-eleven.txt) reports 37,730 retained prefixes, 1,644 chains before the choices of tail, and 1,990 complete words. Its maximum 268 witness is independently [recounted](rank-eleven-verified.txt); this particular witness has rank twelve.

The [second traversal](rank-eleven-orders.txt) disables commutation pruning and gives the same maximum over 22,568 complete words. The [classification](rank-eleven-high.txt) identifies every retained word with more than 250 ideals. All its pairings are visited, and on every edge the men’s and women’s one-based ranks sum to nine. In a genuine rotation chain all men strictly worsen and all women strictly improve, so visiting all eight partners fixes their complete lists. For a reversed saturated history the original rankings are also complementary. The [Latin catalog](latin-maximizers.md) therefore identifies every original profile above 250. Each 268 profile has rank twelve; each 254 profile has rank eleven. The classification computes the rank by generating every disjoint antichain of four swaps and taking the maximum length of a chain of their strict head sets. The [extension to rank ten](rank-ten.md) gives a wider classification.

From the problem directory run

```sh
c++ -O3 -std=c++17 rank-eleven.cpp -o rank-eleven.local
./rank-eleven.local 10000000 rank-eleven-words.local
./rank-eleven.local 30000000 - all-orders
python3 rank-eleven-classes.py rank-eleven-words.local 251
python3 rank-twelve-check.py rank-eleven.txt
```
