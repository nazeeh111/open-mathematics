# Braid replacements in saturated order-eight histories

**No pair of braid replacements leads to a different saturated history from any of the six 268-matching or 32 runner-up Latin representatives.** A saturated history here consists of 28 swaps of partners, starting from the identity, in which each of the 64 man–woman pairs occurs. Starting partners count as visits and a continued partnership is counted once. The 28 swaps then supply exactly the remaining 56 visits. Each starting schedule has 96 distinct first mutations up to commuting disjoint exchanges, while the only saturated second image is its initial labeled trace. [Per-seed results](braid-two.txt)

The [source schedules](latin-maximizers.txt) are complete representatives up to independent relabeling on the shores. All seven transitions in each representative split into four disjoint swaps. Write (a,b) for the exchange made by the two men a and b. A braid replacement takes consecutive exchanges (a,b),(b,c) on three distinct men to either (a,c),(a,b) or (b,c),(a,c). Both alternatives give the same final partners. The initial and final matchings therefore stay fixed under every sequence considered here.

## Commutation, defects and exact radii

Order events from earlier to later whenever they share a man and take transitive closure. Disjoint adjacent exchanges commute. The linear extensions of this event order represent precisely the chronological orders obtainable by those commutations. Two overlapping events e before f can be made consecutive exactly when there is no other event strictly between them in the order. For sufficiency, place the predecessors of f other than e first, then e and f, then all remaining events. Any event that can be placed on either side of this adjacent pair has support disjoint from both, hence from either replacement. Thus a single representative of adjacency suffices. The [enumerator](braid-search.cpp) constructs the transitive predecessors and successors and checks this criterion for consecutive events of each shared man. It identifies traces by choosing the lexicographically first topological order of the support masks.

Suppose the three men's partners immediately before the adjacent moves are A, B, C. The first replacement erases the short-lived pair (b,A) and introduces (a,C). The second also erases (b,A) and introduces (c,B). Every replacement changes the number of missing pairs by at most one. This number also equals the total multiplicity of visits beyond the first for partners visited multiple times. In a search of radius r, a state at distance j with more than r−j missing pairs cannot lead to a saturated endpoint within the remaining budget. Breadth-first search with this pruning covers every allowed sequence in the specified radius. A prefix need not itself be saturated.

| Initial labeled traces | Radius | Distinct additional saturated traces | Highest additional count |
|---|---:|---:|---:|
| All 38 | 4 | 64 | 159 |
| All 38 | 5 | 64 | 159 |
| Six 268 traces | 5 | 0 | none |
| Six 268 traces | 6 | 36 | 254 |

All 64 additional traces from the 38 seeds at radius five first appear at distance four. The 36 additional traces from the six maximizers at radius six all have complementary ranks. Counts of additional traces exclude the starting labeled traces of that run. They can include other labelings of known profiles. [All seeds through four](braid-radius4.txt) · [All seeds through five](braid-radius5.txt) · [Maximizers through five](braid-268-radius5.txt) · [Maximizers through six](braid-268-radius6.txt)

## Repairs through longer sequences

A separate breadth-first run from all 38 seeds allowed at most one missing pair at any intermediate state. It expanded 250,000 of 351,239 discovered traces, including some traces at distance 11. Its frontier retained 101,239 traces. Of the 860 saturated histories discovered, 822 differed from the input labeled traces. The largest count among these 822 was **240**. The largest with noncomplementary ranks was **210**. These maxima describe the discovered histories. The endpoint permutation was preserved in every experiment. [Search results and routes](braid-corridor.txt)

For each saturated trace scored, men rank their visited partners chronologically and women rank them in reverse chronology. The program counts order ideals along the exchange path and checks the count independently by enumerating compatible partner assignments under the ordinary blocking-pair definition. The [route checker](braid-verify.py) separately contracts each proposed adjacent pair in the event order, topologically sorts, verifies the two local products on all labels, and reconstructs each resulting trace using per-man queues. It recounts the two chosen profiles by testing all 40,320 bijections. The resulting [certificate](braid-witness.json) includes the complete rankings and every distinct stable matching for the 240- and 210-matching profiles. The former comes from maximizer 2 in eleven moves and the latter from runner-up 2 in eight moves. The [general fixed-side solver](fixed-xor-sides.md) reoptimized all eight women's complete rankings for each of these men's tables and confirmed exact maxima [240](braid-women-240.txt) and [210](braid-women-210.txt).

Reproduce from the problem directory with

```sh
c++ -std=c++17 -O3 braid-search.cpp -o braid-search.local
./braid-search.local > braid-two-replay.local
cmp braid-two.txt braid-two-replay.local
./braid-search.local radius 4 > braid-radius4-replay.local
cmp braid-radius4.txt braid-radius4-replay.local
./braid-search.local radius 5 > braid-radius5-replay.local
cmp braid-radius5.txt braid-radius5-replay.local
./braid-search.local radius 5 268 > braid-268-radius5-replay.local
cmp braid-268-radius5.txt braid-268-radius5-replay.local
./braid-search.local radius 6 268 > braid-268-radius6-replay.local
cmp braid-268-radius6.txt braid-268-radius6-replay.local
./braid-search.local corridor 250000 > braid-corridor-replay.local
cmp braid-corridor.txt braid-corridor-replay.local
python3 braid-verify.py > braid-witness-replay.local
cmp braid-witness.json braid-witness-replay.local
c++ -std=c++17 -O3 fixed-xor-sides.cpp -o braid-women.local
./braid-women.local profile 240 < braid-men-0.txt
./braid-women.local profile 210 < braid-men-1.txt
```
