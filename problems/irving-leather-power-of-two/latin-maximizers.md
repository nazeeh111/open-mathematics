# The order-eight Latin profiles above 250

For complete strict preferences with complementary ranks, the only stable-matching counts exceeding 250 at order eight are **254 and 268**. Up to independent relabeling of men and women, with the shore roles and the preference directions preserved, there are **32 classes attaining 254 and six classes attaining 268**. The [class list](latin-maximizers.txt) gives all 38 schedules. Each eight-digit word is one round's partners for men 0 through 7. The [blocking-pair verifier](latin-maximizers-verify.py) counts stable bijections directly for each representative.

## Enumerating the schedules

By the [connected middle-graph bound](latin-connected.md), a profile with more than 250 stable matchings has two complete four-by-four components in its first four rounds. The complement graph supplying the last four rounds has the crossed components. Identify the two shores by the fourth matching, making this matching the identity. Label its two four-person components as blocks A and B. The fifth matching q exchanges the blocks. Label B using q applied to A, so q sends (A,i) to (B,i) and sends (B,i) to (A,π(i)) for some permutation π of four labels. Simultaneous relabeling in both blocks conjugates π. It therefore suffices to take representatives with cycle types 1+1+1+1, 2+1+1, 2+2, 3+1 and 4.

In each four-by-four quadrant, the boundary round is fixed. The three remaining rounds are an ordered partition of the complementary edges into perfect matchings. Exhausting the 24 permutations of four elements yields precisely 24 such ordered partitions. Independent choices in four quadrants give 24⁴ schedules per middle type. The [enumerator](latin-maximizers.cpp) visits all 1,658,880 normalized schedules. It uses the [nested-subset formula](latin-half.md) across the central transition without any numerical pruning. The maxima for the five middle types above, in order, are 268, 248, 232, 208, and 200. All 432 normalized schedules exceeding 250 occur at π equal to the identity.

To identify classes under the separate relabelings of the two shores, normalize each schedule's first factor to the identity. The remaining relabeling is simultaneous conjugation on its eight permutations. From each possible root label in turn, a breadth-first traversal visits the images under the permutations in their given order, and numbers vertices in order of first visit. The eight factors cover all edges, so every vertex is reached. Take the least resulting permutation table across roots. Simultaneous conjugation preserves this canonical code, and identical codes provide an explicit relabeling. The code keeps rank order and shore roles throughout this classification.

## Coverage of seven-round deletions

For any deletion, the omitted round is the unique perfect matching formed by the complement edges. Consequently the underlying set of all eight factors can be recovered from any of the eight chains. The [earlier threshold search](gap-trade.md) included all orderings of every factorization formed from XOR or obtained from XOR by one intercalate trade. To check membership, identify the shores by one factor, test that the eight relative permutations form an elementary abelian group of order eight, and, if necessary, repeat after undoing each possible trade. The group acts regularly because the eight factors have distinct partners at every participant. A regular elementary abelian group of this order gives precisely the translation action of XOR on three bits. Exchanging shores preserves both this property and intercalate-trade distance.

The [membership and stability check](latin-maximizers-verified.txt) puts the first and sixth displayed 268 representatives in the XOR family. All eight deletions from each of these two were covered. The other four 268 classes and all 32 runner-up classes lie outside the earlier search for all eight deletions each. The [additional gap search](latin-maximizers-gap.cpp) covers every deletion of every class, with reversals paired only when the shores are also exchanged. It maximizes over genuinely noncomplementary complete profiles by the [nine-choice gap reduction](gap-search.md). The incumbent starts at 247 to test and recover the known feasible 248 threshold. The [gap output](latin-maximizers-gap.txt) covers 80 distinct chains from the 304 deletions, including 12 from maximizers and 68 from runner-ups. Four were covered previously and 76 are additional. Across all 80, the exact maximum with genuinely noncomplementary ranks is **248**. The [direct gap checker](latin-maximizers-gap-check.py) confirms attainment against every bijection. The complementary profiles already satisfy the 268 bound by the Latin result.

From the problem directory, reproduce the results with

```sh
c++ -O3 -std=c++17 latin-maximizers.cpp -o latin-maximizers.local
./latin-maximizers.local > latin-maximizers-replay.local
cmp latin-maximizers.txt latin-maximizers-replay.local
python3 latin-maximizers-verify.py > latin-maximizers-verified.local
cmp latin-maximizers-verified.txt latin-maximizers-verified.local
c++ -O3 -std=c++17 latin-maximizers-gap.cpp -o latin-maximizers-gap.local
./latin-maximizers-gap.local > latin-maximizers-gap-replay.local
cmp latin-maximizers-gap.txt latin-maximizers-gap-replay.local
python3 latin-maximizers-gap-check.py
```
