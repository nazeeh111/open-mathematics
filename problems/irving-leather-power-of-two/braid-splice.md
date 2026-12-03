# Size-sixteen splices with the recovered braid histories

**The exact maximum is 195,472** when any of the four order-eight quadrants can independently use a history from the [original block catalog](splice-catalog.md) or any saturated history from the [bounded braid searches](braid-search.md), in either direction and with arbitrary allowed middle pairing and labels. The aligned canonical XOR profile attains the bound. This result concerns the specified four-block construction.

The radius-five search from all 38 seeds returned 102 saturated records including seeds. The radius-six search from the six maximizers returned 42. The capped one-defect search returned 860. The [merger](braid-splice-pool.py) checks that every word consists of 28 swaps and that each man visits all eight women, starting at the identity. Their union contains [880 distinct labeled support words](braid-splice-histories.txt). It includes histories found outside the capped one-defect search. The export reruns give byte-identical ordinary search summaries.

The [combined catalog calculation](braid-splice-results.txt) processes the original 149,144 records and these 880 histories, giving 150,024 input records before deduplication. For each oriented history let f(S) count the ideals supported on S, as in the [splice argument](splice-catalog.md). Sort its values within each subset cardinality. Considering both time directions, the braid records supply 47 sorted vectors. Three had already occurred. Only 38 of the 47 are dominated componentwise by an old maximal vector. All four old maximal vectors survive, and four of the additions join them. The combined catalog has 1,748 distinct vectors and eight maximal vectors. Evaluating the rearrangement bound on the combined frontier gives 195,472.

**If at least one oriented quadrant uses a sorted vector absent from the old catalog, its splice has at most 177,014 stable matchings.** To see this, pair each earlier factor with a later factor in the central subset sum. Cauchy–Schwarz bounds the count by the square root of the product of the two squared-factor sums. In each such sum, rearrangement pairs the sorted values at cardinality k in one vector with those at cardinality 8−k in the other. Every term is nonnegative, so the unrestricted partner can be drawn from the maximal frontier when computing an upper bound. For any of the 44 previously absent vectors, the squared-factor sum is at most 160,300. The other one is at most 195,472. Taking the integer part of the square root of their product gives 177,014. This restriction depends on the vector in the block's chosen time direction. [Dominance calculation and output](braid-splice-dominance.txt)

Run the following from the problem directory. The ordinary braid-search outputs also check that enabling the support-word export preserves each bounded run.

```sh
c++ -O3 -std=c++17 braid-search.cpp -o braid-splice-search.local
./braid-splice-search.local radius 5 --export braid-splice-r5.local > braid-splice-r5-summary.local
cmp braid-radius5.txt braid-splice-r5-summary.local
./braid-splice-search.local radius 6 268 --export braid-splice-r6.local > braid-splice-r6-summary.local
cmp braid-268-radius6.txt braid-splice-r6-summary.local
./braid-splice-search.local corridor 250000 --export braid-splice-corridor.local > braid-splice-corridor-summary.local
cmp braid-corridor.txt braid-splice-corridor-summary.local
python3 braid-splice-pool.py braid-splice-r5.local braid-splice-r6.local braid-splice-corridor.local > braid-splice-histories.local
cmp braid-splice-histories.txt braid-splice-histories.local

c++ -O3 -std=c++17 schedules/search.cpp -o braid-splice-tables.local
./braid-splice-tables.local --tables > braid-splice-base.local
python3 splice-histories.py >> braid-splice-base.local
c++ -O3 -std=c++17 splice-catalog.cpp -o braid-splice-catalog.local
cat braid-splice-base.local braid-splice-histories.local | ./braid-splice-catalog.local > braid-splice-results.local
cmp braid-splice-results.txt braid-splice-results.local
c++ -O3 -std=c++17 braid-splice-dominance.cpp -o braid-splice-dominance.local
./braid-splice-dominance.local braid-splice-histories.local < braid-splice-base.local > braid-splice-dominance-output.local
cmp braid-splice-dominance.txt braid-splice-dominance-output.local
```
