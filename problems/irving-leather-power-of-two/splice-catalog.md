# A size-sixteen test with mixed eight-person blocks

The sharp maximum in this four-block splice family is **195,472**. Each quadrant may independently use any ordered XOR schedule of order eight within two intercalate trades, any of the [38 Latin profiles above 250](latin-maximizers.md) up to separate relabeling, or a normalized history from any of the 48 reported [insertion-gap profiles](gap-search.md). The central transition exchanges partners across eight pairs, with arbitrary labels. Blocks may also run backwards. This tests whether changing the eight-person boundary counts, even at the cost of having fewer stable matchings inside a block, can give a size-sixteen excess.

For each Latin table use all cycles of its consecutive factor transitions as the events of its history. For each gap profile directly enumerate its stable matchings, start at the men-optimal one, and repeatedly select a comparable successor of minimum sum of men's ranks. Every cover changes partners on one rotation, as checked in the script. Construct the normalized block from that history. All four blocks are joined by running the two diagonal histories, then making the pair exchanges, then running the off-diagonal histories. All partners visited within a quadrant are distinct on each person's path and the middle join changes quadrants. Ranking visited partners by the resulting history gives a complete profile after appending the unvisited partners. Its stable matchings correspond to ideals of the shared-men precedence relation. [Normalization and counting](https://arxiv.org/html/2611.06494v1)

Let f(S) count ideals supported on S in a block. On prepending an event with male support X, the new f(S) equals the old f(S minus X) plus the old f(S) if X is contained in S. The two terms omit and include the new first event. The script evaluates all 256 entries for each history in each time direction. Selecting central pairs S allows only upper events supported on S and earlier omitted events supported on its complement, with the latter counted in reverse order. For any fixed choices of blocks and labels, apply Cauchy–Schwarz to the four factors as in the [splice proof](splice.md). It suffices to bound

    sum_S f(S)^2 g(p(complement S))^2

over two catalogued functions and a permutation p. Within each cardinality k sort the f-values in decreasing order, writing f_k(j) for the j-th value, and do the same for g. Rearrangement bounds the sum by the sum of f_k(j)^2 g_(8−k)(j)^2 over k,j. Dropping a catalog entry whose sorted coordinates are all bounded by another cannot lower this upper bound. No independent alignment across cardinalities is required to make the upper bound valid.

The enumeration processed 149,144 records including repeats: 30 XOR representatives, 3,360 single trades, 145,668 double trades 38 high-count class representatives and 48 normalized gap histories. Independent relabeling within each quadrant restores all the original ordered XOR seeds from their representatives and preserves trades. After considering both directions the calculation found 1,704 distinct sorted vectors and four undominated vectors. Their largest rearrangement bound is 195,472. The aligned canonical profile realizes this value by the Irving–Leather recurrence.

From this folder reproduce the [output](splice-catalog.txt) with

```sh
c++ -O3 -std=c++17 schedules/search.cpp -o tables.local
c++ -O3 -std=c++17 splice-catalog.cpp -o splice-catalog.local
python3 splice-histories.py > splice-histories.local.txt
(./tables.local --tables && cat splice-histories.local.txt) | ./splice-catalog.local
```

[Trade family](schedules/README.md) · [Gap-history extraction](splice-histories.py) · [Boundary and rearrangement calculation](splice-catalog.cpp)
