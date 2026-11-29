# Exact search at small composite orders

The search covered all 287 orders at most 383 with at least two distinct prime divisors. GAP SmallGrp enumerated 8,477 groups, of which 111 had derived length four. At the nine orders where such a group existed, there were 4,809 groups of derived length two. In every case the class-size data distinguished the length-two group from each length-four group of that order. Prime-power orders are outside this computational run.

For each pair of groups with derived lengths two and four, the search compares the derived-subgroup orders and the sorted class sizes inside and outside the derived subgroup. These are necessary invariants of an ordinary character table. The unique column with all entries positive is the identity, since the regular character vanishes off the identity. The rows whose identity value is 1 cut out the derived subgroup as the intersection of their kernels. Column orthogonality recovers each centralizer order, hence each class size. Both filters are therefore valid under independent row and column permutations.

A pair that survives those tests is compared by GAP's exact matrix-equivalence routine `TransformingPermutations`. The script checks any resulting certificate by applying the row and column permutations to the first matrix. No pair in the bounded scan reached this stage. The script tests the comparator separately on the ordinary matrices of `D8` and `Q8` (which match) and of `S4` and `SL(2,3)` (which differ). The GAP operation `TransformingPermutationsCharacterTables` would also impose element-order and power-map constraints, which are outside this problem's definition. [GAP Reference Manual, §71.22](https://docs.gap-system.org/doc/ref/chap71_mj.html#X7D721E3D7AA319F5)

Run with GAP 4.15.1 and SmallGrp 1.5.4 from this directory.

```sh
gap -q -b --nointeract --quitonbreak search.g > /tmp/kourovka-small-order-search.csv
diff -u small-order-search.csv /tmp/kourovka-small-order-search.csv
```

The catalog replay reproduced the stored CSV byte for byte. The fourth CSV field counts length-two groups only at orders where the third field is positive. The full coverage and per-order counts are in [small-order-search.csv](small-order-search.csv). The [restriction-norm note](restriction-obstruction.md) gives a separate table-based obstruction valid at any order.
