# Exact nonsoluble small-group check

All 53 nonsoluble groups in this range have a verified pair. In 30 cases the saved pair generates a proper subgroup.

The search uses GAP 4.15.1 with SmallGrp 1.5.4. It scans the nonsoluble catalog groups of orders at most 511. Burnside’s two-prime theorem permits skipping orders divisible by at most two distinct primes. For each remaining order the GAP catalog filter returns the nonsoluble group IDs.

Each row of `witnesses.csv` specifies the group by its SmallGrp ID and the generators by one-based indices in `AsSSortedList(SmallGroup(id))`. The fifth and sixth numbers of the row are the second generator index and the order of the generated subgroup, respectively. The verifier enumerates elements in both the ambient group and the subgroup and compares the least common multiples of their orders. It checks the stored exponent and verifies exact ID coverage against the catalog.

Run from this directory in two fresh GAP processes.

```sh
gap -q -b --quitonbreak search.g > replay.csv
diff -u witnesses.csv replay.csv
gap -q -b --quitonbreak verify.g
```

The search first tries pairs whose elements and product already witness the full exponent. If this fails, it examines all unordered pairs of elements, including repeated entries for cyclic subgroups. Every recorded witness undergoes the explicit subgroup check. This finite computation answers only the stated bounded case.

The additional scripts [small-crowns.g](small-crowns.g) and [quotient162.g](quotient162.g) check the local data for the [order bound](../crown-order.md) and count all pairs in the [prescribed-lift example](../spread-quotients.md), respectively. Run each in a fresh GAP process with `gap -q -b --quitonbreak` followed by its filename.
