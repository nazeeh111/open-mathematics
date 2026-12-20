# An eight-by-eight trade neighborhood

Each table entry is a rank from 0 through 7. Men prefer smaller ranks along their rows and women prefer larger ranks down their columns. Every table here is Latin, so these rules give complete strict preferences. An intercalate trade swaps the two symbols throughout a two-by-two Latin subsquare, preserving this property.

The seeds assign man i to woman i XOR s at round c, where s is the c-th entry of an ordering of the eight binary triples. Translating women's labels sets the first entry to zero. Simultaneously applying an invertible linear map to both sets of labels transforms the remaining entries by that same map and carries every trade to a trade. Among the 7! orders starting with zero it therefore suffices to consider the lexicographically least order in each orbit of the 168 invertible linear maps. Their action on complete orders is free, giving 30 representatives. Within each labeled neighborhood the program retains every distinct table; across neighborhoods it removes exact duplicates. Counts of labeled tables in the output depend on this normalization.

For a partial matching, search.cpp allows two assignments precisely when the women differ and neither cross-pair blocks. A complete permutation is stable exactly when all its assignments are pairwise compatible. Recursion accumulates each matching once in men's index order. The separate Python checker materializes both preference lists and visits all 40,320 permutations, scanning every man’s preferred women for a blocking pair. It emits the explicit profile and all distinct stable matchings for the highest-scoring table.

From this directory, reproduce the search and verify the archived outputs with

```sh
c++ -std=c++17 -O3 search.cpp -o search.local
./search.local > replay.local
diff -u results.txt replay.local
python3 verify.py > certificate.local
cmp best.json certificate.local
```

The search covers at most two intercalate trades from every ordered XOR schedule. The unrestricted maximum at eight was determined by [Johnson](../prior-work.md). The general power-of-two conjecture remains open.
