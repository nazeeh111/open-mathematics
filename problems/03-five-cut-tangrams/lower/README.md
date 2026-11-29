# Every four-letter word of length 32 contains a 5-tangram

A 5-tangram can be cut at no more than five interior positions into pieces that, after permutation, concatenate into two identical words. The finite certificate here proves that every length-32 word on four letters contains such a factor. Consequently $t(5)\ge 5$.

## Certificate

Each row of [obstructions.tsv](obstructions.tsv) gives a forbidden factor, its cut offsets, and the indices of pieces forming each copy of the same word. Cut offsets count letters from the beginning of the factor, and piece indices start at zero. For instance, the row for `010212` cuts it as `01|0|2|12`. Pieces 0 and 2 form `012`; pieces 1 and 3 also form `012`.

Relabel a word by naming its letters in order of first appearance as `0`, `1`, `2`, `3`. The verifier starts with the empty word and extends every surviving canonical prefix by each already-used letter and, when available, the next new letter. At each extension it checks every suffix length present in the certificate, normalizing the suffix before lookup. An extension can only introduce a new forbidden factor at the right endpoint, so this search visits every canonical word that avoids the certified factors. Relabeling preserves every cut witness. All 955 witnesses pass direct replay, 16 canonical words survive at depth 31, and no word survives at depth 32. The only certified factors longer than 16 are the 16 squares of length 32.

From this directory, verify or regenerate the certificate with Python 3 and its standard library.

```sh
python3 verify.py
python3 generate.py > regenerated.tsv
cmp obstructions.tsv regenerated.tsv
```

## Sharpness

The example `0102032123031213010203212303121` has length 31 and avoids all 5-tangrams. The generator finds it by searching for equal-block partitions into at most five pairs, a necessary condition for a 5-tangram. To see necessity, take any cutting that makes two copies of a word. Their combined number of pieces is at most six. Superimpose the partitions of the copies, which introduces at most four distinct interior positions in each copy. This refines the original factor into at most five pairs of equal blocks.

For each suffix with even letter multiplicities, the generator pairs the leftmost uncovered position with every possible identical, disjoint block and recurses on the uncovered positions with its remaining pair budget. It enumerates all such partitions and finds none in any factor of the surviving example. For each pruned branch, the generator searches for an actual cut and permutation witness, and the verifier checks that witness directly.
