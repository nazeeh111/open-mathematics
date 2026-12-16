# Five-letter Dejean words contain a five-cut tangram

**Proposition.** Every length-16 word on at most five letters that is `(5/4)^+`-free contains a length-10 factor with cut number five. The length-16 bound is sharp for length-10 five-cut tangrams.

Dębski et al. use Dejean words on six letters to obtain an upper bound for five-cut tangram avoidance. The proposition closes the direct approach of applying their argument with the five-letter repetition threshold. [Words Avoiding Tangrams, Theorem 4](https://doi.org/10.1007/s00026-024-00736-9)

Run `python3 dejean_obstruction.py` with Python 3.9 or later. The checker appends one letter at a time, using names in order of first appearance. After a letter is appended, every newly created forbidden repetition ends at the appended letter. For each distance `d` the checker tests equality of the ending factors of length `floor(d/4)+1` at that distance. Equality gives exponent strictly above `5/4`. Longer repeated suffixes include the same forbidden comparison.

Every factor of length 10 that survives the repetition test and has even letter counts must use five letters twice each. Indeed, successive occurrences of any letter must be at least four positions apart, so at most three occurrences can fit in ten positions. This makes every surviving length-10 tangram a pattern in which each variable occurs exactly twice.

To compute the cut number of such a factor, assign one occurrence of each letter to each side and choose the common order of the five letters. Each adjacency of the original factor can be retained exactly when its two letters belong to the same side in that order and are successive in the common order. Retaining all eligible adjacencies produces blocks that can be assembled into the chosen common order on each side. Every legal assembly yields such an assignment and common order. Thus the cut number is nine minus the maximum number of eligible adjacencies. The tested Dejean factors have cut number at least five by the cited theorem.

| Length | Surviving prefixes up to renaming |
| ---: | ---: |
| 0–4 | 1 at each length |
| 5 | 2 |
| 6 | 3 |
| 7 | 4 |
| 8 | 5 |
| 9 | 7 |
| 10 | 4 |
| 11 | 3 |
| 12–15 | 2 at each length |
| 16 | 0 |

The two length-15 witnesses are `ABCDAECBADCEABC` and `ABCDEBADCBEDABC`. Therefore any five-letter infinite witness for the tangram problem contains a repetition of exponent strictly above `5/4`.

## Necessary length inequalities

Run `python3 classify.py` for a separate calculation (by the author) on abstract patterns. For every underlying pairing on two through ten positions, the script determines feasibility of the inequalities from equal pattern factors. For a repetition of a pattern factor `F` at start-to-start gap `G`, an image in a five-letter Dejean word must satisfy `|h(G)| >= 4 |h(F)|`. All letter images have positive length, and homogeneity allows the feasibility check to require lengths at least one. The script uses integer Fourier–Motzkin elimination. No pattern with one through four variable pairs passes the filter. Exactly 57 patterns with five pairs pass, and their printed names use order of first appearance. The feasible systems specify compatible length ratios.

The pairing enumeration and cut-number computation also show why a cut filter matters in a general search. Among the 945 pairings of ten positions, 14 have cut number six. The 57 pairings surviving the Dejean length inequalities all have cut number five.

## Separate codebook verification (by the author)

From the problem directory, compile and run the second implementation of
the finite check for the eleven-block codebook.

```sh
c++ -O3 -std=c++20 upper/verify_independent.cpp -o /tmp/verify-tangram-codebook
/tmp/verify-tangram-codebook codebook/candidate.txt 11 180
```

It enumerates every ordered pair of distinct blocks and every factor of
length at most 180. It skips factors with odd letter counts, then tries to
cover each remaining factor with at most five pairs of equal nonempty
blocks. The recursive search always starts with the first uncovered
position. It tries each matching partner position and each common length
within the two uncovered intervals. A precomputed longest-common-prefix
table bounds each match. The search also checks that the remaining length
fits within the maximum possible pair length and that the number of
uncovered intervals fits within the remaining number of pieces. Across
110 ordered block pairs the verifier found no paired factor.
