# Five-letter construction experiments

The repetition test gives a finite search target for a prospective morphism. Let (n\ge2). In a word with no repetition of exponent greater than (193/160) and period at least (n), every occurrence of a reduced five-pair pattern has length at most (\lfloor 131(n-1)/10\rfloor). This family is sufficient for checking five-cut tangram avoidance, since every five-cut tangram has a pairing with at most five variable pairs. The script checks the larger family without filtering by cut number.

Run `python3 exponents.py`. Pairings are reduced by dropping any pattern with a proper doubled factor or a duplicated adjacent pair. In the latter case the two occurrences of the pair can be treated as one new variable. Include squares separately. A square can only have period at most (n-1), and the same script checks the three- and four-pair patterns with smaller bounds. Two-pair patterns reduce to squares.

For each variable (i), write (x_i) for its image length and (M_{ij}) for the number of occurrences of (j) between the two occurrences of (i). The period of the resulting repetition is (x_i+(Mx)_i). If this period is at least (n), the inequality is
[
(2-\beta)x_i-(\beta-1)(Mx)_i\le0.
]
If the period is shorter, the same left side is at most ((2-\beta)(n-1)). The script finds positive integer row weights such that their weighted sum of left sides has strictly positive coefficients. It gives a coarse bound on the total image length and shows that some period is short. For every possible short period in turn, it bounds the sum of all variable lengths present in the period by (n-1). The other rows give individual upper bounds, using the larger of (n-1) and the upper bound obtained from the long-period inequality. Repeating this tightening on a conservative integer grid gives the recorded cutoff.

| Number of pairs | Reduced patterns | Maximum cutoff divided by (n-1) |
| ---: | ---: | ---: |
| 3 | 3 | 4 |
| 4 | 17 | (347/50) |
| 5 | 161 | (131/10) |

At (5/4), 57 of the 161 patterns admit positive integer length ratios satisfying all the long-period inequalities. Thus the exponent used by Ochem and Pierron for four-cut tangrams does not itself bound all five-pair occurrences. [4-tangrams are 4-avoidable](https://dmtcs.episciences.org/articles/16023/download)

## Marker code search

Compile `marker.cpp` with a C++17 compiler and run the resulting executable with a block length and source-prefix length, for instance `./marker 7 5`. It tries uniform injective maps from six source symbols to blocks of the form `4u`, with no further `4` inside a block. It checks all locally ((6/5)^+)-free source words up to the specified length. At depth 5 these source words are exactly the words using distinct source symbols.

The check rejects every output factor admitting a paired factorization into at most five pairs. It therefore enforces a stronger condition than five-cut avoidance. For block lengths 3 through 7 and depth 5, no six-block codebook passed. This rules out only the specified search conditions. The experiment has produced no infinite construction.
