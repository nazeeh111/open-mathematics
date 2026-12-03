# Substitution certificates on local DPS residuals

Suppose a mode functional isolates an original slot s. Normalize the functional α to evaluate to 1 there. In any decomposition of length r, some candidate factor a satisfies α(a)≠0. The projection x ↦ x − aα(x)/α(a) annihilates at least one candidate term and fixes all original factors in the kernel of α. In a second mode, quotient by the original factor from slot s. This annihilates that slot regardless of what the first projection did to it. Thus the projected tensor has rank at most r−1.

The checker verifies that the selected factor is outside the span of the others. It uses integer coefficients in the second quotient. It checks exterior flattening ranks modulo 3, which are lower bounds over the rationals since the baseline is dyadic. Each term contributes at most six to the five-coordinate degree-two map, and at most twenty to the seven-coordinate degree-three map.

## Twelve-slot residuals

Each has rank twelve. The archived twelve-term sums give the upper bounds. In all four cases the checker isolates a term in mode 1, quotients mode 0, and wedges mode 1 with degree two.

| Original slots, zero-based | Isolated slot | Projected Koszul rank over F3 |
| --- | ---: | ---: |
| 3 8 11 16 18 21 24 27 31 33 34 39 | 8 | 62 |
| 3 8 14 16 24 27 33 34 37 39 43 47 | 3 | 63 |
| 3 11 14 16 18 21 31 33 37 39 43 47 | 14 | 62 |
| 8 11 14 18 21 24 27 31 34 37 43 47 | 11 | 61 |

From the problem directory, run `python3 deformation/substitute_local.py baseline48.json 12-core-12-survivors.local.txt --trials 3`, or supply a text file with the four table rows of slots and one set per line. The checker prints the exact projection matrices.

## Thirteen- and fourteen-slot residuals

The checker found zero isolated slots in any mode of all 16 supplied thirteen-slot residuals and all 24 supplied fourteen-slot residuals. The [thirteen-slot](substitute_local_13.txt) and [fourteen-slot](substitute_local_14.txt) logs list the complete tested supports. Together with the [paired locus certificate](README.md), this excludes every nonzero rank-one slice of these residuals. This form of substitution therefore never starts on these sets.
