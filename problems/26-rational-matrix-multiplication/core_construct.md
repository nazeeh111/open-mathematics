# Contraction ranks of the 16-term core

For the core on slots `4,9,12,15,17,19,22,25,28,32,34,35,38,40,44,48`, the minimum rank of a nonzero rational contraction is exactly 4 in each mode. This rules out approaches that start by isolating a rank-one, rank-two, or rank-three slice through rational changes of coordinates. The slice computation gives no 15-term construction.

`python3 core_construct.py` selects eight original coordinates in each mode by greedy elimination and verifies that each coordinate projection is an isomorphism on the original factor span. It builds integral slices by scaling the projected tensor by 64, then enumerates 3,280 signed vectors per mode whose first nonzero entry is 1. These are exactly the projective points over `F3`. The modular matrix rank counts are as follows.

| Mode | Rank 4 | Rank 5 | Rank 6 | Rank 7 | Rank 8 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Left | 70 | 112 | 608 | 1,112 | 1,378 |
| Right | 70 | 152 | 450 | 1,224 | 1,384 |
| Output | 70 | 152 | 450 | 1,224 | 1,384 |

Every nonzero rational dual direction admits a primitive integer representative. Its reduction modulo 3 is nonzero, and the corresponding integral contraction has rational rank at least the rank of its reduction. Rational evaluation of the same signed vectors produced 38 left, 53 right and 67 output contractions of rank 4. The rank-4 rational contractions found in each mode contain eight linearly independent duals. Thus the lower bound of 4 is attained, and every mode has a rational basis consisting entirely of rank-4 slices.
