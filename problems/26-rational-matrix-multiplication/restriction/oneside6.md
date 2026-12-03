# One-sided slack in the 73-term seeds

For each kernel plane, let `L` be a full-rank 4-by-6 matrix with that kernel, `R` a right inverse, and the two columns of `H` a basis of the kernel. With `F(B)=BL` and `G(C)=RC+HD(C)`, every linear `D` satisfies `F(B)G(C)=BC`.

Writing out an output slot on `G(C)` gives eight coefficients for `D` and sixteen for `C`. If the selected eight-coordinate vectors are independent, the slot equations can be solved by rational elimination. The script first eliminates modulo 101 to propose sets of up to eight slots and score their fits. It checks promising fits over the rationals and sends every retained square result through the exact 4,096-coordinate verifier.

The run uses both orientations of each seed. It generates kernel planes from the rank-one and rank-two fixed-side factor row spans and their joins, extends smaller spans to planes, and tests the first 24 planes in descending order of fixed-side deletions per orientation. It tries 24 seeded proposals per plane, alternating greedy and RANSAC proposals. The first greedy proposal uses uniform weights and subsequent greedy proposals use random weights. The search is bounded to these planes, fit samples, and the zero assignment for free variables.

```sh
python3 oneside6.py seeds/*4x4x6* --planes 24 --starts 24
```

| Seed | Available planes by orientation | Tested planes | Proposals | Exact fits checked | Fixed deletions | Additional deletions | Verified surviving terms |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Perminov | 112 / 106 | 48 | 1,152 | 1 | 14 | 8 | 51 |
| Serbase | 187 / 189 | 48 | 1,152 | 2 | 10 | 11 | 52 |
| Stapleton | 121 / 121 | 48 | 1,152 | 1 | 15 | 7 | 51 |

All three best witnesses occurred in the original orientation and passed an independent rerun of `python3 ../verify.py <witness> --max-terms 52`. The script regenerates the per-seed witness files. The retained normalized row-major fixture is `oneside6-4x4x6-r73-perminov.json`. It uses the plane spanned by the third and sixth coordinate vectors and fits slots 45, 55, 67 and 71 in one-based source order. The largest observed deletion count was 22, short of the 26 needed for 47 terms.
