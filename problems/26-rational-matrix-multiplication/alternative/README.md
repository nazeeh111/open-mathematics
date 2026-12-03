# An inequivalent rational 48-product seed

`cloudroom-shear-2.json` records the Cloudroom shear at parameter 2, symmetry index 0 and cyclic shift 0. The [published archive](https://github.com/matyasstoch/cloudroom-math/blob/main/schemes/4x4x4_rank48_seeds.tar.xz) has SHA-256 `e88bfc0d1a6176552c99f07b530053db1e4d11a31b71ecf28660882be1317ff3`. Its manifest identifies the source member as `shear_e63cb4aaff7261b3af6f7fdd.json`. The importer transposes the archive's cyclic trace factor to obtain the row-major output vector. Run `python3 ../verify.py cloudroom-shear-2.json --max-terms 48` from this directory to verify all 4,096 coefficients.

The displayed mode order below may be permuted. The 48 baseline triples of 4-by-4 factor matrix ranks are 32 copies of `(1,1,1)` and 16 copies of `(2,2,2)`. For the shear they are 32 copies of `(1,1,1)` and four copies each of `(2,2,2)`, `(2,3,2)`, `(3,2,2)`, and `(3,3,2)`. The presence of rank-3 factors proves inequivalence under matrix multiplication isotropy, mode permutations, and individual factor rescalings. The baseline has 16 collinear triples of projective factors, all in one mode. The shear has 12.

`python3 compare_seeds.py` verifies the tensor, confirms that all 48 projective factors in each mode are distinct, and certifies that the shear's 12 collinear triples are disjoint and isolated. Thus all 1,128 direct pair merges are excluded. Two rank-one terms can sum to a rank-one term only if at least two corresponding factors are proportional. Each of the 12 triples has mode-wise ranks `(2,3,3)` and excludes every outside factor in the corresponding mode spans. The span in each mode of any initiating pair outside a common triple excludes every third baseline factor. Applying the [pair and triple isolation argument](../flips.md) gives the same peak-49 barrier for the shear.

With the archive path as an argument, the script verifies and compares one representative at each rational parameter from each published family. The manifest lists 552 rational and 84 Gaussian-rational entries. All 14 rational family-parameter representatives passed exact verification. All seven tested shear parameters shared one profile. All four section and three next0 parameters matched the original baseline across projective repeats, collinear triples, joint factor ranks, and the histogram of pairwise dimensions of combined row and column spaces. Those matching profiles leave equivalence undecided.

The September 2026 204-operation scheme also passed the exact verifier and matched the baseline on the same profiles. Its authors publish the [left](https://raw.githubusercontent.com/jgdumas/plinopt/d17e385/data/4x4x4_48_204_L.sms), [right](https://raw.githubusercontent.com/jgdumas/plinopt/d17e385/data/4x4x4_48_204_R.sms), and [output](https://raw.githubusercontent.com/jgdumas/plinopt/d17e385/data/4x4x4_48_204_P.sms) coefficients. [Paper](https://arxiv.org/abs/2609.12027)

Using this inequivalent seed, we also tried each of its 48 single deletions
and refitted all three real factor matrices for 300 sweeps. The smallest
Frobenius residual was 1.00000304. No candidate reached the rational
verification threshold. From the problem folder run
`VECLIB_MAXIMUM_THREADS=1 python3 search47.py alternative/cloudroom-shear-2.json`
with NumPy installed. [All 48 residuals](shear-search.txt)
