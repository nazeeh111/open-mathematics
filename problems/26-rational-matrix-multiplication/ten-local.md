# Ten-term replacement obstruction for two rational schemes

Every subset of at most ten summands of either the [Dumas–Pernet–Sedoglavic scheme](baseline48-provenance.md) or the [Cloudroom shear at parameter 2](alternative/README.md) has exact rational tensor rank equal to its size. Consequently, an algorithm with at most 47 products can retain at most **37 of the original 48 summands** from either scheme. This counts a summand as retained when its entire rank-one tensor is unchanged. Keeping just the two input lines while changing the output matrix is a different condition. The unrestricted rational 47-product question remains open.

## Exhaustion of the supports

Take ten slots, with sum $R=\sum_{i=1}^{10}a_i\otimes b_i\otimes c_i$. In each mode the 48 paired factors from the other two modes are linearly independent. The projected rank-one locus calculation for each seed also gives rank 1,128 for the columns
$(b_i\wedge b_j)\otimes(c_i\wedge c_j)$ indexed by all pairs of distinct slots. Thus a matrix $\sum x_i b_ic_i^t$ of rank one in the paired span is proportional to an original pair: its two-by-two minors vanish, which forces every $x_ix_j=0$. The [checker](eight_koszul.cpp) confirms both seeds' exterior ranks modulo three using primitive integer factors. A nonzero modular minor proves rational independence.

The mode flattening rank of $R$ is the dimension $q$ of the span of its ten single factors, since the opposite pairs are independent. If $q=10$, the rank is already ten. If $q=9$, a hypothetical decomposition of length nine would have all nine paired factors in the nine-dimensional slice image. That image lies inside the original paired span and has nonzero projection onto each of the ten selected coordinates. Nine original paired directions cannot span it. Applying this argument to all three modes leaves only supports having ranks at most eight in every mode.

Any such support after reduction modulo three has every one of its nine-element children dependent in all three modes. Conversely, independence of any nine columns would be witnessed by one child. The [enumerator](seven.cpp) visits all 1,677,106,640 nine-element subsets per seed. It joins exceptional children with the same first eight indices and checks all other children plus the three modular ranks. This covers all 6,540,715,896 ten-element choices per seed. Both seeds leave 67,784 supports for further testing. Reduction can add exceptional supports; the checker retains all of them. [Counts, input hashes and replay](ten-census.txt)

## Exact lower bounds on the remaining tensors

Project one factor mode to dimension $2p+1$ and take its exterior flattening from degree $p$ to degree $p+1$, tensoring with the opposite factor map. For a simple tensor the matrix rank is at most $\binom{2p}{p}$. A rank exceeding $9\binom{2p}{p}$ therefore excludes a nine-product representation over the rationals. The tests reduce the actual weighted tensor modulo an odd prime. In the first test the checker moves each term's scale into one factor before reducing. This accommodates fractional input vectors in the shear fixture.

For both seeds, degree one over the field of three elements certifies **67,720** of the 67,784 supports (37,419 of rank 19 and 30,301 of rank 20). For the 64 remaining DPS supports, degree two over the field of five elements gives ranks 56–58, above the threshold of 54. For the 64 remaining shear supports, 48 pass the degree-one test and 16 pass degree two. These matrices prove lower bounds even for decompositions with arbitrary rational coefficients or denominators. The ten original terms attain the matching upper bound.

A separate [higher-minor and slice-space test](deformation/triple_slice.py) resolves all 128 final cases as well. In a hypothetical nine-term decomposition with slice dimension $q$, row reduction gives a basis of the coefficient space with each row supported in at most $10-q$ positions. Hence slices of matrix rank at most $10-q$ must span it. Cauchy–Binet in the original paired coordinates and independence of the nonzero exterior-product coefficients determine the allowed supports of such slices. Rational elimination finds their span has dimension strictly less than $q$ in every tested case.

If a smaller subset could save a product, adjoining enough original summands to reach ten slots would produce a ten-slot saving. This proves the assertion for all smaller sizes as well. A 47-product scheme retaining 38 complete summands would give the prohibited saving on the other ten.

Within the sixteen-term DPS core, a [separate exhaustive check](core-local.md) reaches every subset of size twelve.

## Twelve output slices

For either seed the lower bound of 40 retained products for twelve output slices in the [two-copy support table](deformation/slice-budget.md) is attained already in one copy. An [explicit set of eight omitted slots](deformation/twelve_slices.py) has output span of dimension four. Its annihilator gives twelve independent output functionals for which those slots contribute zero. The remaining forty products compute all twelve slices. The omitted tensor has first flattening rank eight, since its eight first factors and its eight opposite paired factors are each independent. Simply filling that residual needs eight products.

## Reproduction

Run from the problem directory with Python 3 and a C++17 compiler. The [end-to-end verifier](ten_verify.py) rebuilds the census, checks both seeds on all 4,096 tensor coefficients, tests the paired loci, and verifies the final exceptional cases. Output files in `.ten-build` can be regenerated. The two summaries over the field of five elements record hashes of the per-support witnesses. [DPS summary](ten-dps-hard-certify.txt) · [Cloudroom summary](ten-cloudroom-hard-certify.txt)

```sh
python3 ten_verify.py
python3 deformation/triple_slice.py baseline48.json .ten-build/dps-hard.txt
python3 deformation/triple_slice.py alternative/cloudroom-shear-2.json .ten-build/cloudroom-hard.txt
python3 deformation/twelve_slices.py
```

The local ten-term result is a mathematical argument with exact Python and C++ certificates. Lean 4.19 verifies the [coordinate-support counting step](restriction/lean/LocalReplacement.lean) from the simple-line classification, using only standard axioms. The exterior-rank computations, exhaustive support enumeration and Koszul bounds are checked by the supplied programs. OpenAI Codex assisted with the search, proof and implementation.
