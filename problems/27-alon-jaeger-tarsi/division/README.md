# Dividing products and nowhere-zero vectors in dimension twenty-seven

For an invertible matrix over F₅ of order at most 27 and any one forbidden value at each input and output coordinate, there is a vector avoiding all those values. Setting the forbidden values to zero gives the Alon–Jaeger–Tarsi assertion in these dimensions. The proof uses the geometric and algebraic reductions in the paper and the computations below.

## Reproduction

Use Python 3.10 or later and a C++17 compiler named `c++`. Run from this directory or the extracted `anc` directory.

```sh
python3 -IB replay.py
```

The driver builds into a temporary directory. It checks the complete outputs against `tables.txt`. There is no solver or external dataset. Integer entries in all rank calculations are reduced modulo five. A failed, interrupted or unfinished search does not certify its cases.

* `profiles.py` counts 47,038 integer profiles by projection parameter and number of checks, and tests the ranges used by the proof. These profiles are necessary conditions.
* `matrix.py` checks the affine transfer on all 480 invertible matrices of order two and all 25 translated targets. It checks homogeneous and affine witnesses on 32 matrices of order 27 including direct multiplication by the original matrix. The negative controls include an invertible ternary matrix with no witness and altered exclusions that invalidate a witness. These are regression tests.
* `extend.cpp` uses `norm.h` to extend each of 119 lists of eight points by two more. It stops at a rank of 395. `exchange.cpp` checks all 105,387 classes in the fourteen-position lemma. Its first row gives the number of classes and failures. The remaining rows give maximum exchange size used, number of exceptional positions, and frequency. The paper also gives a direct geometric proof of this step.
* `relations.cpp` checks independence of fourth powers with coefficients, and mixed products. The first three rows group visits by construction and lengths 8 to 12. The remaining rows concern two-row relation matrices by length and zero count and one-row matrices. The last field records rank failures. The 2211 pencil pattern explicitly includes both projective classes.
* `sixline.cpp` treats six doubles over one direction in seven checks. For each possible zero count the header gives the number of normalized rows and the order of the group used. For each first-row representative the counts after the stabilizer order are cumulative. The last six zero products in the no-zero case all have restricted unit rank at most two and violate the original support bound.
* `triples.cpp` gives visits and ranks 0 to 5 of the pairing on eight light positions. Every rank-two visit also requires a nonzero cubic on the radical. `doubles.cpp` gives the ten-column visits, ranks 0 to 5 of the height tests, nonzero projective solutions, those processed, those failing all single increases and those still satisfying the support bounds. Each of the latter eight is checked for all 45 pairs.
* `polarize.cpp` runs in two modes with arguments `13` and `14`. The latter also runs the twelve-unit test. Rows give number of unit positions, codimension parameter, number of quartics, input size, nodes, capped searches, and total passed to the next stage. Every capped or surviving visit must be resolved. The enumeration in `frames.h` is shared by four programs.
* `multiply.cpp` gives the ranks of multiplication on the restricted polynomial spaces. Output on two-row systems gives the column count, multiplicities in a projective-line representative and rank. At twelve positions the three cases have remaining slope ratios 1, 4, 2. Row shuffling changes the elimination order only.

## Lean 4

The three files below use only the standard Lean 4.19.0 distribution. Check each file and inspect the printed axiom dependencies.

```sh
set -eu
for f in Bounds Coordinate Fibres
do
  lean -j1 -DwarningAsError=true "$f.lean"
done
```

`Bounds.lean` verifies arithmetic implications of the support and projection bounds. `Coordinate.lean` proves the kernel and cancellation rules for multiplication by a coordinate in the truncated coefficient representation. `Fibres.lean` verifies the last affine triangle argument for five graphs with two forbidden verticals. The passage to these representations, the geometric reductions, the exhaustive rank tests and the full theorem over F₅ remain outside Lean.
