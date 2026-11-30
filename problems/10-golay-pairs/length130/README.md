# Antipodal folds at length 130

The [odd-fold reduction](../odd-fold.md) applies at half-length 65, including its noninvertible folds. An unsigned 32-bit seed gives the lower 32 bits of a 65-bit palindromic fold; the central bit is 1. The total is 4,294,967,296 seeds.

[folded_65.cpp](folded_65.cpp) stores a selector as two blocks in radix $X=z^{65}$. A 65-by-65 carryless product separates the two high coefficient bits of the inputs from their low 64-bit words. Three such products by Karatsuba give the four blocks of the full 130-by-130 ordinary product. The program computes the full defect $F=ST+J_{130}(S\cap T)+z^{129}$ in these blocks.

Modulo $(1+X)^3=1+X+X^2+X^3$, a defect with blocks $(r_0,r_1,r_2,r_3)$ reduces to $(r_0+r_3,r_1+r_3,r_2+r_3)$. The peer is obtained by polynomial inversion modulo $J_{130}$, so $J_{130}$ divides every defect that occurs in the affine lift. It also divides $(1+X)^3$. A nonzero projected defect must therefore have degree at least 129. The elimination retains the 66 coefficients of degrees 129 through 194. Every surviving assignment is tested against the full ordinary polynomial identity.

With `--orbits`, the solver skips the larger fold of each two-fold orbit under swapping $S,T$. Each hit yields its opposite orientation when the folds differ. At a self-paired fold the program tests all normalized assignments. The 32-bit variable masks allow all 32 basis columns, and the number of assignments in an affine space uses a 64-bit counter.

## Complete cyclic run

All 256 checkpoints cover the entire seed interval. The cyclic run counted 1,317,657,667 nonunits, 1,488,654,814 skipped unit folds, 580,137,197 inconsistent retained folds and 908,517,618 consistent retained folds. Of 1,488,611,546 lifted assignments, 46 passed the ordinary polynomial equation. Swapping the selectors gave 46 more. The SHA-256 of the sorted 92-row TSV is `bad6cdaaa89ad0ec4785689d7e090e4b19f9c1043a3c8edc397f6d31803a9f6e`.

The [sign solver](../fold_signs.py) excluded every row of this TSV. In 78 cases the linear sign equations were already inconsistent. The remaining 14 had nullities 0, 1, 2, 3, 22 and 30 with respective multiplicities 2, 2, 4, 2, 2 and 2. Character substitution exhausted these cases without finding a pair.

## Independent fold counts

The cumulative unit count can be predicted without running the search. In the ring $R=\mathbb F_2[z]/(z^{65}+1)$, the normalized folds $z^{-32}D$ are exactly the elements fixed by $z\mapsto z^{-1}$ whose value at 1 is 1. Coefficient symmetry supplies the fixed-point condition, and the middle bit supplies the value at 1. The roots of $z^{65}+1$ have orders 1, 5, 13 and 65. The multiplicative orders of 2 modulo 5, 13 and 65 are 4, 12 and 12. There is one irreducible factor of degree 4 from order 5, one of degree 12 from order 13, and four of degree 12 from order 65. All of these factors are reciprocal: $2^2=-1$ modulo 5 and $2^6=-1$ modulo 13 and 65. On each corresponding residue field inversion of the root acts by its halfway Frobenius power. The Chinese remainder theorem therefore identifies the nontrivial fixed-field coordinates independently with one field of size 4 and five of size 64.

A unit has every coordinate nonzero, so there are $3\cdot63^5=2{,}977{,}309{,}629$ unit folds and 1,317,657,667 nonunits. The peer fold is $z^{64}/D$ modulo $z^{65}+1$. A fixed unit satisfies $D^2=z^{64}$, whose unique solution is $D=z^{32}$ because squaring permutes the exponents modulo 65. Exactly 1,488,654,814 oriented unit folds should be skipped under swap. [count_65.py](count_65.py) independently factors the modulus by trial division and counts the affine solutions divisible by each product of factors. Inclusion-exclusion gives the same unit count. At the sole fixed fold, seed 0, both the Python reference and the C++ solver find an inconsistent affine system with kernel dimension 6. Consequently every exact ordinary-product hit in orbit mode should have one distinct swapped partner.

## Reproduction

From this folder, build and compare with the Python arbitrary-width polynomial reference. The comparison includes high-index seeds, noninvertible folds, affine dimensions, complete ordinary solutions and reconstruction of swapped orientations.

```sh
c++ -std=c++17 -O3 folded_65.cpp -o folded_65.local
python3 verify_folded_65.py ./folded_65.local
```

On Apple Silicon, add `-march=armv8-a+crypto` to use hardware carryless multiplication. The table checks 308 positioned seeds (86 noninvertible, 81 inconsistent, 141 affine), containing nine ordinary-product solutions. Adding all their partner folds gives 14 oriented solutions.

The range interface accepts half-open seed intervals. Each `solution` line contains the decimal seed and hexadecimal $S,T$ with the constant coefficient in the least significant bit. A parity solution still requires an integer sign test.

```sh
./folded_65.local 4294967280 4294967296 --trace --emit
python3 run_65.py ../.fold-run/130-cyclic-orbits --workers 4
python3 ../fold_signs.py 65 --walsh < ../.fold-run/130-cyclic-orbits/130-selectors.tsv
```

The coordinated run writes 256 disjoint checkpoints of $2^{24}$ seeds each, checks the accounting identities before renaming each output, and records the source and executable digests, compiler, options and per-chunk digests. A complete pass writes `130-selectors.tsv` and `130-run.json`. Use `--raw` with a separate output folder to scan all folds without swapping. Reusing a checkpoint directory requires matching provenance.

The independent [ordinary-product implementation](fold_product.cpp) works with its own polynomial division modulo $J_{130}$ and a separate linear system. To run it in one range, use

~~~sh
mkdir -p ../.fold-run/130-product
c++ -std=c++17 -O3 fold_product.cpp -o fold_product.local
./fold_product.local 65 0 4294967296 --emit > ../.fold-run/130-product/0-4294967296.jsonl
~~~

The archived ordinary-product run used 512 half-open shards of width $2^{23}$. Both full lists and all seven counts match after restoring the cyclic orbit orientations. [audit_65.py](audit_65.py) performs the comparison. The [checkpoint archive](../certificates/130-checkpoints.tar.gz) contains the original outputs and per-shard receipts, so the comparison can be replayed directly:

~~~sh
mkdir -p ../.fold-run/130-readback
tar -xzf ../certificates/130-checkpoints.tar.gz -C ../.fold-run/130-readback
python3 audit_65.py --product ../.fold-run/130-readback/product --cyclic ../.fold-run/130-readback/cyclic > ../.fold-run/reconciled130.tsv
cmp ../.fold-run/reconciled130.tsv ../certificates/130-selectors.tsv
python3 ../signs_mod8.py 130 < ../certificates/130-selectors.tsv
~~~

Seventy-eight records have a contradiction in their first sign-parity equations. The remaining fourteen contradict the second bit of the required negative-edge count. Direct enumeration of the normalized integer sign spaces and a separate Fourier-character sign test also reject all 92. [Combined sign theorem over the archived file](../lean/AllSigns130.lean) · [Complete run counts and digests](../certificates/130-run.json) · [Earlier, restricted three-stage lattice exclusion](three-exception.md)
