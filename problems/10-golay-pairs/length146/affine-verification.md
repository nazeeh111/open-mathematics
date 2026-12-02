# Formal verification of the cubic affine lift

The polynomial ring is $\mathbb F_2[z]$. [FoldInverse.lean](FoldInverse.lean) proves that normalized modular-inverse variations are closed under addition and that all partner variations satisfy one linear multiplier congruence modulo $H=1+\cdots+z^{p-1}$. It starts from three ordinary inverse congruences modulo $J=(1+z^p)H$. The unit used in the derivation is explicit: $z z^{2p-1}-1=(1+z^p)^2$.

[FoldAffine.lean](FoldAffine.lean) formalizes the ordinary coefficientwise intersection and its bilinearity. For two width-$p$ masks $a,b$, intersecting $(1+z^p)a$ and $(1+z^p)b$ repeats their original intersection in two disjoint halves. For palindrome masks the evaluation at one of their intersection equals the product of their evaluations at one. These facts and the shared multiplier prove $K^3$ divides the second difference of the **ordinary** defect, for every odd $p$, where $K=1+z^p$. The result concerns arbitrary input sign variations represented by palindromic bit masks and does not enumerate the length-146 fibers. [OddFold.lean](../lean/OddFold.lean)

For the small standard-library modules use the pinned Lean 4.19.0. The polynomial-ring modules use mathlib revision c44e0c8, also used in the [Laurent-product proof](../lean/ternary-product-verification.md). In a checkout of this mathlib version with the relevant imports built, let `proofdir` denote the absolute path to this directory. Build the local imports under it first. For example:

~~~sh
mkdir -p "$proofdir/.run"
(cd "$proofdir/../lean" && lean -o "$proofdir/.run/OddFold.olean" OddFold.lean)
LEAN_PATH="$proofdir/.run" lake env lean --root="$proofdir" -DwarningAsError=true -o "$proofdir/.run/FoldAffine.olean" "$proofdir/FoldAffine.lean"
LEAN_PATH="$proofdir/.run" lake env lean --root="$proofdir" -DwarningAsError=true -o "$proofdir/.run/FoldInverse.olean" "$proofdir/FoldInverse.lean"
LEAN_PATH="$proofdir/.run" lake env lean --root="$proofdir" -DwarningAsError=true "$proofdir/FoldCombined.lean"
~~~

[FoldCombined.lean](FoldCombined.lean) composes these results for $h=z^{2p-1}$ starting from the base inverse congruence and the two varied congruences. It also proves uniqueness of representatives whose difference has degree at most that of the modulus, given the common constant coefficient and the normalization of $J$. All modules were run with warnings treated as errors. The numerical creation of the full table of cubic systems and exhaustive native/GPU coverage are external to these algebraic theorems.

[FoldCyclic.lean](FoldCyclic.lean) uses the literal XOR of the two Boolean selector halves. It proves that the original inverse congruence modulo $J$ implies the product rule $DE\equiv z^{p-1}\pmod{1+z^p}$ and that the two centered cyclic folds multiply to one. [FoldRadix.lean](FoldRadix.lean) checks the integer four-coordinate balanced indexing, including both directions of its bijection, the fixed point of inversion and the exact endpoint of the production range. These statements complement the finite-field table checks. After building the polynomial imports, use:

~~~sh
LEAN_PATH="$proofdir/.run" lake env lean --root="$proofdir" -DwarningAsError=true "$proofdir/FoldCyclic.lean"
(cd "$proofdir" && lean -DwarningAsError=true FoldRadix.lean)
~~~

## Explicit factors and production lookup data

[FoldFactors.lean](FoldFactors.lean) kernel-checks the carryless product of $1+z$ and the eight listed degree-nine binary polynomials, the four reciprocal pairings, their distinctness, degrees, unit endpoints and every ordinary remainder on division by a monic factor of degrees one through four. A reducible degree-nine polynomial would have a factor in that range.

[FoldTable.lean](FoldTable.lean) checks a short recurrence certificate on the production data. For a direct entry on axis $i$, incrementing the exponent amounts to cyclic multiplication by the following symmetric polynomial, with $Z_j=z^j+z^{-j}$ modulo $z^{73}+1$.

| Axis | Multiplier |
| ---: | --- |
| 0 | $1+Z_8+Z_{10}$ |
| 1 | $1+Z_1+Z_{30}$ |
| 2 | $Z_{33}+Z_{35}$ |
| 3 | $Z_{16}+Z_{19}$ |

For all 2,044 entries the kernel checks these updates including wraparound, and checks the rotated inverse entry against the negative exponent's direct entry. At exponent zero it removes the shift and checks the seed's residues at all eight irreducibles. Direct multiplication in each degree-nine residue field checks that its multiplier visits all 511 nonzero residues and returns to one. The mathematical interpretation uses the verified factorization and the fact that multiplication by a cyclic Laurent polynomial reduces to multiplication in each quotient field.

[FoldTableData.lean](FoldTableData.lean) contains the two columns of the input table, grouped by axis into little-endian 73-bit limbs. The data exporter deterministically compares the literals with the exact TSV bytes used by the scanner. The production table digest is `f793b15bdcde1bd994316dc8fcd5c1a9aacab3e4d4187ebdc585ae1158a63509`. From this directory, with Lean 4.19.0:

~~~sh
mkdir -p .run
python3 crt73.py .run/crt73.tsv
python3 pack_table_lean.py .run/crt73.tsv FoldTableData.lean --check
lean -j1 -DwarningAsError=true -o .run/FoldTableData.olean FoldTableData.lean
lean -DwarningAsError=true FoldFactors.lean
LEAN_PATH=.run lean -j1 -s 65536 -DwarningAsError=true ./FoldTable.lean
~~~
