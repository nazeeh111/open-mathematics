# Lean verification scope

From this folder, run `lean Exponent.lean` with the version in `lean-toolchain`. Only the Lean standard library is required. The two printed axiom audits should report `[propext]` for `witness_prod` and no axioms for `witness_of_generator_powers`.

For group operations, a word in two letters evaluates to an element of the generated subgroup. Conversely the evaluations contain both generators and the identity, and are closed under products and inverses by the word constructors. This identifies the word image with the generated subgroup. A positive power kills all elements of a finite group exactly when it is divisible by the least common multiple of their orders. Thus the formal predicate `Witness` expresses equality of subgroup and ambient exponents. Its reverse implication about annihilating powers holds automatically because every evaluation is an ambient element.

The code proves that two given witness pairs combine coordinatewise in a direct product. It also proves that testing the two generators suffices if their common annihilating powers already kill all ambient elements. The identification with the conventional subgroup and least-common-multiple definitions above is a mathematical explanation. The code uses word evaluation directly. The general existence of a witness pair in each finite group remains outside the verification scope.

## Affine extension obstruction

Run `lean --run AffineCertificate.lean ../local-test/dependence.tsv`. This independently reads the signed dependence, represents the four-element field in its polynomial basis, builds the 3,072 coset vertices, classifies each word in the affine group, traces its fourth power and checks all 9,216 directed-edge coefficients modulo four. It also checks that the coefficient sum on identity-matrix translations is odd.

The Lean kernel proves `five_cycle`, `coset_count`, and `no_detecting_cochain`. The last theorem shows by interchanging the finite sums over rows and edges that an odd target weight contradicts vanishing edge coefficients for any putative scalar cochain which detects each target with value two. Its axiom audit lists only `propext` and `Quot.sound`. The certificate data are checked by running the Lean program. The odd-index transfer argument and its application to the affine extension are in [the mathematical proof](../local-test/odd-transfer.md).

The recorded run checked 6,072 rows. SHA-256 of the checked TSV is `51ccd00d8fc084c98500a9f634b45cd7166cde8b7cfb829b38a5180601a2aa48`. A single row of coefficient one at the identity coset with word `0` gives odd target weight and fails the edge check, as expected.
