# Lean verification scope

From this folder, run `lean Exponent.lean` with the version in `lean-toolchain`. Only the Lean standard library is required. The two printed axiom audits should report `[propext]` for `witness_prod` and no axioms for `witness_of_generator_powers`.

For group operations, a word in two letters evaluates to an element of the generated subgroup. Conversely the evaluations contain both generators and the identity, and are closed under products and inverses by the word constructors. This identifies the word image with the generated subgroup. A positive power kills all elements of a finite group exactly when it is divisible by the least common multiple of their orders. Thus the formal predicate `Witness` expresses equality of subgroup and ambient exponents. Its reverse implication about annihilating powers holds automatically because every evaluation is an ambient element.

The code proves that two given witness pairs combine coordinatewise in a direct product. It also proves that testing the two generators suffices if their common annihilating powers already kill all ambient elements. The identification with the conventional subgroup and least-common-multiple definitions above is a mathematical explanation. The code uses word evaluation directly. The general existence of a witness pair in each finite group remains outside the verification scope.
