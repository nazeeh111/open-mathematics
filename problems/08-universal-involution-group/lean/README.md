# Lean formalization

`Universal.lean` constructs the universal group with any finite number of
named involutions, with `G4 = Universal 4`. It uses the quotient of group
terms by the least congruence closed under the group axioms, the named
generator square relations, and the conditional fourth-power relation.
The hypotheses of that conditional rule are equality derivations for the
squares of arbitrary terms. Quotient equality recovers those derivations,
so the rule applies to every pair of square-one elements in the quotient.
Including the identity as a square-one element adds only automatic cases.
Maps to the group of order two show that each named generator is nonidentity.

The file verifies that every model receives a unique homomorphism taking
the named generators to its specified elements. This map is surjective when
the named elements generate the target. Equality of terms in the quotient
is equivalent to equality in every model. Erasing the last generator
retracts the group onto the subgroup on the preceding generators, as
verified by composing the erasure with the inclusion. The construction
leaves the order of `G4` undetermined.

[The rank-three and balanced-interchange certificate](../rank-three-certificate.md) proves that the universal three-mark group has exactly 2,048 elements. It also verifies the two central words vanish together in the universal four-mark group. Run `./verify_rank_three.sh` here to build these proofs and audit their axiom dependencies. The full rank-four order remains open.

Run Lean 4.19.0 from this directory.

```sh
lean -o Universal.olean Universal.lean
LEAN_PATH=. lean -o Residual.olean Residual.lean
LEAN_PATH=. lean -o PartialConjugation.olean PartialConjugation.lean
lean -o GapKernel.olean GapKernel.lean
LEAN_PATH=. lean -o Ramsey.olean Ramsey.lean
LEAN_PATH=. lean -o MarkedCenter.olean MarkedCenter.lean
LEAN_PATH=. lean -o OrbitProduct.olean OrbitProduct.lean
LEAN_PATH=. lean -o TripleProduct.olean TripleProduct.lean
LEAN_PATH=. lean -o PerfectCentralizer.olean PerfectCentralizer.lean
LEAN_PATH=. lean -o AdjacentCentralizer.olean AdjacentCentralizer.lean
LEAN_PATH=. lean -o DihedralOrbit.olean DihedralOrbit.lean
LEAN_PATH=. lean Verify.lean
```

The importing module also proves that every iterated left-normed commutator of the marking has square one. The square-one theorems use no axioms. It also checks that the commutator of two square-one inputs is symmetric and commutes with its last input, using only `propext`. The other printed dependencies are confined to Lean’s standard `propext` and `Quot.sound`. The quotient orders and the residual criterion are proved in the accompanying mathematical notes and Python calculations.

`Residual.lean` defines the recursively nested residual word using a list of
arbitrary conjugators and proves that each value at a marked generator is
square-one. In an abstract group, if all one-step extensions of a word value
vanish, then any two elements of the normal closure of that value commute.
The closure includes conjugates, products and inverses, and the file verifies
its stability under conjugation. This step uses the group laws alone, so it
applies in the quotients used in the residual argument.

`PartialConjugation.lean` uses the universal lifting property to conjugate any
subset of the marks by one fixed, untouched mark. The lift preserves the
group operations and its composite with itself is the identity. The
single-mark specialization is the automorphism used in the finite-index
argument.


`GapKernel.lean` checks the finite linear calculation on the packed
coordinates printed by `residual_module_action.g`. The projected permutation
actions generate 95 by XOR from every nonzero projected vector. The second
partial conjugation has difference 2048 on every lift of 95, and the
marked permutations of 2048 contain all twelve top basis vectors. The
combined theorem works for an arbitrary predicate closed under XOR and the
three specified actions. Lean verifies the numeric inference. The
identification of the coordinates and maps with the group-theoretic kernel
comes from the GAP calculation.

The group-law lemmas in `Residual.lean` also verify the fourth-power
comparison used in the same-parity calculation. For square-one inputs,
the fourth power of their product is the square of their commutator.
If a second square is the first square times a commuting square-one
tail, the fourth powers agree. The paired version states these
hypotheses directly for two commutators of square-one inputs.


`Residual.lean` verifies that conjugating one square-one element by two
commuting square-one elements gives a commuting pair. `Ramsey.lean`
checks the four-vertex collection under explicit common-commutator
hypotheses. The four-fold product is square-one, has the common
commutator with each inside vertex, and commutes with any outside
element that has the same commutator with all four vertices.

`MarkedCenter.lean` verifies the marking test used when passing up the upper central series. In any surjective group image of the universal group, an element whose commutator with every marking image is trivial commutes with every element. This allows application to quotients even if the pair law has not been proved there. The six-equation computation and the numerical finite-image order are outside this formalization.

`OrbitProduct.lean` verifies the four-conjugate expansion of the first obstruction in an arbitrary group with a square-one middle input. In the application the conjugates commute, so their product is independent of ordering. The file also verifies the commutator rewrite used to locate the right factor’s defect in the fourteenth lower central term of a marked completion. GAP supplies the local pairing table.

`TripleProduct.lean` proves the three-square-one-element implication used in the order-four subgroup test.

`PerfectCentralizer.lean` proves that a normal perfect subgroup centralizes every finite upper central term, by induction directly from the group laws. This supplies the converse implication in the finite-orbit test.

The same module verifies that an element of the second upper central term commutes with every commutator, the group-law step in the central extension obstruction.

`AdjacentCentralizer.lean` verifies the commuting rows used in the adjacent-pair calculation. For square-one $t,x,z,d$ with $t$ commuting with $x,z$, the commutator $[d,t]$ centralizes $[d,x]$, $[d,z]$, their commutator, and $[d,[x,z]]$. It also checks the graded Jacobi calculation in an abstract characteristic-two bracket algebra. Relating that algebra to the lower central series and establishing class five remain mathematical steps. A separate GAP check (not by a third party) verifies the full adjacent implication and the marked descent.

`DihedralOrbit.lean` verifies the two finite dihedral-module quotients, the norm identities, and fourth and eighth powers by direct finite computation. The accompanying mathematical argument identifies these coordinates with sections of the genuine marked subgroup. The corrected-mark automorphism also has a separate Lean proof in `BalancedSwapVerified.lean`.
