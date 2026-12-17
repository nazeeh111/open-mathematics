# Earlier Lean calculations

See the [current proof](README.md) for the unconditional counterexample and the [previous manuscript](../local-test/nonsplit/scaling/fixed-parity/paper.tex) for the ten-plane version. The checks documented below retain the scope of those earlier investigations.

## Previous certificate using ten planes

[RestrictedCertificate.lean](RestrictedCertificate.lean) replays the earlier [two-line certificate](../local-test/nonsplit/scaling/fixed-parity/labels.txt) in Lean 4.19.0. It reconstructs the group, verifies the fivefold symmetry of both coefficient tables and checks every edge of 360 order-four and 63 order-two quotient graphs. The identity case is immediate. The target value is two modulo four. This is a native executable replay.

Compile from this directory with Lean 4.19 on PATH.

```sh
lean -c RestrictedCertificate.c RestrictedCertificate.lean
leanc -O3 -o RestrictedCertificate RestrictedCertificate.c
./RestrictedCertificate ../local-test/nonsplit/scaling/fixed-parity/labels.txt
```

On macOS the bundled linker may require `-Wl,-no_data_const` on the `leanc` command. For the formal proofs use mathlib v4.19.0, revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

- [AffineRank.lean](AffineRank.lean) proves that no pair generates the concrete encoded affine quotient. Scalar identities and ordinary algebraic proofs have replaced the earlier bit-vector SAT tactic. The only transitive axioms of `no_generating_pair` are `propext`, `Classical.choice` and `Quot.sound`.
- [PlaneReduction.lean](PlaneReduction.lean) gives the algebraic evaluation and transfer identities. [VoltageGroup.lean](VoltageGroup.lean) treats the label group and fiber permutations.
- [ExponentObstruction.lean](ExponentObstruction.lean) proves the subgroup and exponent deduction from the power and image laws.
- [FiniteTensorGroup.lean](FiniteTensorGroup.lean) and [PowerSeparation.lean](PowerSeparation.lean) verify the alternate tensor-group and normal-closure construction used to find the example.

The older native executable remains available to check its own data. The new construction uses different labels on the ordinary Cayley edges and does not call that executable.

## Earlier supporting lemmas

From this folder, run `lean Exponent.lean` with the version in `lean-toolchain`. Only the Lean standard library is required. The two printed axiom audits should report `[propext]` for `witness_prod` and no axioms for `witness_of_generator_powers`.

For group operations, a word in two letters evaluates to an element of the generated subgroup. Conversely the evaluations contain both generators and the identity, and are closed under products and inverses by the word constructors. This identifies the word image with the generated subgroup. A positive power kills all elements of a finite group exactly when it is divisible by the least common multiple of their orders. Thus the formal predicate `Witness` expresses equality of subgroup and ambient exponents. Its reverse implication about annihilating powers holds automatically because every evaluation is an ambient element.

The code proves that two given witness pairs combine coordinatewise in a direct product. It also proves that testing the two generators suffices if their common annihilating powers already kill all ambient elements. The identification with the conventional subgroup and least-common-multiple definitions above is a mathematical explanation. The code uses word evaluation directly. That file treats the two general lemmas only.

## Affine extension obstruction

Run `lean --run AffineCertificate.lean ../local-test/dependence.tsv`. This independently reads the signed dependence, represents the four-element field in its polynomial basis, builds the 3,072 coset vertices, classifies each word in the affine group, traces its fourth power and checks all 9,216 directed-edge coefficients modulo four. It also checks that the coefficient sum on identity-matrix translations is odd.

The Lean kernel proves `five_cycle`, `coset_count`, and `no_detecting_cochain`. The last theorem shows by interchanging the finite sums over rows and edges that an odd target weight contradicts vanishing edge coefficients for any putative scalar cochain which detects each target with value two. Its axiom audit lists only `propext` and `Quot.sound`. The certificate data are checked by running the Lean program. The odd-index transfer argument and its application to the affine extension are in [the mathematical proof](../local-test/odd-transfer.md).

The recorded run checked 6,072 rows. SHA-256 of the checked TSV is `51ccd00d8fc084c98500a9f634b45cd7166cde8b7cfb829b38a5180601a2aa48`. A single row of coefficient one at the identity coset with word `0` gives odd target weight and fails the edge check, as expected.

## Prime-characteristic norm operator

[NormOperator.lean](NormOperator.lean) proves that in a possibly noncommutative ring of characteristic a prime $p$, the sum of $p-1$ pairwise commuting elements satisfying $T_i^p=1$ has $p$-th power $-1$. It follows that the sum is a unit. This applies to the ring of endomorphisms of a nonzero vector space over the field with $p$ elements. Both theorems compile with the standard mathlib axioms `propext`, `Classical.choice` and `Quot.sound`.

This file uses Lean 4.19.0 and [mathlib v4.19.0](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). For a fresh replay, start in this folder with Git, Lean and Lake available.

```sh
norm_file="$(pwd)/NormOperator.lean"
git clone --depth 1 --branch v4.19.0 https://github.com/leanprover-community/mathlib4.git mathlib-replay
cd mathlib-replay
lake exe cache get Mathlib.Algebra.CharP.Lemmas
lake env lean "$norm_file"
```

The printed axiom audits cover both the power identity and the unit conclusion. The group-theoretic construction of the operators and their application to group exponents are outside these two theorems.

## Exponents of subgroups in a product

[SubdirectExponent.lean](SubdirectExponent.lean) uses mathlib's `Subgroup.closure` and `Monoid.exponent`. It proves that if two homomorphisms jointly distinguish elements of $G$ and both image pairs generate their respective factors, the subgroup generated by the original pair has exponent $\exp(G)$. A second theorem allows a family of separating homomorphisms and only requires that the image of the subgroup have full exponent in each coordinate. This verifies the exponent comparison used in [the socle argument](../socle-kernels.md). The existence and compatibility of the desired lifts are established in the written proof.

In the same pinned mathlib project used above, run `lake exe cache get Mathlib.GroupTheory.Exponent` followed by `lake env lean /absolute/path/to/SubdirectExponent.lean`, substituting the location of this file.

## Hall collection for the Sylow criterion

[HallCollection.lean](HallCollection.lean) proves the displayed two-letter collection identity in [the Sylow argument](../sylow-orders.md) for every natural exponent, including zero. It defines $[a,b]=a^{-1}b^{-1}ab$. For $c=[y,x]$, $u=[c,x]$ and $v=[c,y]$, the hypotheses are that each of $u,v$ commutes with each of $x,y$. These four local conditions hold when the generated subgroup has class at most three. The proof moves $x$ and $y$ past powers of $c,u,v$ and derives the three exponents by Pascal's recurrence. Its axiom audit reports only `propext` and `Quot.sound`.

In the pinned mathlib project, run `lake exe cache get Mathlib.Algebra.Group.Commute.Basic Mathlib.Algebra.Group.End Mathlib.Data.Nat.Choose.Basic`, then `lake env lean /absolute/path/to/HallCollection.lean` with the location of the file. The collection identity is the scope of this check. The remaining Sylow and crown arguments are given in the written proof.

## Powers in split extensions with a class-two kernel

[SplitKernelPowers.lean](SplitKernelPowers.lean) expands $(mg)^4$ as the product of the four conjugates $g^i m g^{-i}$ for $0\le i<4$, followed by $g^4$. It separately proves $(mg)^4=(m g m g^{-1})^2$ when $g^2=1$. For a group with central commutators and exponent dividing four, it proves that each commutator has square one, that squares commute with every element and that $(xy)^2=x^2y^2[x,y]$ in the right-commutator convention. The four-factor polarization theorem collects a product of four alternating pairs and gives the six central commutators used for polarizing the norm word in [the split-kernel argument](../split-class-two.md).

In the pinned mathlib project, set `src` to the absolute path of this problem's `lean` directory and run:

```sh
mkdir -p .lake/build/lib/lean
lake env lean -R "$src" -o .lake/build/lib/lean/HallCollection.olean "$src/HallCollection.lean"
lake env lean "$src/SplitKernelPowers.lean"
```

The proofs concern the group equations. The subsequent quotient-space argument and the action of the affine group are written mathematics.

## Odd-order coinvariant transfer

[CoinvariantTransfer.lean](CoinvariantTransfer.lean) proves the telescoping formula for arbitrary period $n$ and membership of $nd$ in any stable additive subgroup containing $j$, provided $d=j+v-\tau(v)$, $d$ is fixed and $\tau^n(v)=v$. For $\tau^5=1$ on an abelian group killed by four, the file proves an equivalence in the actual quotient by the image of $1-\tau$: a fixed target maps into the image of the relation subgroup precisely when the target already belongs to that subgroup. The numerical orbit-count expression evaluates to 23,597,088. Using the same order-five matrix 22, [AffineCertificate.lean](AffineCertificate.lean) kernel-checks that 16 of the 256 matrices commute with it and five of those commuting matrices have determinant one. Each count has axiom audit `[propext]`. The group indices are pairs of these two kinds, giving 80 fixed indices as in [the written argument](../split-power-scaling.md). Neither the transfer nor the count determines membership for the specific target.

In the pinned mathlib project run `lake exe cache get Mathlib.GroupTheory.Exponent Mathlib.GroupTheory.QuotientGroup.Basic`, then `lake env lean /absolute/path/to/CoinvariantTransfer.lean` using the file's actual path. The three printed axiom audits report `propext`, `Classical.choice`, and `Quot.sound`.

## Twisted conjugation and right periods

[TwistedPeriods.lean](TwistedPeriods.lean) proves that if a function is invariant under twisted conjugation by two automorphisms $A,B$, every $B(x)A(x)^{-1}$ and the subgroup these elements generate act by right periods. In the pinned mathlib project run `lake env lean /absolute/path/to/TwistedPeriods.lean`. The period identity reports `propext` and `Quot.sound`; the closure corollary also reports `Classical.choice`. The deduction for determinant fibers and the dimension computations are in the [group argument](../good-power-inputs.md).

## Recovery modulo a square-zero ideal

[PowerValueAlgebra.lean](PowerValueAlgebra.lean) verifies the unit recovery used in the [three-component criterion](../power-value-algebra.md) for any ring and subset closed under right multiplication. A lift of the identity modulo a square-zero kernel has a right inverse, forcing the subset to be the whole ring. In the pinned mathlib project run `lake env lean /absolute/path/to/PowerValueAlgebra.lean`. The identification of the 19-dimensional value algebra is verified separately by the finite checker.

## Deleting colors in a lower central quotient

[ErasureProjection.lean](ErasureProjection.lean) verifies the additive projection step of the [crown kernel theorem](../crown-kernel-obstructions.md). A product of complementary commuting erasures fixes a vector annihilated by every erasure. The product vanishes when fixed vectors of the erasures cover a generating set. Run `lake env lean /absolute/path/to/ErasureProjection.lean` in the pinned mathlib project. The passage from free words to lower central quotients and the group-order sieve are written proofs.

## Invariant quadratic functions

[InvariantQuadratic.lean](InvariantQuadratic.lean) verifies that a quadratic function constant on nonzero inputs must vanish when the input contains three independent binary vectors. It also checks the numerical parabolic orders used in the [order-128 exclusions](../order-128-kernels.md). Run `lake env lean /absolute/path/to/InvariantQuadratic.lean` in the pinned mathlib project. The group representation and catalog identifications are separate written and GAP arguments.


## Quotient descent at a maximal prime power

[KernelDescent.lean](KernelDescent.lean) proves that an element of order $p^{n+1}$ keeps that order under a homomorphism if its $p^n$-th power misses the kernel. The quotient version applies directly to the central-subgroup descent in the [order-256 kernel proof](../order-256-kernels.md). Run `lake env lean /absolute/path/to/KernelDescent.lean` in the pinned mathlib project. For the arbitrary-exponent reduction, `maximal_order_of_quotient_order_sq` proves that if $x^p$ belongs to a subgroup $K$, the normal subgroup $L$ contains all elements of $K$ killed by $p^{b-2}$, $x^{p^b}=1$, and $xL$ has order $p^2$, then $x$ has order $p^b$ (for $b\ge2$). The classification and group case analysis are outside these lemmas.


## Transvection interpolation over the field of thirteen elements

[TransvectionInterpolation.lean](TransvectionInterpolation.lean) proves that a polynomial of degree at most ten which is nonzero at zero is also nonzero at a nonzero field input. It verifies the weighted sums through degree thirteen and the geometric-sum coefficients used in the [polynomial lift obstruction](../computation/psl2-13/polynomial-model/interpolation.md). In the pinned mathlib project obtain the caches for `Mathlib.Algebra.Polynomial.Roots` and `Mathlib.Algebra.Field.ZMod`, then run `lake env lean /absolute/path/to/TransvectionInterpolation.lean`. The new group-extension theorems are written proofs.

## Six-dimensional Jordan determinant norm

[AlternatingNorm.lean](AlternatingNorm.lean) checks both signs of the cyclic determinant norm over the field with 13 elements. The lower Jordan block has ones on the diagonal and first subdiagonal. For the prefix through power $k-1$, the first three determinant columns are the first three standard basis vectors, and the last three columns are that prefix applied to the same vectors. The sum of the thirteen six-by-six determinants is **7**. Negating all three moving columns changes the sum to **6**, the convention in [the separate Python check (by the author)](../computation/psl2-13/alternating-norm/verify.py).

The kernel verifies the Jordan row recurrence, the prefix-sum recurrence and the two finite sums using mathlib's matrix determinant. Both axiom audits list `propext`, `Classical.choice` and `Quot.sound`. This calculation establishes a nonzero norm on the specified input. In the pinned mathlib project, run `lake exe cache get Mathlib.LinearAlgebra.Matrix.Determinant.Basic Mathlib.Data.ZMod.Basic`, then `lake env lean /absolute/path/to/AlternatingNorm.lean` using the file's actual path.

## Disjoint variable blocks and interpolation

Run `lean SteinbergInterpolation.lean` in this directory with Lean 4.19.0. It requires only the standard library. The kernel proves that a monomial meeting each of $p$ pairwise disjoint variable blocks has total degree at least $p$, counting repeated factors with multiplicity. It follows that a coefficient array of degree below $p$ vanishes if, for each block, all monomials avoiding that block have zero coefficient. The proofs hold for every number of blocks and both axiom audits list `propext`, `Classical.choice` and `Quot.sound`. Turning pointwise vanishing into coefficient vanishing over the finite field is a separate interpolation step.

## Central-coordinate scaling

[NonsplitScaling.lean](NonsplitScaling.lean) proves $2\binom{s}{2}=s(s-1)$ for natural $s$ and checks the integral cross-term factorization for even $s$ and natural coordinate representatives. For every positive multiple of four $s$ and all $c,g\in\mathbb Z/4$, the kernel proves $2c+(s-1)g=-(2c+g)$. This verifies the coordinate sign change between the exponent-eight scale and higher scales. The construction of the groups and the comparison of their relation subgroups remain in the written argument.

From the pinned mathlib project, run `lake exe cache get Mathlib.Data.Nat.Choose.Basic Mathlib.Data.ZMod.Basic`, then `lake env lean /absolute/path/to/NonsplitScaling.lean` with the source file's actual path. All three axiom audits report `propext`, `Classical.choice` and `Quot.sound`.

## Halving a cyclic norm on the integral permutation basis

[MixedSupport.lean](MixedSupport.lean) proves that an even integral row fixed by a coordinate permutation has a fixed half, for any cycle lengths. For the involution in the [three-square obstruction](../mixed-subgroup-obstruction.md), the coordinates have one fixed line and regular pairs. The file writes the half as its fixed coordinate times the fixed basis vector plus a two-cycle norm. Any additive detector killing the fixed line and the norms therefore kills the half.

The file also proves a four-cycle version. Writing $a_0$ for the fixed basis vector and $N=1+q+q^2+q^3$, it proves that $n a_0+N(b)=2y$ implies $y=y_0a_0+N(d)$ and $2y_0=n+4b_0$. Hence $y$ vanishes in any additive quotient killing $a_0$ and the norm images. The graph-transfer and tensor-contraction arguments are in the written proof. Replay with `lake env lean /absolute/path/to/MixedSupport.lean` in the pinned mathlib project.

## Orbit-pair parity

[OrbitPairParity.lean](OrbitPairParity.lean) counts unordered pairs as two-element subsets of each finite edge orbit. If a row has $2k$ supported edges in an orbit, its pair count has parity $k$. Lean interchanges the row and pair sums, proving that zero off-diagonal entries force the total half-weight to vanish modulo two. It also verifies the sum over a finite family of orbits with arbitrary binary character coefficients and row multiplicities. The identification of the edge supports and character in the group-theoretic application is in [the determinant obstruction](../square-span-obstruction.md). Replay with `lake env lean /absolute/path/to/OrbitPairParity.lean` in the pinned mathlib project. The scalar parity lemma uses `propext` and `Quot.sound`; the finite-family proofs also use `Classical.choice`.

## Translation of binary edge moments

[EdgeMoments.lean](EdgeMoments.lean) proves that adding independent constants to two binary coordinate functions preserves their weighted product sum when the total weight and both first moments vanish. For three coordinates it proves the cubic version under vanishing total weight, first moments and pair moments. The results apply to arbitrary finite support and weights in $\mathbf F_2$. Replay with `lake env lean /absolute/path/to/EdgeMoments.lean` in the pinned mathlib project. Applying the identities requires checking the stated lower moments for the particular edge data.

## From the extension power laws to the exponent obstruction

[ExponentObstruction.lean](ExponentObstruction.lean) uses mathlib groups, subgroup closure, element orders and group exponents. It proves that a group of exponent 240 contains elements of orders 16, 3 and 5. It proves inside mathlib's $A_5$ that a subgroup containing elements of orders three and five equals the whole group: a proper subgroup would have index at most four, giving the simple group of order sixty a faithful action on at most four points. The file also proves over any field that the determinant-one left translates of an invertible two-by-two matrix generate the additive matrix group.

The earlier group-theoretic deduction in that module is formalized as an implication. Its hypotheses specify the maps to the affine and alternating quotients, the kernel and bad-lift power bounds, a surviving good eighth power, normal generation by good translations, and the affine quotient's three-generator lower bound. Under these conditions it proves the full exponent and excludes every pair-generated subgroup of that exponent. The current proof uses the basic prime-order arguments from the module and bypasses that implication through the concrete affine equation.

In the pinned mathlib project run `lake exe cache get Mathlib.GroupTheory.Exponent Mathlib.GroupTheory.IndexNormal Mathlib.GroupTheory.SpecificGroups.Alternating Mathlib.LinearAlgebra.Matrix.Determinant.Basic Mathlib.Data.Matrix.Notation`, then `lake env lean /absolute/path/to/ExponentObstruction.lean` using the actual path.

## Edge labels, square evaluation and plane reduction

[PlaneReduction.lean](PlaneReduction.lean) constructs the manuscript's edge-label group for a binary bilinear form, proves that every label has eighth power one, and proves the square formula for an ordered product of path labels. A separate finite-set theorem identifies the diagonal on each oriented pair family with the binomial coefficient of the support size. It gives the four-translates formula for a repeated quotient word, cancellation of equal costs on exchanged plane cosets, and the fixed-plane identity for signed integral coefficients on paired edges. It also proves telescoping of a checked gradient along an arbitrary word and transport of pointwise fixing from one fiber to a conjugate fiber. These are general kernel theorems. The older plane and spoke construction is checked by its own standalone verifiers. The present proof uses the label group and its power laws with the form from `PolarForm`.

In the pinned mathlib project, set `src` to the absolute path of the problem's `lean` folder, then run:

```sh
mkdir -p .lake/build/lib/lean
lake env lean -R "$src" -o .lake/build/lib/lean/OrbitPairParity.olean "$src/OrbitPairParity.lean"
lake env lean "$src/PlaneReduction.lean"
```
