# Lean coverage

The final theorem [common_multiplier_groups](Common.lean) states that
for any `IsPair a b` the full set of units admitting an independent
affine symmetry on each row is one of

\[
\{1\},\quad \{1,73\},\quad \{1,10,100\},\quad
\{1,121,322\},\quad \{1,211,232\}.
\]

Its conclusion is an equality expressed by a membership equivalence
for every residue. It does not assume a nontrivial symmetry.

Lean 4.19.0 with Mathlib v4.19.0. The dependency manifest pins Mathlib
to `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

From this directory, with the matching toolchain installed, run

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Check.lean
```

The direct compiler check used matching prebuilt dependencies. Each
source was compiled with warnings as errors, and a separate client loaded
the resulting modules. The Lake targets include all 97 modules imported directly or indirectly by the client. See the [axiom report](../evidence/lean-axioms.txt).

| Module | Statements checked by the kernel |
|---|---|
| [Legendre](Legendre.lean) | The unrestricted predicate `IsPair`, the statement `Exists333`, preservation of sums, the compression identity for finite abelian groups, exact length-111 alphabet and correlations, and the first-moment recentering identity. Also excludes common literal invariance under 16 at length 111 and under 127 at length 333. |
| [Counts](Counts.lean) | Each negative support has size 166 and the full lag equations are equivalent to combined directed difference counts of 165, given the signs and sums. |
| [Disagreements](Disagreements.lean) | The binary convolution identity, aperiodicity of the disagreement word, and the inverse and full even-weight span when the word is reflection symmetric. |
| [BinaryRing](BinaryRing.lean), [BinaryPeriod](BinaryPeriod.lean), [BinaryCard](BinaryCard.lean) | Cyclic algebra over the two-element field, possible periods in an even convolution kernel and counting lemmas. |
| [BinaryDimension](BinaryDimension.lean), [BinarySpread](BinarySpread.lean), [BinaryRanks](BinaryRanks.lean) | For either orientation and every shift, the space of binary combinations of translates has size $2^r$ with $r$ among 188, 224, 260, 296 and 332. At least 321 shifts attain 332. The proof uses the counting argument in the paper. The separate run enumeration is computational. |
| [Inheritance](Inheritance.lean) | A reflected sign word inherits every affine multiplier of its partner, allowing translation on both words. |
| [Kernel](Kernel.lean) | No first sign row invariant under multiplication by 112 can have a partner. Its partner's multiplier group is unrestricted. |
| [Jacobi](Jacobi.lean) | The two integer identities for the 18 weights and the exact 512-mask test for period three. |
| [Modular](Modular.lean) | Powers and products of multipliers, their images under projection, and the common reduction modulo three. |
| [Fourth](Fourth.lean) | The common order-four obstruction in the cyclic algebra modulo 167. |
| [Nine](Nine.lean) and [SixOrbit](SixOrbit.lean) | The iterated projections, the two nontrivial actions on nine rows and the order-six orbit congruences. |
| [SixData](SixData.lean), [SixResidues](SixResidues.lean) and [SixConnect](SixConnect.lean) | The energy and two-lag tests modulo seven and their application to every lift of the order-six action. |
| [Coverage](Coverage.lean) and [Common](Common.lean) | The finite cover by powers, removal of translations and the exact list of possible common groups. |
| [EraseData](EraseData.lean), [EraseOrbit](EraseOrbit.lean), [Erase](Erase.lean), [EraseAffine](EraseAffine.lean) | After constant three-point fibers have been erased, a common order-four affine multiplier 154 is still impossible. |
| [DistinctLags](DistinctLags.lean) | If the rows have distinct order-three actions with image of order three modulo 37, their individual correlations are fixed by 112. At every lag prime to three each projected correlation is exactly three times the original one. |
| [ColumnAlign](ColumnAlign.lean) | Given two solutions with identical erased words and a common shift giving periodic differences at length 111, that shift is zero and the sign differences are constant on nine-point columns. The cyclotomic step supplying the hypotheses is separate. |
| [Skew](Skew.lean) | A skew 37-projection cannot have an independently centered even partner. Skew symmetry descends through projection, and the resulting obstruction rules out any affine multiplier of the partner that reduces to minus one modulo 37. |
| [SkewTransfer](SkewTransfer.lean) | In the length-111 relaxation a skew row about zero inherits the symmetry 10 of its partner. The proof works by doubling the indices and lifting parity to a congruence modulo four. |
| [EvenTransfer](EvenTransfer.lean) | At length 111 an even integer word with entries between −3 and 3 inherits multiplication by 10 from its autocorrelation. In a projected pair it therefore inherits this action from its partner. The proof uses the seventh-power map in the group ring. |
| [Sharp](Sharp.lean) | The explicit four-letter pair satisfies the full length-111 relaxation. The separate lag calculation gives the three noncentral values used to prove cubic degree. The Galois argument is in the paper. |
| [Plane](Plane.lean) | Counting incidences on the plane of order three. Three directions with equal parallel sums imply invariance in the fourth. Two give divisibility by three in the remaining directions and justify the reduced range of the differences. The algebraic valuation tests are outside this module. |
| [MarginBudget](MarginBudget.lean) | At length 37 the energy left after imposing the residues modulo three is eight times the number of nonzero residues in excess of two. In particular the count is two modulo three. |
| [Five](Five.lean) | Five nonzero residues force exactly one entry of magnitude five with all others of magnitude one or three. For the split into two and three residues, the distance congruences force the arithmetic progression and its outer distance. The exclusion by enumeration is outside Lean. |
| [Supports](Supports.lean) | For two skew words and one even word on disjoint supports with the stated length-37 correlation, the two skew supports give inverse elements modulo two. The subsequent enumeration of signs is outside Lean. |
| [Remaining](Remaining.lean) | With no symmetry assumed, the exact equations at lengths nine and 111, all nonunit lags and the specified 70 unit lags suffice for the full pair condition. |
| [OrbitTests](OrbitTests.lean) | With an affine common action the remaining tests reduce to 34 for 73, 22 for 10, and 24 for either 121 or 211. Both directions and the sizes of the sets of lags are checked. |
| [NormBridge](NormBridge.lean) | In any commutative ring the relative product at ninth roots has the stated two coordinates. The full norm modulo nine depends only on the three row sums. Two further congruences use a function inducing the third power modulo three. These computations use explicit divisibility witnesses. |
| [CubicValues](CubicValues.lean) | Substitution of the cube of the second variable in nine arbitrary integer polynomials gives both further congruences with no extra hypothesis. Given the root equations, multiplying all six evaluations at primitive exponents gives the norm. |
| [LagProbes](LagProbes.lean) | For every modulus at least 56, `Lag.criterion` is equivalent to `IsPair` using an integer error divided by the modulus, its symmetry and zero sums, a fourth moment inequality and two finite sets of linear tests. The proof assumes no multiplier. It includes the correlations of the test words of lengths 3 and 37. The Fourier justification for the inequalities and the sharper computational thresholds are outside this module. |
| [ColumnAlgebra](ColumnAlgebra.lean) | Cyclic product identity for two length-nine columns and Frobenius argument modulo 167. |
| [ColumnEnergy](ColumnEnergy.lean) | The two energy inequalities and the contradiction for a nonzero product divisible by 74. |
| [ColumnProducts](ColumnProducts.lean) | `Col.collision` proves uniqueness except for the two opposite constant columns for every admissible odd profile. `Col.opposite_zero` gives their common product and `Col.pair_collision` applies the result to the length-nine projection of any `IsPair`. The first-moment decoder and affine unitary corollary are outside this proof. |
| [TripEis](TripEis.lean), [TripRing](TripRing.lean), [TripReduction](TripReduction.lean) | Eisenstein integers, cyclic products on 37 positions and the residue calculations. |
| [TripMatrix](TripMatrix.lean), [TripBounds](TripBounds.lean), [TripDescent](TripDescent.lean) | Two by two matrix identities, the nonconstant coefficient test, and the Frobenius argument modulo 167. |
| [TripMinimum](TripMinimum.lean), [TripLine](TripLine.lean) | For the full lag equations the matrix entries are actual words. A minimum-energy argument forces one nonzero site in the off-diagonal entry after division by 167. |
| [TripParity](TripParity.lean), [TripChannels](TripChannels.lean) | The obstruction modulo four in the full cyclic ring. |
| [TripCoordinates](TripCoordinates.lean), [TripTransform](TripTransform.lean), [TripLag](TripLag.lean) | The passage from signs and exact lag sums to the Eisenstein equations. |
| [TripVariation](TripVariation.lean) | For any `IsPair a b`, at least one of `a+b` and `a-b` varies on some triple in each of the three classes modulo three. This proves the full-correlation specialization at 333 of the [sign triples article](../triples/paper.pdf). The more general lengths and weaker Fourier hypothesis are outside the formal statement. |
| [CrossRing](CrossRing.lean), [CrossFrob](CrossFrob.lean) | Cyclic products, reversal, coefficient reduction and the prime Frobenius in the ring of cyclic words. |
| [CrossPhase](CrossPhase.lean), [CrossParity](CrossParity.lean) | The prime-squared divisibility argument and the monomial reduction modulo two for integral words. |
| [CrossGram](CrossGram.lean), [CrossSigns](CrossSigns.lean) | `Cross.ordered_uniqueness` for lengths $2p-1$ with $p$ an odd prime, given both ordered autocorrelations and the cross-correlation. At 333, `Cross.one_auto_333` uses two `IsPair` proofs and equality of one autocorrelation and the cross-correlation. The determination from only cross-correlation residues in [Theorem 1.1](../cross/paper.pdf) is outside this formalization. |
| [AxisCounts](AxisCounts.lean), [AxisSites](AxisSites.lean) | Correlation congruences for length-nine support counts. The inverse-mask equations determine the two central columns under the stated mask symmetries. |
| [AxisBoundary](AxisBoundary.lean), [AxisSigns](AxisSigns.lean) | From `IsPair` and invariance of both binary masks under the coordinate reflections and multiplication by four modulo nine, `Axis.axes_both` proves that rows 3 and 6 differ in sum by 4 modulo 8 in both words. The totals in classes 1 and 2 modulo three also differ by 4 modulo 8. The proof imposes no such invariance on the signs. The mask enumerations remain computational. |
| [Span](Span.lean) | `Trip.Span.distances` derives the shift sum of squared column distances from `Full`. For an `IsPair`, `Trip.Span.stop` rules out a three-label distance representation with multiplicities 9, 10, 18 and squared distances 8, 16, 15 in the order of the [article](../span/paper.pdf). This verifies the last contradiction. The linear rank argument and finite reduction to this triangle are outside Lean. |
| [Four](Four.lean) | `Trip.Four.first_tables` excludes the integer lag equations for the first three distance tables in the [rank article](../rank/paper.tex). `Trip.Four.parity` proves the divisibility by four for complementary trit words with symmetric cross-correlation. `Trip.Four.last_table` applies it to the last two frames. The derivations of these hypotheses from the frame lists and the full rank theorem remain outside Lean. |
| [Distance](Distance.lean) | For actual signs, a lower bound of 24 on the projected difference mass and 22 on the projected sum mass implies distance 12 through 322 and inner product −311 through 309. This proves the implication used in the [distance paper](../separation/paper.pdf). The file also proves the vector inequality at mass nine and recovers two opposite unit entries from a nonzero factor at mass eight below energy 1,080. The finite projection bounds and ideal certificates remain outside Lean. |
| [Short](Short.lean) | `Short.half_rule` gives the correlation identity for projected half-sums and half-differences from `IsPair`. The energy and parity lemmas imply the lower bound of 285 times the number of odd coefficients for a zero-sum convolution factor when the first word has one-norm at most seven. The enumeration, algebraic divisibility and vector certificates remain outside Lean. |
| [PhaseField](PhaseField.lean), [PhaseProduct](PhaseProduct.lean) | Reduction of the seven possible triple values modulo 13. A zero cyclic product forces a constant factor. At length 333 the mass bound forces this factor to vanish. The two words cannot both have zero product. |
| [PhaseEdges](PhaseEdges.lean), [PhaseRates](PhaseRates.lean) | `Trip.Phase.affine_rates` derives a restriction from `IsPair` when each encoded triple block transforms by its own cube root of unity under multiplication by 10 on the field coordinate. At least one of the two rate triples sums to zero, and both words admit affine rates after choosing rates on vanishing blocks. The hypothesis concerns the encoded triples and allows arbitrary uniform signs. |
| [PhaseMove](PhaseMove.lean), [PhaseCycle](PhaseCycle.lean), [PhaseFive](PhaseFive.lean) | `Trip.Phase.five` recovers the last rate in the second word from the three rates in the first word and the rates of blocks 0 and 1 in the second. This requires the two affine rules to have the same slope. The proof uses the order-three action on a pair of products, then checks the seven possible letters after reduction at 13. Other choices of the missing block use the translation argument in the article. |
| [PhaseBound](PhaseBound.lean) | Given the two norm identities in the two-block argument, `dominant` proves the two strict inequalities over a linearly ordered field. `sizes` and `few_orbits` give the integer consequences of the trace bounds. |
| [PhaseResidue](PhaseResidue.lean) | `field_constraints` derives the two residue restrictions in any field of characteristic three with an involution, given the four equations of the two-block argument and the two nonvanishing hypotheses. |
| [Edits](Edits.lean) | The weighted change identity for arbitrary sign flips, its upper bound, the update after inserting a site and the conditional distance-18 criterion for normalized solutions. The finite list of integer weights and change sets is checked outside Lean. |
| [CycleSum](CycleSum.lean) | From `IsPair`, if the two triple sums modulo three are fixed by multiplication by ten, the combined linear constraint in the irregular-cycle test holds at every lag. The proof identifies regular motion by the sum of the three local differences and shows how to collapse the sum from 333 positions to 111. It does not check the nine matrices or the sign searches. |
| [Rotating](Rotating.lean) | Both arrays in the four-cycle calculation satisfy the full length-111 equations. Four entries determine the three possible affine stabilizers of each array. For every integral lift the translation must be zero and the unit must be 1, 10 or 100. |
| [TripleMoments](TripleMoments.lean) | Exact local contribution of a pair of triples modulo three, including the term from any uniform triple. With a fixed projection and invariant correlations modulo three, the first and second moments of the exceptional depths agree at rotated lags. |
| [RotateLags](RotateLags.lean) | Any unit preserving the correlations modulo three of any integral lift of either displayed array belongs to the six-element subgroup generated by 10 and reversal. The sign recovery test, projection census and the negative searches are outside Lean. |
| [LayerParity](LayerParity.lean) | For every normalized length-333 pair, the number of odd overlaps between the two sets of negative signs is divisible by four. This excludes the exceptional scalar in the layer reconstruction argument. The full isometry theorem is outside Lean. |
| [Nearby](Nearby.lean) | If two words of a solution differ in eight positions, choose either sign independently at every position to make two new words. At every nonzero relative shift their distance is between 159 and 175, or between 160 and 174 if their sums agree. |
| [Harmonic](Harmonic.lean) | Integer consequences of relations on triples of coefficients at order nine or three. These yield congruences on the sums over each column and the reflection test. The cyclotomic implication establishing the relations and the negative searches are outside Lean. |
| [SkewSpectrum](SkewSpectrum.lean) | Given the coefficient forms of two equal mixed powers after taking square roots for skew words, the row bounds force equal differences on triples and then on whole columns. With the last column test, uniqueness follows. The Galois argument and the sign searches are outside Lean. |
| [EightMargins](EightMargins.lean) and [EightMarginCheck](EightMarginCheck.lean) | For both entries in each of the fourteen [pairs of column sums](../eight/anc/pairs.json), the autocorrelations modulo three admit only the lag changes 1 and −1. No unit sends the first autocorrelation table to the second. The list itself comes from the separate enumeration in the [article](../eight/paper.pdf). |
| [LiftCounts](LiftCounts.lean) | For arbitrary sign words and any choice of representatives modulo 111, the full pair equations are equivalent to the projected conditions together with exact weighted counts of aligned minority signs. The two shifts 111 and 222 follow already from the projection. |
| [ThirdPairs](ThirdPairs.lean) | Both pairs printed in the [degree-twelve calculation](../third/anc/pairs.txt) have sum one, satisfy all projected lags and are fixed by ten. The first words are skew. For any sign lift of either input, the weighted counts alone are necessary and sufficient. The classification of projections is separate. |
| [OrbitCost](OrbitCost.lean) | The cost of a three-cycle of mixed triples depends on its depth sum and first increment. On a pair of opposite cycles, an added nonzero translation costs at least six sign changes. The global distance bound also needs the finite searches. |
| [Opposite](Opposite.lean) | For any two centers the even part of one word and the odd part of the other give a mixed row. This module proves the sign counts, row sum, parity after projection and correlation equations. It proves the energy bound for a test vector of sum zero. The arithmetic certificates and finite counts are separate. |
| [LocalPower](LocalPower.lean) | Starting from an unrestricted Legendre pair, evaluate the two complementary words over a commutative ring. If inversion agrees with a field endomorphism after reduction and products of two kernel elements vanish, a zero residue of the required power forces the power itself to vanish. The checks of the particular primes, roots and placements are separate. |
| [Chord](Chord.lean) | Each nonconstant three-cycle contributes two changed positions. When the correlation is invariant, two differences of character values satisfy a determinant identity, including its singular case. The module also checks two norm identities and a lower bound under a stated energy identity. The orbit enumerations and the number field argument are separate. |
| [Completion](Completion.lean) | If changes are constant on each nine-sign column, the change in a projected correlation is nine times the change at any corresponding full shift. For words of signs with sums one, `Completion.lift` transfers the test in both directions. `Completion.mass` proves the integer autocorrelation bound used to reject possible partners. The finite classifications are separate. |
| [MomentCoupling](MomentCoupling.lean) | For finite distributions, the pure and mixed block estimates and the criterion for nonnegative quadratic forms in the degree-four argument. The null-vector implication and final scalar contradiction are also checked. Fourier expansion, polynomial constraints, uniform moments, interpolation and the example are outside this file. |
| [Step37](Step37.lean) | `Step.criterion` proves the length-333 equivalence using all correlations of increments at step 37 and all correlations of column sums. Integer inputs need only be nonzero at every site and have sums one. `Step.signs` recovers the sign condition from energy. Constructing a primitive and choosing column totals in the decoder remain separate. |
| [Check](Check.lean) | A downstream application of compression, the classification and the axiom queries. |

The only dependencies reported for the queried proofs are the standard
kernel principles `propext`, `Classical.choice` and `Quot.sound`, or a
subset of these. The finite tests use kernel reduction.

`Exists333` is a definition. Neither it nor its negation is proved.
The full two-block implication still uses the Fourier identities, local argument, finite tests and cited sign recovery outside Lean. The ideal descent, large search computations, lattice and sign
certificates, and the upper bound for the individual multiplier
groups remain outside the formalization. The order-four and order-nine exclusions in Lean have a
symmetry hypothesis on **both** projected rows. The separate one-row
results are proved in the manuscript.
