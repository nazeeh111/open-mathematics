# Lean verification scope

`SmallCases.lean` proves the exact maximum for one participant per side and for two participants per side. The first case admits just one matching. In the second case the two men have opposite first choices, and the two women each prefer the man whose first choice is the other woman. The proof checks that both bijections are stable and uses the factorial bound to certify maximality.

For four participants per side, `four_lower` gives an explicit rank profile and ten distinct stable bijections. Lean exhausts the sixteen possible blocking pairs for each proposed matching and checks the ten functions are pairwise distinct. The matching upper bound follows in [AntichainBudget.lean](AntichainBudget.lean) from the injection into antichains of rank thresholds, disjointness of their sets of men, and a count of extensions by one label. The theorem `case_two` combines the bounds to prove the exact maximum 10 in the complete strict model. See the [compilation order](../changes-verify.md#lean-4) and the [earlier public proof](https://github.com/lefttosolve2/open-math-agents/pull/260509) of this known case.

Two lemmas work for any size. `factorial_upper` bounds the maximum by the number of bijections. `certificate_lower` bounds it below by the cardinality of any finite set of stable matchings at one profile. Distinctness is built into the finite set. The full upper bound at order eight, the classification there and the conjecture at arbitrary powers remain outside the formal verification.

The standalone file reproduces the finite rank-permutation model and the definitions of stability, maximum and recurrence from the [upstream stable-marriage module](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjecturesForMathlib/Combinatorics/StableMarriage.lean) and [conjecture statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Paper/IrvingLeatherStableMatchings.lean). This permits checking under Lean 4.19.0 with mathlib v4.19.0. Integration against the current Formal Conjectures toolchain is unverified.

From this directory with elan installed, run the following commands.

```sh
lake update
lake exe cache get
lake env lean SmallCases.lean
```

The calculation was checked against the pinned mathlib revision in an existing Lean 4.19.0 package cache. All five printed axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`.

## The lower bound at every power of two

[BinaryProfile.lean](BinaryProfile.lean) proves `binary_exact` and `lower_all_powers` in the complete strict model. For each k the first theorem computes the exact number of stable matchings of an explicit profile on $2^k$ couples. The second theorem gives the lower half of the conjecture. In particular `sixteen_witness` gives a strict profile with exactly 195,472 stable matchings. The construction and count are due to [Irving and Leather](https://doi.org/10.1137/0215048). The earlier [Left to Solve proof](https://github.com/lefttosolve2/open-math-agents/pull/19547) by ppleskov uses three families and a ratio induction to obtain the lower inequality. Its [source](https://github.com/lefttosolve2/open-math-agents/blob/d826301e94543f070ed0c0c4783f0546d2ac9162/proofs/IrvingLeather.irving_leather_pow_two.R2.H1.lean) records its reuse of the earlier reduction.

Our proof uses the exact three-interval count. [BinaryIntervals.lean](BinaryIntervals.lean) proves that a choice using some but not all exchanges at the middle threshold forces every assigned rank into the middle two quarters. The first half, middle half and last half each admit two independent assignments of half the size. Each nonempty pairwise intersection admits four assignments of one quarter the size. Inclusion and exclusion gives `family_count` for all k. [BinaryProfile.lean](BinaryProfile.lean) realizes the words by permutations from women to men, proves complementary ranks and identifies stable matchings with the counted family via [CommonRounds.lean](CommonRounds.lean). Word labels can be any fixed enumeration.

[LatinTransfer.lean](LatinTransfer.lean) proves an unsplit subset recurrence and a threshold test on each positive order under the complementary-rank condition. [DualBound.lean](DualBound.lean) proves forward domination, transposition, safe rejection by one coordinate and exact threshold recovery on finite families of nonnegative integer transfers. [BinaryCheck.lean](BinaryCheck.lean) states the remaining universal inequality in the ranking model and specializes the unsplit test at 195,473. The test is an equivalence. It has not been evaluated in Lean on every Latin square.

Lean 4.19.0 and the pinned mathlib revision suffice. From this folder, in an initialized Lake environment, run the following commands in order.

```sh
set -eu
for src in SmallCases CommonRounds DualBound LatinTransfer BinaryIntervals BinaryProfile BinaryCheck
do
  LEAN_PATH=. lake env lean -j1 -s 65536 -DwarningAsError=true -o "$src.olean" "$src.lean"
done
```

The 19 December replay used the same seven sources in a separate folder with that mathlib cache. Each printed dependency list was a subset of `propext`, `Classical.choice` and `Quot.sound`. There are no admitted proofs, native oracle evaluations or assumed counting formulas in these files. The arbitrary-layer splitting theorem, orbit reductions and finite C++ search at sixteen remain outside Lean.

## Eight couples in the strict ranking model

[EightCertificate.lean](EightCertificate.lean) proves `xor_exact` for the complete strict profile with the men ranking by increasing bitwise XOR and the women by decreasing bitwise XOR. It also proves `eight_lower`, the lower inequality in the original conjecture at exponent three. [EightRows.lean](EightRows.lean) checks each of the 268 rows from [Marked/Data.lean](Marked/Data.lean) by kernel reduction. Reading the eight entries as finite indices and writing them back must recover the original row. Injection on a finite set gives a permutation, the pair tests exclude blockers, and strictly increasing base-eight codes give distinctness.

For the upper bound at this **one profile**, [CommonRounds.lean](CommonRounds.lean) identifies stable assignments with compatible sequences of round cuts for complementary ranks. [XorUpper.lean](XorUpper.lean) derives the required equalities from those ranks. [XorSplit.lean](XorSplit.lean) proves that the cuts inject into a list of length 268. A record holds the four choices at the middle transition and the early and late patterns on each half. The proof of this upper bound uses no table of stable assignments. The unrestricted order-eight upper bound is a separate written proof.

Use the [compilation sequence](../changes-verify.md#lean-4) under Lean 4.19.0 with mathlib. The earlier Std experiment below uses a different compiler. Rebuild the data file with the matching compiler before each use.

## Boundary recurrence

`BoundaryGluing.lean` proves the aligned-sum identity for a finite child-state space, a complement bijection exchanging the empty and full states, and a child weight equal to one at the empty state. The parent weight multiplies its two child weights away from the full state. `gluing` accounts for the two exceptional summands exactly. When the child aligned sum is the parent full-state weight, `recurrence` derives the integer identity giving the Irving–Leather recurrence. `straightenPairs` verifies domination term by term for nonnegative expansion weights given two block perfect matchings.

Run `lake env lean BoundaryGluing.lean`. All three axiom audits list only `propext`, `Classical.choice` and `Quot.sound`. The interpretation of these abstract weights as recursively split schedule counts and the induction up the tree are given in the mathematical argument.

## Pair alignment for arbitrary wiring

`PairWiring.lean` starts with an arbitrary permutation of the leaves of two-leaf blocks. For every set of blocks, its twice-as-many wired leaves land in its neighboring blocks, each of capacity two. Hall's theorem therefore gives a bijection of blocks, each joined by an original wire. The theorem `domination` shows that duplicating this bijection preserves each feasible red–blue demand. The same bijection works for every finite family of demands and every assignment of nonnegative weights in an ordered additive commutative monoid. This includes natural, integer, rational and real weights.

Run `lake env lean PairWiring.lean`. Both printed axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. This proof supplies the single-level alignment step directly from the leaf permutation. Iterating it for nested color rewards still requires the weight expansion and collapse argument in the research note.

[External size-four proof and separate exact replay (by the author)](ExternalFour.md) records the separate Lean 4.33.1 kernel verification of the unrestricted equality M(4)=10 and its axiom audit.

[Compressed-rank synchronization](Synchronized.md) records the kernel-checked chronological rank and endpoint-degree implications and their combinatorial hypotheses.

[The four-swap cut identity](FourCut.md) verifies the cardinality and support arithmetic of the unrestricted upper-bound argument.

[Missing-factor arithmetic](MissingFactors.md) proves the opposite-bin equalities, triple totals and exact capacity test.

[Higher-power component bounds](ComponentPowers.md) verifies the recurrence and component-product inequalities for every power from sixteen onward.

[Cut lattice](CutLattice.md) verifies the meet and the unique earliest full cut in a finite participant-chain poset.

[Order-ideal count](CutCount.md) verifies the 25 ceiling from the join-irreducible size, width and incomparability-degree bounds.

[Forced cut interval](ForcedCut.md) proves the isomorphism of the surviving principal ideal interval with the ideals on the remaining coordinates.

## Earlier witness and comparison table

The files in [Marked](Marked/) use Std with Lean 4.33.1. [Check.lean](Marked/Check.lean) verifies 268 distinct stable assignments for the XOR rankings in a list model and the 59 final comparisons from the older search. The following commands concern that particular computation.

Run in this folder with a Lean 4.33.1 executable selected explicitly, overriding the parent project pin.

```sh
cd Marked
python3 generate.py > generated.local
cmp Data.lean generated.local
lean +leanprover/lean4:v4.33.1 -o Data.olean Data.lean
LEAN_PATH=. lean +leanprover/lean4:v4.33.1 -o Check.olean Check.lean
LEAN_PATH=. lean +leanprover/lean4:v4.33.1 Accept.lean
```

This checks the finite witness in a list model. It does not transfer that model to the upstream formalization, certify that the searches produced all the required comparisons, or prove the unrestricted upper bound in Lean. See the [mathematical and computational argument](../marked-cut.md).

## Weighted bounds and profile classes

[Weighted.lean](Weighted.lean) proves the real-variable comparison from the incidence and rank inequalities, and the doubling arithmetic. [Threshold.lean](Marked/Threshold.lean) checks the two threshold tables, all 63 final tests, the top-rank coefficients and the degree constants. [Orbit.lean](Marked/Orbit.lean) evaluates the profile class recurrence through order 32. See the [commands, versions and exact scope](../weighted-verify.md#lean-scope). The history searches and structural theorems remain outside Lean.

## Interval bounds

[IntervalShape.lean](IntervalShape.lean) checks the chord identity, the real inequality for a product of two unequal factors and the last scalar comparison. The [scope and replay](../interval-verify.md#lean-4) distinguish this from the interval decompositions, the flag classification and the arbitrary-order interpolation, which are written proofs.

## Rank sums and the stable family

[RankSlots.lean](RankSlots.lean) and [RankCode.lean](RankCode.lean) use actual rank permutations and stable bijections from SmallCases.lean. They prove the label properties, injection into ideals, and the two rank comparisons. [Mesh.lean](Marked/Mesh.lean) verifies the finite inequalities used for singleton contributions. The [commands and scope](../rank-verify.md#lean-4) separate these results from the structural and extremal proofs.

## Meeting times and exponential bounds

[Meeting.lean](Meeting.lean) proves the meeting-time inequality for permutation sequences. [TwoWay.lean](Marked/TwoWay.lean) and [DelayTable.lean](Marked/DelayTable.lean) check the finite arithmetic used for the 2.614 and 2.648 bounds. The support accounting, analytic estimates, infinite tails and induction remain written proofs. See the [verification scope and commands](../delay-verify.md#lean-4).

## Branching on initial swaps

[NeighborBranch.lean](NeighborBranch.lean) proves the scalar product estimates from two and three swaps, their symmetrization, the single-parent quadratic and the summation over incident links. [BranchTable.lean](Marked/BranchTable.lean) and [BranchSixteen.lean](Marked/BranchSixteen.lean) check the two arithmetic certificates by kernel reduction. The [verification record](../branch-verify.md#lean-4) gives commands, versions and the distinction between these results and the written argument for complete strict profiles.

## Full layers of even cycles

[CommonRounds.lean](CommonRounds.lean) proves that, for complementary ranks at any order, stable matchings in the complete preference model are equivalent to nested threshold sets invariant under successive relative permutations. It derives the equality of cardinalities. [LayerTransfer.lean](LayerTransfer.lean) gives the weighted recurrence on finite traces, monotonicity, equality propagation, local exclusion rules and the polynomial expansion. [EvenLayer.lean](EvenLayer.lean) checks the nesting and cut-size arguments, the switch and the boundary counts. The [commands and scope](../rounds-verify.md#lean-4) explain which steps rely on the written proof and C++ enumeration.

## Changes of cut

[IntervalBudget.lean](IntervalBudget.lean) proves the interval cost and cardinality bounds starting from the complete ranking model in RankSlots and RankCode. [CutInequality.lean](CutInequality.lean) proves the arithmetic of consecutive links and the cut potential. The standalone [CutTests.lean](Marked/CutTests.lean) checks the two-unit enumeration and shifted piece comparisons using kernel reduction. See the [versioned commands and limits](../changes-verify.md#lean-4).

## Four stable partners per person

[FourTests.lean](Marked/FourTests.lean) verifies the rational branch certificates and their coverage. [FlagTests.lean](Marked/FlagTests.lean) computes the coefficient signs for the flag inequalities. Both use Lean 4.33.1 and Std. The [verification note](../degree-verify.md#lean-4) separates those calculations from the written proof.

## Two-swap advances on sixteen couples

[ContactTransfer.lean](ContactTransfer.lean) proves identities and comparisons for the two mask recursions, the arithmetic of the width bounds and the update of the signed potential. [ContactTests.lean](Marked/ContactTests.lean) uses kernel reduction to check the finite polynomial and integer inequalities. See the [replay instructions and scope](../contacts-verify.md#lean-4) for the remaining combinatorial and computational steps.

## Cutoffs and support

[PrefixCounts.lean](PrefixCounts.lean), [PrefixReach.lean](PrefixReach.lean) and [PrefixTotal.lean](PrefixTotal.lean) prove the individual cutoff inequality for first meetings in an arbitrary sequence of permutations. [PrefixFuture.lean](PrefixFuture.lean) proves the total and largest reach bounds under saturation. The [commands and scope](../prefix-verify.md#lean-4) distinguish these results from the written classification of equality.

## Width and an unrestricted exponential bound

[ProfileUpper.lean](ProfileUpper.lean) proves `IrvingLeather.RankHistory.strict_upper`, the bound $M(n)\le (581/200)^n$ in the complete strict model, via the first ratio for antichains proved in [RankRatio.lean](RankRatio.lean). This is an end-to-end formal upper bound at all orders. Its base exceeds the best bound in the [literature](../prior-work.md). The stronger result for exchange histories of width at most $n/5$ uses a separate finite computation. See [all seventeen modules and verification scope](../width-verify.md#lean-4).

## Full cuts and the estimate at sixteen

[CutFamily](CutFamily.lean), [GateIdeals](GateIdeals.lean), [CutEquiv](CutEquiv.lean), [GateLines](GateLines.lean) and [GatePath](GatePath.lean) extend [CutLattice](CutLattice.lean). For an order generated by shared lines and a given saturated chain of inclusive pasts, `IrvingLeather.CutLattice.byLines` identifies permitted cuts with sets of steps closed on each changed line. [GateArithmetic](GateArithmetic.lean) proves the price comparisons and numerical assembly given the displayed inequalities. The [verification record](../gates-verify.md#lean-4) specifies the inputs. The unrestricted upper bound of 440,937 uses external results and finite computations beyond these proofs.

## Nested windows

[ChainWindows](ChainWindows.lean), [Episodes](Episodes.lean) and [NestedBounds](NestedBounds.lean) prove link, charging and propagation lemmas for the bound at sixteen. [WindowPrices](WindowPrices.lean) proves the line-length inequalities including the integer payments for all lists with the required total. [WindowFinish](WindowFinish.lean) verifies the numerical deductions from the stated inequalities. [WindowAcceptance](WindowAcceptance.lean) checks the imported statements on the types and data used. See the [build instructions and scope](../windows-verify.md#lean-4). The proof of the unrestricted bound 434,560 still depends on arguments and computations outside Lean.

## Crossing layers

In a fresh directory with the pinned mathlib library path, compile `Meeting`, `ReachHoles`, `CrossingReach`, `CrossingSums`, `BridgePrice` and `BridgeThreshold` in that order. [Build commands and checks](../bridges-verify.md#lean-4) give the exact scope. The proofs include the implication from three or fewer missing partnerships to at most one missing connection per row or column, propagation through a layer whose events meet both halves, the two separate subset sums, and the arithmetic for the induction over powers of two. They do not formalize the finite transfer computation or the complete upper bound for this class.

## Crossings with idle participants

[The partial-crossing checks](../separators-verify.md#lean-4) use `CrossingSums`, `Separator`, `SeparatorIdeals` and `SeparatorBounds` in this order. They identify the pairs of filters over a prescribed choice of crossing events, separate the two sides by sums of squares and verify the local identities, the final charge for proper subsets and the scalar implications of the price ranges. The computations on eight lines and the passage from profiles to the stated upper bound are outside these formal proofs.

## Maximal orders under increasing injections

[IdealInjection](IdealInjection.lean), [CutRigidity](CutRigidity.lean) and [SwapSeparation](SwapSeparation.lean) prove a rigidity criterion for maps of ideal orders, ending with `IrvingLeather.Maximal.Word.rigid_target`. The [proof scope and reproduction commands](../embeddings-verify.md#lean-4) specify the conditions on a nonreturning word of swaps and its full antichains. The examples, asymptotic estimates and correspondence from stable profiles to ideal orders use the written proof.

## Groups of eight

[GroupThreshold](GroupThreshold.lean) derives the threshold equalities, invariance under the paired group changes and the one-step propagation from the strict blocking-pair predicate. [GroupCell](GroupCell.lean), [GroupRow](GroupRow.lean), [GroupColumn](GroupColumn.lean), [GroupMarked](GroupMarked.lean), [GroupOne](GroupOne.lean) and [GroupProduct](GroupProduct.lean) prove the scalar, row, column, product and overlap comparisons under the indicated numerical hypotheses. [GroupPacking](GroupPacking.lean) proves the disjoint replacement inequality at a fixed marking. The [build order and scope](../groups-verify.md#lean-4) distinguish the profile-level statements from numerical implications. The complete extremal theorem, including the use of the external computations, remains a written proof.

## Directed extensions and the bound at sixteen

[DirectedWindows](DirectedWindows.lean) proves the upper-set and end comparisons on selected chains. [DirectedFinish](DirectedFinish.lean) checks the numerical consequences of the four signed combinations and the last case split. See the [verification record](../extensions-verify.md#lean-4) for the build, the negative control and the distinction between formal lemmas and imported mathematical inputs. The unrestricted estimate of 433,339 is computer-assisted. The full conjecture and the exact unrestricted maximum at sixteen remain open.
