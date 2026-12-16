# Lean verification scope

`SmallCases.lean` proves the exact maximum for one participant per side and for two participants per side. The first case admits just one matching. In the second case the two men have opposite first choices, and the two women each prefer the man whose first choice is the other woman. The proof checks that both bijections are stable and uses the factorial bound to certify maximality.

For four participants per side, `four_lower` gives an explicit rank profile and ten distinct stable bijections. Lean exhausts the sixteen possible blocking pairs for each proposed matching and checks the ten functions are pairwise distinct. This proves the construction lower bound at size four.

Two lemmas work for any size. `factorial_upper` bounds the maximum by the number of bijections. `certificate_lower` bounds it below by the cardinality of any finite set of stable matchings at one profile. Distinctness is built into the finite set. The file does not formalize the upper bound of 10 at size four, a classification at size eight, or the conjecture for arbitrary powers of two.

The standalone file reproduces the finite rank-permutation model and the definitions of stability, maximum and recurrence from the [upstream stable-marriage module](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjecturesForMathlib/Combinatorics/StableMarriage.lean) and [conjecture statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Paper/IrvingLeatherStableMatchings.lean). This permits checking under Lean 4.19.0 with mathlib v4.19.0. Integration against the current Formal Conjectures toolchain is unverified.

From this directory with elan installed, run the following commands.

```sh
lake update
lake exe cache get
lake env lean SmallCases.lean
```

The calculation was checked against the pinned mathlib revision in an existing Lean 4.19.0 package cache. All five printed axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`.

## Boundary recurrence

`BoundaryGluing.lean` proves the aligned-sum identity for a finite child-state space, a complement bijection exchanging the empty and full states, and a child weight equal to one at the empty state. The parent weight multiplies its two child weights away from the full state. `gluing` accounts for the two exceptional summands exactly. When the child aligned sum is the parent full-state weight, `recurrence` derives the integer identity giving the Irving–Leather recurrence. `straightenPairs` verifies domination term by term for nonnegative expansion weights given two block perfect matchings.

Run `lake env lean BoundaryGluing.lean`. All three axiom audits list only `propext`, `Classical.choice` and `Quot.sound`. The interpretation of these abstract weights as recursively split schedule counts and the induction up the tree are given in the mathematical argument.

## Pair alignment for arbitrary wiring

`PairWiring.lean` starts with an arbitrary permutation of the leaves of two-leaf blocks. For every set of blocks, its twice-as-many wired leaves land in its neighboring blocks, each of capacity two. Hall's theorem therefore gives a bijection of blocks, each joined by an original wire. The theorem `domination` shows that duplicating this bijection preserves each feasible red–blue demand. The same bijection works for every finite family of demands and every assignment of nonnegative weights in an ordered additive commutative monoid. This includes natural, integer, rational and real weights.

Run `lake env lean PairWiring.lean`. Both printed axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. This proof supplies the single-level alignment step directly from the leaf permutation. Iterating it for nested color rewards still requires the weight expansion and collapse argument in the research note.

[Order-eight quadrant formalization](Quadrant.md) gives the fixed-participant-set theorem and the 268/260 bound from the classified local counts.

[External size-four proof and independent exact replay](ExternalFour.md) records the separate Lean 4.33.1 kernel verification of the unrestricted equality M(4)=10 and its axiom audit.

[Compressed-rank synchronization](Synchronized.md) records the kernel-checked chronological rank and endpoint-degree implications and their combinatorial hypotheses.

[The four-swap cut identity](FourCut.md) verifies the cardinality and support arithmetic of the unrestricted upper-bound argument.

[Missing-factor arithmetic](MissingFactors.md) proves the opposite-bin equalities, triple totals and exact capacity test.

[Higher-power component bounds](ComponentPowers.md) verifies the recurrence and component-product inequalities for every power from sixteen onward.

[Cut lattice](CutLattice.md) verifies the meet and the unique earliest full cut in a finite participant-chain poset.

[Order-ideal count](CutCount.md) verifies the 25 ceiling from the join-irreducible size, width and incomparability-degree bounds.

[Forced cut interval](ForcedCut.md) proves the isomorphism of the surviving principal ideal interval with the ideals on the remaining coordinates.

## Order eight and marked intervals

The standalone [kernel checks](Marked/Check.lean) use Lean 4.33.1 and Std alone, separately from the older mathlib project. The [data generator](Marked/generate.py) reads the eight-person witness and final comparisons. It checks that the rankings have the claimed XOR form. The Lean predicate requires eight entries covering all eight women, then tests blocking by man i with the partner of every man j. The kernel checks 268 rows, no duplicates, every stability test, the 59 final strict comparisons and two general arithmetic lemmas. [Acceptance file](Marked/Accept.lean). The axiom audits reported only propext and Quot.sound among the dependencies. No native evaluation or additional axiom is used.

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

## Full layers of even cycles

[CommonRounds.lean](CommonRounds.lean) proves that, for complementary ranks at any order, stable matchings in the complete preference model are equivalent to nested threshold sets invariant under successive relative permutations. It derives the equality of cardinalities. [LayerTransfer.lean](LayerTransfer.lean) gives the weighted recurrence on finite traces, monotonicity, equality propagation, local exclusion rules and the polynomial expansion. [EvenLayer.lean](EvenLayer.lean) checks the nesting and cut-size arguments, the switch and the boundary counts. The [commands and scope](../rounds-verify.md#lean-4) explain which steps rely on the written proof and C++ enumeration.
