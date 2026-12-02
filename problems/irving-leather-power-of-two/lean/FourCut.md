# Counting the four marked swaps

Let the nonnegative integer functions λ and ρ count the nonempty lower and upper ideals by their exact subsets of the four marked units. They vanish at the empty set and at every singleton. For an allowed set T define the cumulative count to be one empty ideal plus the sum of the counts on subsets of T.

The sum over all marked selections T of the lower cumulative count on the complement times the upper cumulative count on T equals

```text
16 + S(λ) + S(ρ) + ∑_{|D|=2} λ(D) ρ(Dᶜ),
S(f) = ∑_D f(D) + 3 ∑_{|D|=2} f(D) + ∑_{|D|=3} f(D).
```

The 16 choices for the two empty ideals contribute the constant term. When only one side is nonempty, an ideal on D has exactly 2^(4−|D|) compatible marked selections. When both sides are nonempty, both supports contain at least two units. They fit on opposite sides precisely when they are complementary pairs, in which case a single marked selection works.

`FourCut.lean` expands the two finite sums for arbitrary λ and ρ. Kernel evaluation checks the incidence coefficients on all sixteen subsets and all ordered pairs of such subsets. The algebra then collects terms symbolically. In the notation of the [unrestricted cut calculation](../sparse-upper.md), the first sum in S is H−1 and its two corrections are 3q₂+q₃. The theorem `cutUpper` turns an injective encoding of global choices by the marked selection and two local indices into the cardinality bound. The permutation lemma `noSingletonExchange` proves that a move confined to one marked pair is trivial when the first man cannot receive the second man’s current partner. Applied to the first exchange of a nonempty ideal supported on one unit, this yields the exclusion used by the formula. The rotation interpretation, bounds on those functions, and the numerical ceiling require the separate combinatorial and computational arguments.

Run `lake env lean FourCut.lean` in the directory containing the pinned Lean 4.19.0 package.

The local kernel replay exited successfully. The axiom audits for `cutIdentity`, `cutUpper` and `noSingletonExchange` reported only `propext`, `Classical.choice` and `Quot.sound`.
