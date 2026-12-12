# Lean 4 verification for arc reversal

The [acceptance file](Accept.lean) uses the original finite tournament relation on `Fin n`. An arc reversal changes the two orientations of one unordered pair. A simple directed cycle is the **set of arcs** of a list with distinct vertices, length at least three and a closing arc. The successor of each vertex is determined by that set, so different starting positions count only once. [PathBridge.lean](PathBridge.lean) proves the path identity for this convention, including the correction for the direct arc.

## What is proved

* [Backwards.lean](Backwards.lean) proves strict cycle descent for a shortcut-free arc with a return triangle. It proves existence of a decreasing arc in **every nontransitive tournament having an order with triangle-free backward graph**. Two versions take respectively failure of transitivity and positive cycle count. The argument minimizes the number of backward pairs among admissible orders. If a longest backward arc has no return triangle, exchanging its endpoints in the order removes exactly one backward pair. The original tournament is unchanged. The file also proves descent on the specified cut when its backward arcs are a matching of size at least two.
* [DenseCuts.lean](DenseCuts.lean) proves equivalence of descent with a strictly positive nonnegatively weighted sum of path margins. It recovers a witness in the support of the weights. It also proves the row and column identities for the circulation and the centered bilinear form.
* [Estimates.lean](Estimates.lean) proves the finite directed coarea step, two linearization identities, the numerical derivative bound $244/325$, the sum of backward spans, and the distance inequality.
* [RankGap.lean](RankGap.lean) proves the existence of a cut avoiding given ranks, specializes it to the quadratic chain bound, and proves the arithmetic implication of the one-letter counting inequality.
* [RunMoment.lean](RunMoment.lean) checks the two finite inequalities used in [the companion paper](../../unbounded-shores.md). It proves the second-moment estimate from the per-letter start and end comparisons by two finite Cauchy–Schwarz inequalities. It also proves the first-moment consequence, including the zero-count case. It takes the numerical comparisons as explicit hypotheses. The proof of those comparisons from cycles and the asymptotic estimates remains in the paper.
* [ShortReturns.lean](ShortReturns.lean) gives the three new declarations used with Section 9. If a set meets every length-two or length-three return and two middle vertices remain, the other surviving vertices split into earlier and later sets with all cross arcs forward. The other two results bound the cardinality of a union and the number of word positions covered by two incidences per reserved label and at most one additional mark. Translating a cycle to these positions and proving the asymptotic packing theorem are steps in the written argument.
* [ChainPacking.lean](ChainPacking.lean) checks five finite steps of the [transitive chain argument](../../chain-packing.md). They bound the sum of sorted spans and the total weight from nonempty subsets, account for exceptional crossings, combine the short and long slots, and derive the final numerical contradiction. The ordered relocation maps and inverse counts used to supply the hypotheses are proved in the paper.
* [Splice.lean](Splice.lean) proves the two-bridge and displaced-segment constructions of the [long arc paper](../../long-arcs.md) produce a member of the original set of simple cycles containing the marked arc. The inputs include the directed subpaths remaining after extracting bridge letters, their fresh endpoints, distinctness and the requisite connecting arcs.
* [Intervals.lean](Intervals.lean) verifies the span bounds, one step through the nested intervals, the exponential subset price and the iteration. Its final implication takes the counting inequalities on the actual paths and derives a decreasing arc in the specified set, by the formal path identity. Choosing the cut and supplying the multiplicities, the estimates on available letters and the two end bounds are steps in the paper.

The weighted and numerical lemmas are implications with their hypotheses displayed. Establishing those hypotheses in the analytic and counting arguments is part of the written paper. The complex asymptotics, rectangular decompositions, general separator and dispersed-cut counts, and exhaustive order-twelve computation have **not** been formalized. These files do not prove the unrestricted conjecture.

## Rebuild

Use the [toolchain](lean-toolchain) and the mathlib revision in [lakefile.toml](lakefile.toml). From this directory with elan and network access to mathlib and its cache, use

```sh
lake update
lake exe cache get
lake env sh replay.sh
```

With a matching Lean 4.33.1 toolchain and compiled mathlib plus its dependencies already on `LEAN_PATH`, run `sh replay.sh` directly. This is the route used for the recorded check. The [script](replay.sh) builds the local modules in dependency order into a fresh directory, rejects unexpected output and checks the full [axiom report](axioms.txt). The 40 printed declarations use only `propext`, `Classical.choice` and `Quot.sound`. No challenge declaration, `sorry`, custom axiom or native decision procedure is used here.

## Attribution

The definitions by @LordMike and the path comparison by @zaileron were adapted from the Apache-2.0 sources in [open-math-agents at 9e8d0eb](https://github.com/lefttosolve2/open-math-agents/tree/9e8d0ebeb5162e75324a19e809306f46e0fa937a), specifically the [statement](https://github.com/lefttosolve2/open-math-agents/blob/9e8d0ebeb5162e75324a19e809306f46e0fa937a/statements/opg-adams-conjecture.lean) and [proof of the arc-connectivity-three case](https://github.com/lefttosolve2/open-math-agents/blob/9e8d0ebeb5162e75324a19e809306f46e0fa937a/proofs/opg-adams-conjecture.R3.H1.lean). The adaptations and omissions are identified in the header. See [LICENSE-OMA](LICENSE-OMA). The order criterion is from the earlier [backedge argument](../../backedge-order.md). Nazeeh Abdul-Hadi set the problem and verification criteria. Codex developed the additional proofs and replay checks.
