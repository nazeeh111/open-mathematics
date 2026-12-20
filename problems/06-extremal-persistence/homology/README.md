# Lean verification of the persistence counterexample

[Acceptance.lean](Acceptance.lean) is a downstream client of the proof. Its theorem `FlagPersistence.beers_botnan_counterexample` has just a coefficient type and its field structure as parameters. In words, the prescribed class is nonempty, the displayed competitor is an edge permutation of total 520, every prescribed order has total 519, and no such order dominates every edge permutation.

## Rebuild and audit

Use a Lean installation managed by Elan with the pinned [toolchain](lean-toolchain) available. In this directory, use the committed [Lake manifest](lake-manifest.json). It fixes mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
lake exe cache get
./check.sh
lake env python3 crosscheck.py
```

The cache supplies library artifacts. The eight local modules are compiled from source, one at a time, into a new `.lake/replay.*` directory with warnings treated as errors. This avoids reusing an earlier local proof. The script then runs `leanchecker --fresh --verbose Acceptance` there. It replays the declarations, including imports, in an empty Lean kernel environment. This uses the Lean kernel a second time. It is not a separate kernel implementation. The reductions in `Scores` and the replay are the expensive steps.

The acceptance module prints dependencies and rejects any transitive axiom beyond `propext`, `Classical.choice` and `Quot.sound`. The concrete comparisons use `decide +kernel`. The [data check](crosscheck.py) generates a separate client from [filtrations.json](../filtrations.json) and checks both edge permutations in order, all 132 nonempty Betti numbers and the six partial or total sums. It also requires Lean to reject the competitor score 519. This script accepts the output directory of a particular build as an optional argument.

The [verification transcript](verification.txt) records Lean 4.33.1, the axiom lists, the completed fresh replay and the client checks. The replay was resumed from the completed clean compilation after an interruption. Run `shasum -a 256 -c sources.sha256` in this directory to check the published inputs and paper against the [recorded digests](sources.sha256).

## From the paper to the theorem

| Step | Definition or proof | What is checked |
|---|---|---|
| Edge filtrations | [Orders](Orders.lean) | All 66 increasing pairs, colexicographic cross edges, balanced tuple sequence $(1,1),(4,4),(5,5)$ and the competitor's two growth steps. The source labels vertices from 1, Lean from 0. |
| Homology | [FlagHomology](FlagHomology.lean) | Chain space on present edges, signed endpoint map, all increasing triples with their three edges, and actual quotient dimension. The maps in degrees 1 and 2 are unchanged by reduced homology. |
| Rank | [UnitRank](UnitRank.lean) | A successful signed-mask elimination preserves the span or increases dimension by one. All nonzero pivots are $1$ or $-1$, including in characteristic two. |
| Trace | [RankTrace](RankTrace.lean) | Each step inserts the correct generators for the three ranks. Rank–nullity yields the Betti number of that flag complex. |
| Computation | [Scores](Scores.lean) | Both complete checker traces are proved equal to their stated lists. Every entry feeds the sum. |
| Relabeling | [Relabel](Relabel.lean) | The signed change of vertex labels preserves dimension. A cone vertex makes every cycle a boundary. |
| Class of orders | [Extremal](Extremal.lean) | At every step through 56 the snapshot may be independently isomorphic to the prescription. Each missing edge at step 56 makes a cone vertex, so every completion has the same trace. |
| Refutation | [Acceptance](Acceptance.lean) | The field-independent inequalities imply the negation of the twelve-vertex instance even if the proposed representative may depend on the field. |

The primary source [defines the score in terms of filtration steps and gives the proposed class](https://doi.org/10.4230/LIPIcs.SoCG.2025.14). A single vertex count disproves the universal claim. The formal proof uses no theorem about which orders maximize bar count. It does not classify the unrestricted optimizers or prove the additional maximum-bar result in Section 3 of the revised paper.

## Independent checks

A separate adversarial review recomputed the filtered signed boundary reductions over the rationals and fields of orders 2, 3, 5, 7 and 101. It found 25 and 24 positive-length bars respectively, with the last deaths at step 57. It also exposed the false implication about maximum bar count in the earlier text. [The two counterchecks](../maximum_bars.py) reproduce the affected orders. These checks are diagnostic. The all-field assertion follows from the Lean proof.

## Publication record

The eight Lean sources, checker and verification transcript are unchanged from [the proof commit](https://github.com/nazeeh111/open-mathematics/commit/5c3d3f8e8fd305c3ff8ced7deba9fc7e56ee86f0). The three manuscript checksums in the manifest track the typeset GitHub edition. The preprint edition includes the following paragraph immediately before the bibliography. It records the research tools used to produce this work.

~~~tex
\paragraph{Research tools.}
OpenAI Codex contributed substantially to the discovery of the
example, development of the proofs, computational checks, Lean
formalization and preparation of this manuscript.
~~~
