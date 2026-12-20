# Formal coverage

These files use Lean 4.36.0 and `Std`. They verify discrete parts of the proof. The theorem for graphs of girth at least 16 remains a mathematical proof in the paper.

* [Region.lean](Region.lean) defines the levels by their length intervals and proves existence, monotonicity, and the permissions for losing one or several levels. It checks the boundary calculation with missing edges, the first two ball bounds and the induction giving growth by a factor of at least 5/2.
* [Transfer.lean](Transfer.lean) counts the two switched bits at each outside vertex. With five fixed zeros, positive gain requires every other edge to have bit one and a different fixed zero available for each. With six fixed zeros there is no gain. Other theorems cover the repeated visit, the small connected pieces, the matching of exits, the closing length and the surviving mark.
* [Small.lean](Small.lean) checks the integer implications in the small-set calculation, including the successive bounds on the contacts and order, the unicyclic and tree cases, and degree estimates in the dense case. The degree restrictions supplied by the Moore bounds and graph-derived inequalities are inputs.
* [Estimates.lean](Estimates.lean) compares integer powers and products after clearing denominators. It checks the rational evaluations of the Moore and walk bounds, the deletion margins and the exponential comparisons at the required endpoints. It uses ordinary kernel reduction.
* [Inspect.lean](Inspect.lean) prints the axioms of all 55 named theorems. The only principles occurring are `propext`, `Classical.choice` and `Quot.sound`. There are no admissions or new axioms.

The derivation of the graph hypotheses, construction and suppression of the cycle, application of the signed theorem, real-variable arguments and graph example are outside this formal coverage.

## Reproduction

Run in this directory, or in `anc/neighbourhoods/lean` after unpacking the source archive.

```sh
sh verify.sh
```

This compiles the five modules with warnings as errors, checks the number of declarations inspected and replays each module in Lean's `leanchecker`. It prints the build directory.

With compatible `leanexport` and `nanoda_bin` programs on the path, replace BUILD with that directory.

```sh
python3 -B recheck.py BUILD
```

This independently checks the named declarations with their dependencies and rejects any axiom outside the three listed above. After a successful check it removes that module's temporary export. To resume, append only the modules still needed, for instance `Small Estimates`.
