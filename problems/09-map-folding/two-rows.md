# Demaine–Morgan verification notes

[Companion note](two-rows.pdf) · [LaTeX](two-rows.tex) · [Source package](two-rows-arxiv.tar.gz) · [Morgan, Chapter 4](https://erikdemaine.org/theses/tmorgan.pdf#page=31) · [Appendix A](https://erikdemaine.org/theses/tmorgan.pdf#page=55)

The target theorem is `ThreeRows.Bounded.Tableau.Deterministic (ThreeRows.Rectangles.atHeight 2)`. It remains unproved in this package. The algorithm and published polynomial bound are due to Erik Demaine and Tom Morgan. This directory records the parts formalized so far.

## Reproduce

Run from this problem directory with Lean 4.19.0, leanc, a C compiler and Python 3.10 or newer. The source package contains the same scripts in `anc/`. Use a fresh output directory.

```sh
python3 check_two_rows.py
sh verify-two-rows.sh .verification/morgan
```

The second command includes the first test. It builds the original modules, checks their LRAT certificates, adds the physical classification and the two-row files, and invokes the separate kernel driver. With a trusted prior build from `verify-grid.sh`, use `GRID_BUILD="$PWD/.verification/parallel" sh verify-two-rows.sh .verification/morgan` to reuse that build. The script compares source files before reuse. Omit the variable for independent reconstruction. The replay checks axiom dependencies of all imported project theorems and rejects admissions. No external Lean package is required.

## Proof boundaries

* [HeightLanguage](lean/HeightLanguage.lean) defines the common row-major language, with east before south and zero for mountain. `three_classification` transports the machine theorem to it. The two-row length is $3n-2$. The three-row length is $5n-3$.
* [MorganTunnels](lean/MorganTunnels.lean) derives the adjacent interval constraints from the two physical matching pages involved at one vertex. [MorganFailure](lean/MorganFailure.lean) rejects the 13-bit example in the note using six forbidden alternations. Its conclusion quantifies over unrestricted physical orders.
* [MorganRays](lean/MorganRays.lean) proves `greedy` for arbitrary signed boundary differences and arbitrary lists of north and south rays. `Gaps` specifies a factorization of the lower list. The proof includes a decomposition into skips and matches and an exchange argument.
* [MorganChart](lean/MorganChart.lean) proves that simultaneous marking stabilizes in at most the number of ports, even on a cyclic grammar. [MorganPorts](lean/MorganPorts.lean) specializes it to edge and leaf tests. [MorganRegions](lean/MorganRegions.lean) supplies a different front end to the same engine, testing event lists and the ray spans. The input contains the alternatives. Both theorems concern finite derivations.
* [MorganUsage](lean/MorganUsage.lean) additionally checks that all child event lists plus the events used at the current step give exactly the prescribed multiset. It proves strict decrease for a nonempty contribution and inheritance of uniqueness. This excludes duplicate or omitted events when the root target lists each event once. It cannot determine which events are geometrically visible.
* [MorganCases](lean/MorganCases.lean) contains small regression tests. [The independent census](check_two_rows.py) compares insertion with permutation enumeration through width four and enumerates all uncrossed orders through width six by insertion. It compares a Python version of the ray scan with exhaustive placements. The Lean theorem covers all list lengths.

## Machine interface

[AdaptiveTable](lean/AdaptiveTable.lean) reuses the auxiliary tape track for earlier table entries. The proof constructs a deterministic, polynomially clocked one-tape machine and proves stationarity by the deadline. [UniformChart](lean/UniformChart.lean) proves `Morgan.Uniform.one_tape` for systems with fixed bounded programs computing port and slot counts, edge tests and child incidence. All four programs have to work uniformly in the input. The proof uses polynomially many previous-bit queries, including negative tests for a missing child. The result holds even for cyclic tables.

[ExplicitChart](lean/ExplicitChart.lean) instantiates those programs on binary tables. Its input is an encoded table. [ChartWord](lean/ChartWord.lean) and [ChartEquivalence](lean/ChartEquivalence.lean) implement serialization and prove both directions of the equivalence with supplied region derivations. The cost of producing those regions from a physical map is outside this theorem.

[TunnelDiagram](lean/TunnelDiagram.lean) proves `ThreeRows.Rectangles.Tunnels.equivalence` in both directions. These diagrams are ordered pairs of endpoints with nonalternation constraints. They still retain the global order. They are distinct from the geometric ray diagrams of Chapter 2.

## Example to check before using the geometric reduction

The minority-edge sequence ENWS with first seam valley folds. [ENWS.lean](lean/ENWS.lean) checks the four tuples and all physical comparisons against `atHeight 2`. For the input `1110101111010` the top-row ranks are 4, 3, 5, 0, 9 and the bottom-row ranks are 1, 2, 6, 7, 8. The [thesis, pp. 20–21](https://erikdemaine.org/theses/tmorgan.pdf#page=20) describes this word as nonfoldable. The independent physical enumeration finds exactly one order with the first seam valley. The ray layout in the note is a written check. This discrepancy concerns the example. It gives no counterexample to polynomial recognition.

## Questions for review

1. In equation (4.1) on page 34, a disjunction can allow a failed edge test at a branching vertex. The proof on page 35 requires the edge test together with the child solutions. We use that conjunction and a distinct leaf case. A singleton can be supplied as a root with no children.
2. In Algorithm 2 on page 55, the cursor must advance after a match. The final upper symbol must match as well, although the index range in (A.1) ends early. At zero boundary differences the scan accepts N/N and rejects NN/NS. These are tests of the pseudocode. They do not refute the theorem.
3. Which local boundary descriptions suffice for a segment glued to infinity, an empty upper segment, and several cuts through the same constrained segment? The local scan carries the left balance through an empty upper list. The physical interpretation must justify when that rule applies.

## Candidate test on physical inputs

[BoundaryParser.lean](lean/BoundaryParser.lean) is a fixed expression on the actual MV word. Its root checks the length and requires each interior vertex to pass the local parity test. It then tries a cut of the doubled boundary. The interval rules, including the free balance on an unbounded side, are in Section 5 of the note. [ChartSyntax.lean](lean/ChartSyntax.lean) compiles these expressions into the uniform machine theorem. Neither a precomputed table nor a witness is part of this candidate's input.

The theorem `Morgan.Boundary.clock` proves deterministic polynomial time for this candidate in the same model as the three-row classification. [BoundaryTarget.lean](lean/BoundaryTarget.lean) proves the port unfolding lemma, excludes malformed lengths and reduces the desired language equality to two implications on well-formed words. Its `exact_target` is an equivalence between proof obligations. It proves neither geometric implication.

### Differential checks

From the problem directory, use a C++17 compiler and Python 3.10 or newer.

```sh
sh boundary/check.sh .verification/physical 10
```

[Physical insertion](boundary/physical.cpp) enumerates every uncrossed order with the first seam valley and writes each realizable sequence of minority directions once. [The interval evaluator](boundary/fast.cpp) uses a bit mask of signed balances. It compares decisions on all compass words against the order enumeration, including words missing from its output. The default limit is eight. The command above extends to ten. The two Python checks through width seven use [a direct interval calculation](boundary/flat.py) and [a sweep of ordered active runs](boundary/sweep.py). The sweep stores an unbounded list and serves only as a small-instance oracle. Each test concerns specific implementations. It does not prove equivalence on all widths.

To sample the actual Lean address, enabling and incidence expressions after a kernel build, use the following commands. Disabled alternatives have no effect and the checker ignores their child bits.

```sh
d="$PWD/.verification/morgan"
python3 -B boundary/queries.py > "$d/questions"
LEAN_PATH="$d/additions:$d/base" lean -j1 --run lean/BoundaryQueries.lean < "$d/questions" > "$d/answers"
python3 -B boundary/queries.py "$d/answers"
```

If reusing a base build, substitute the absolute path of that build for `$d/base`. The expressions query the polynomially sized chart without materializing every row. The Python programs evaluate the same intended recurrence by different means. The Lean polynomial bound concerns the one-tape evaluation specified in the formal development.

## Missing implications

The outstanding theorem is `Morgan.Boundary.marked = ThreeRows.Rectangles.atHeight 2`. An accepting derivation must yield a common order for every physical cell. The converse must give an accepting derivation whenever such an order exists. In particular, the two copies of a marker and the two sides of a turn have to agree after the gluing. A derivation on supplied regions alone cannot enforce that geometric interpretation. The one-tape bound established here does not assert the sharper $O(n^9)$ bound of the thesis.
