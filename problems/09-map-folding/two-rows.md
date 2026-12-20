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

## Questions for review

1. In equation (4.1) on page 34, a disjunction can allow a failed edge test at a branching vertex. The proof on page 35 requires the edge test together with the child solutions. We use that conjunction and a distinct leaf case. A singleton can be supplied as a root with no children.
2. In Algorithm 2 on page 55, the cursor must advance after a match. The final upper symbol must match as well, although the index range in (A.1) ends early. At zero boundary differences the scan accepts N/N and rejects NN/NS. These are tests of the pseudocode. They do not refute the theorem.
3. Which local boundary descriptions suffice for a segment glued to infinity, an empty upper segment, and several cuts through the same constrained segment? The local scan carries the left balance through an empty upper list. The physical interpretation must justify when that rule applies.

## Missing implications

A map-to-region compiler must produce the admissible gluings and their children, enforce the omitted exterior edge, and assign the correct boundary differences. Soundness must reconstruct one global layer order. Completeness must decompose every relevant fold into such pieces. Simply supplying event lists does not establish either implication. For example, a constant compiler with a successful empty root ignores the distinction between the two-by-two words `0000` and `1000`. Their numbers of orders are zero and one.

For $s$ states and at most $m$ alternatives per state of arity at most two, `table_bound` charges at most $s+s^2(1+3m)$ table visits. At $s,m=O(n^4)$ this permits $O(n^{12})$ visits. This synchronous evaluator does not reproduce the thesis's sharper memoization bound. The charge omits generation, local tests, the root check and tape costs. The deterministic one-tape theorem still requires a uniform compiler and evaluator, with a bound on their full execution.
