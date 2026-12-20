# Small directed cuts and decreasing arc reversals

[Paper](terminal-cuts.pdf) · [LaTeX](terminal-cuts.tex) · [Source and checks](terminal-cuts-arxiv.tar.gz) · [Scope and contributions](reversal-status.md)

**Computer-assisted partial results, 20 December 2026.** Count all simple directed cycles once up to cyclic rotation. In a strong tournament of order at least three either of the following conditions guarantees a single strictly decreasing reversal.

* There is a cut with at least three vertices on each shore and at most seven arcs in one direction.
* A nonempty set of at most seven vertices has at most three external out-neighbors or at most three external in-neighbors.

In particular, in a strong counterexample a three-vertex separator must leave a first and a last strong component with **at least eight vertices each**. Through order 18 a strong counterexample must be four-connected. At arbitrary order every directed cut between nonsingleton shores has at least seven arcs, and equality requires a two-vertex shore. The results include prime tournaments. Larger shores and higher connectivity remain possible.

## Proof and evidence

The two proofs use the [minimum-degree result](minimum-neighborhood.md), [descent across a two-vertex separator](separator-two-complete.md) and the [small-module theorem](module-bound.md) through order seven. The order of the exterior is unrestricted. A terminal is an endpoint of an arc directed back across the cut. Compress paths outside the terminals, retaining the terminals that use a path. A compressed two-cycle contributes when it expands to a simple cycle of length at least three. All signs are for separate single reversals.

| Test | Cases after filtering | Verification |
|---|---:|---|
| [Terminal pairs](terminal-cuts.cpp) | [3,024](terminal-cuts.txt) | A fixed nonempty subset of cut arcs has a negative sum of changes across all exterior assignments. The generator tests certify 2,831 cases directly, 165 with one side constrained and 28 with both sides constrained. In 45 cases the program uses a proper subset. |
| [Small side](separator-side.cpp) | [10,746,970](separator-side.txt) | Each surviving configuration has one arc internal to the side with nonpositive change for every path assignment and negative change for the empty assignment. The [456 parent records](separator-parents.txt) cover all patterns at seven vertices. |

[Orbit counts by a second method](terminal-orbits.py) recover the nine rows of the terminal enumeration by counting fixed orientations. The [control program](terminal-control.cpp) recomputes 4,128 support maxima and 216 direct tests. A separate Codex review checked all 45 proper subsets, independently counted the side types and initial degree assignments, checked 214 five-vertex cases over every state and compared 135 changes to direct cycle counts. It found an omitted minimum order in the abstract and an ambiguity in the bounds used in the order-27 example. Both were corrected. The review did not repeat the two full searches. The proof depends on the finite computations. It has no Lean formalization or external peer review.

## The two prime examples

[Cut data](terminal-basins.txt) · [Predictions and exact totals](separator-side-check.txt) · [Original tournaments](basin-cuts.md)

In both orientations the three root reversals increase the total. At order 18 the minimum directed cut between shores of sizes at least three has size six. Just the induced terminal tournament gives sum **+3**. Accounting for exterior paths gives −299,847,057 in the original orientation and −347,293,410 in the converse. At order 27 the minimum is nine, beyond the seven-arc theorem. The example calculation retains forced links to the other three early terminals and again proves descent of the sum. On each six-vertex end block the one-sided test also finds six fixed arcs. Reversing $24\to22$ changes 190,993,844,628,354 to 168,012,130,144,823. The [labelled checks](separator-side-check.py) and [cut calculations](terminal-basins.py) use actual disjoint path assignments.

## Reproduction

From this directory or the extracted archive's `anc` directory, use Python 3.10 or newer, C++17 and assertions enabled.

```sh
sh cuts-replay.sh controls
sh cuts-replay.sh terminals
sh cuts-replay.sh side
```

The `full` option runs all three stages. The last stage is the longest. Each run writes to a fresh subdirectory and compares its records with the saved data. [Terminal](verify-terminal.py) and [side](verify-side.py) checks also validate the tabulated counts. The article gives the enumeration ranges, coverage argument and integer bounds.

To rebuild the paper here with Python 3.12 or newer and pdfLaTeX, run `python3 -B reversal-bundle.py terminal-cuts --work /tmp/adams-build`. The PDF was compiled from the extracted source bundle. All 12 pages were inspected visually. No arXiv submission has been made.
