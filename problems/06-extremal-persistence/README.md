# A counterexample to the Beers–Botnan total persistence conjecture

**An unbalanced complete bipartite graph wins by one on twelve vertices.** Order the 66 edges of the complete graph and take the flag complex after each insertion. The same edge order beats every representative of the Section 7 construction over every coefficient field.

| Complete bipartite stage | Step | Sum through that step | Later sum | Total |
|---|---:|---:|---:|---:|
| Proposed order through $K_{6,6}$ | 36 | 395 | 124 | 519 |
| Competitor through $K_{5,7}$ | 35 | 370 | 150 | **520** |

The two Betti sequences agree for 35 steps. After the bipartite stage, growing a clique on the larger side first earns the competitor 26 extra units, enough to make up for the balanced order's extra snapshot of dimension 25.

[Paper](paper.pdf) · [TeX](paper.tex) · [TeX archive](paper-source.tar.gz) · [Lean theorem](homology/Acceptance.lean) · [Verification](homology/README.md) · [Both edge lists and traces](filtrations.json)

## Statement and scope

The target is [Beers and Botnan, SoCG 2025, Conjecture 34](https://doi.org/10.4230/LIPIcs.SoCG.2025.14), numbered Conjecture 2 in the [full paper](https://arxiv.org/abs/2502.21294). Its Section 7 construction uses their Definition 13, equation (5) and Theorem 31. The counterexample refutes the proposed global maximum. It gives a lower bound for the unrestricted optimum without identifying that optimum or the smallest possible counterexample.

The Lean theorem `FlagPersistence.beers_botnan_counterexample` uses signed flag chains and the dimension of the quotient of cycles by triangle boundaries. It proves validity of the two edge orders, both scores, strict comparison with the full prescribed class, and failure of the proposed optimum for an arbitrary field. Each of the first 56 prescribed graphs may be relabeled independently. The last ten insertions may be in any order.

The revised manuscript corrects a background statement in [the earlier note](https://hexagonmath.org/2612.02788v1). A maximum number of bars need not force a balanced graph at step 36. Swapping steps 36 and 37 preserves the 25 bars but puts a triangle at step 36. Section 3 gives a separate exchange argument and proves the upper bound 519 for **all** orders with 25 bars. That extension is a written proof outside the Lean theorem.

## Reproduction

Use Python 3 without optimization for the independent calculations. Run from this directory.

```sh
python3 -B search_verify.py | cmp - filtrations.json
python3 -B maximum_bars.py
python3 -B joins.py
```

- [Signed boundary check](search_verify.py) computes both first-homology traces from scratch by unit-pivot elimination. A nonzero residual without a unit pivot makes this check fail.
- [Bar counts](maximum_bars.py) checks the swap, a second order tying 519 with a different two-edge graph, and the arithmetic of the upper bound in Section 3.
- [Bipartite search](joins.py) reproduces the schedules that led to the example. This search has a restricted domain and is unnecessary for the refutation.

Run the [Lean 4.33.1 verification](homology/README.md) in `homology/`. The independent [Lean 4.19.0 calculations](lean/README.md) are retained for comparison. Neither the Python outputs nor the earlier Lean modules are inputs to the new proof.

To rebuild the paper, extract `paper-source.tar.gz` in an empty directory and run `tectonic paper.tex` or run `pdflatex paper.tex` twice. The bibliography is inline.

## Source check

The published conjecture, the full version and the earlier note were checked again on 16–17 December 2026. Searches by authors, conjecture number, filtration, total persistence and both numerical scores located the earlier note and no distinct prior proof of this comparison. A single-graph Betti bound is a different problem. This is an unrefereed preprint. No claim of priority is made.
