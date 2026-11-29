# A counterexample to the Beers–Botnan total persistence conjecture

Nazeeh Abdul-Hadi selected Beers–Botnan's unrestricted degree-one conjecture for investigation, developed the research framework and specified the verification requirements. OpenAI Codex constructed the counterexample, derived the proof, implemented the checks and drafted the paper.

On twelve vertices the filtration through the unbalanced complete bipartite graph beats the Section 7 construction by one unit over every coefficient field. Each of the 66 steps adds exactly one edge, and each snapshot contributes its flag complex's first Betti number.

| Pivot | Steps through the pivot | Sum through the pivot | Sum after the pivot | Total |
|---|---:|---:|---:|---:|
| Section 7, balanced 6 + 6 | 36 | 395 | 124 | 519 |
| Counterexample, 5 + 7 | 35 | 370 | 150 | **520** |

Read the [two-page proof](paper.pdf) or its [LaTeX source](paper.tex). Theorem 31 of Beers–Botnan identifies the balanced reference filtration. The argument evaluates both filtrations by graph cycle rank until the pivot and by the product of reduced component counts afterward. The unrestricted optimum on twelve vertices and the smallest order of a counterexample remain undetermined by this proof.

## Reproduce

From this directory, use Python 3 with its standard library. The first command emits both complete edge orders and both Betti sequences as JSON. The [reference output](filtrations.json) records the expected 132 nonempty snapshots. The second reproduces the bipartite search that suggested the example.

```sh
python3 search_verify.py
python3 joins.py
```

The first calculation enumerates all triangle boundaries as signed integer rows in the edge basis, applies unit-pivot elimination and checks that the residual vanishes. Each pivot survives passage to every field. Together with the component counts this gives the degree-one Betti number for each snapshot independently of the join formula. The empty and complete graphs both contribute zero. The search script enumerates partition sizes and clique-growth schedules. The disproof needs only the exhibited pair.

The [Lean files](lean/) kernel-check both complete signed boundary traces and the strict score comparison; see [verification scope](lean/README.md) for commands and the boundary of the formal result. Compile the standalone manuscript with `tectonic paper.tex` or a standard PDFLaTeX installation.

## Source and status check

Checked on November 29, 2026, before investigating and again before publication. The published target is Conjecture 34 in Section 8 about the constructions of Section 7. In the full version it is Conjecture 2. The earlier restricted optimum requires a maximum number of bars. Searches by paper title, authors, conjecture numbers, total persistence, unbalanced bipartite filtrations, counterexamples and the two exact scores located no earlier resolution of this precise conjecture. This records the search outcome without asserting priority. [SoCG paper](https://doi.org/10.4230/LIPIcs.SoCG.2025.14) · [arXiv version history](https://arxiv.org/abs/2502.21294)

A formalization indexed under the same preprint concerns a single graph's Betti bound. Its statement has no edge order or sum over filtration steps. [Formalization record](https://lefttosolve.com/p/arxiv-2502.21294)

This repository hosts an unrefereed manuscript. The contribution statement names the tool and its role in accordance with [arXiv's guidance on significant AI use](https://info.arxiv.org/help/moderation/index.html).
