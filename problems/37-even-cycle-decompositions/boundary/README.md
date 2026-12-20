# Cyclic edge cuts and even-cycle decompositions of quartic graphs

**Partial result.** [Markström’s question](https://doi.org/10.1016/j.disc.2011.12.007), [Question 4 of Diko and Mazák](https://arxiv.org/html/2611.41240v1#S7), remains open.

Let `l` be the shortest even cycle length in a finite simple triangle-free quartic graph. If every edge cut separating two cycles has at least `l + 4` edges, the graph splits into two bipartite graphs of even degrees. Decomposing each of them gives a partition into simple even cycles. There is no order bound.

| Shortest even cycle | Sufficient size of every cut separating two cycles |
|---|---|
| 4 | At least 8 edges |
| 6 | At least 10 edges |
| 8 | At least 12 edges |
| `l` | At least `l + 4` edges |

The large-girth theorem gives a different sufficient condition. For example, every 4-vertex-connected quartic graph of girth at least 48 without a nontrivial four-edge cut has an even-cycle decomposition. In the class with every cut separating two cycles of size at least eight, any counterexample would have odd order and girth between 5 and 47.

The unrestricted question allows smaller cuts. In particular, it includes graphs with nontrivial cuts of size four or six. Even for larger cuts the sufficient bounds above can fail. The [33-vertex example](checks/graph33.json) attains equality in the square calculation and has a partition into ten simple even cycles.

[Main source](paper.tex) · [Checks](checks/) · [Lean 4 coverage](lean/) · [Verification and credit](checks/record.md)

The source is complete. Independent kernel replay and the visual check of the PDF are in progress.

## Reproduction

Run `python3 -B bundle.py` with Python 3.12 or later and pdfLaTeX on the path. It makes a fresh archive, verifies the extracted source and runs pdfLaTeX three times on that copy. The archive contains the ancillary verification files including the shared Lean modules. See [the verification instructions](checks/README.md) for the two independent small-cut checks and the signed tests.
