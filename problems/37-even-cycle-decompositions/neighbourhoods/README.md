# Even-cycle decompositions of quartic graphs of girth at least sixteen

**Partial result.** [Markström’s question](https://doi.org/10.1016/j.disc.2011.12.007), [Diko and Mazák, Question 4](https://arxiv.org/html/2611.41240v1#S7), remains open. This theorem has no upper bound on order.

[Paper](paper.pdf) · [LaTeX and ancillary files](arxiv.tar.gz) · [Example](example.tex) · [Checks](checks/) · [Lean 4 coverage](lean/) · [Verification and credit](checks/record.md)

Let G be a finite simple 4-edge-connected 4-regular graph of girth at least 16. Among disjoint connected sets with at least four vertices inside and four outside, count a boundary of four edges twice. Count a boundary of six edges once if its edges meet exactly three outside vertices twice each. If every such packing scores at most five, the graph has a partition into simple even cycles.

This includes graphs with every cut separating two cycles of size at least eight. In that class the [earlier results](../boundary/) and the new girth bound together leave only odd orders and girths from 5 through 15 as candidates. The general problem also allows smaller cuts and packings with larger scores.

The [example](example.tex) has 297,651 vertices and a separating triple. Its girth is exactly 16, and its maximum score is two. It has 11,025 simple even cycles covering the 595,302 edges exactly once. A [short reader](checks/words.py) checks the words and matrices printed in the paper. An [independent traversal](checks/edges.py) reconstructs the graph and uses every edge of the partition.

## Reproduction

Use Python 3.12 or newer, pdfLaTeX and Lean 4.36.0. Run `python3 -B bundle.py` here to build and audit a new source archive and compile the extracted article in three passes. See the [checking instructions](checks/README.md) for the four Python checks and [the formal instructions](lean/README.md) for the two kernel replays.
