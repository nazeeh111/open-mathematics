# Small separators and balanced cycle decompositions of quartic graphs

**Markström’s question remains open.** This paper proves two sufficient conditions without an order bound and a construction covering graphs with arbitrarily many small separators.

[Paper](paper.pdf) · [LaTeX and ancillary source archive](arxiv.tar.gz) · [Verification and credit](checks/record.md) · [Lean coverage](lean/README.md) · [Earlier results](../README.md)

## Counting the boundary

Take a set $X$ with at least four vertices on each side. For each vertex outside $X$, count how many neighbours it has in $X$. Divide by two, round up, and add these numbers to get $\sigma(X)$. Each set earns $\max(0,6-\sigma(X))$. Write $\Gamma$ for the largest sum earned by a family of disjoint sets.

**Theorem 1.1.** A finite simple triangle-free 4-edge-connected quartic graph with $\Gamma\le7$ has a partition into balanced simple cycles for every binary edge weighting of even total if its order is even or its girth is at least 48. A balanced cycle has weight sum zero modulo two. Giving every edge weight one yields simple even cycles.

A graph in [Diko and Mazák’s Question 4](https://arxiv.org/html/2611.41240v1#S7) is 4-edge-connected. Every allowed set has at least three outside neighbours by 3-vertex-connectivity. Thus an even-order counterexample, or one of girth at least 48, needs at least three disjoint sets with at most **five outside neighbours** each. At girth 48 or above, a lower bound of twelve on all cuts with a cycle on each side suffices. [Proposition 6.1](example.tex) gives graphs of arbitrarily large girth with $\Gamma$ exactly seven and seven disjoint shores of edge boundary ten.

The [rank proof](rank.tex) controls the extra rank at singleton components by [pairing equal bits](cross.tex). The [resulting estimate](budget.tex) gives a spanning family of paired forms at even order. At odd order, an obstructed weighting would have to agree with unit weights up to switching inside a suitable region. A [cycle chosen in that region](deep.tex) preserves the required separator bound after deleting its edges and suppressing degree-two vertices. [The induced weighting](lift.tex) then contradicts the near-equality conditions.

## When the bound on separators fails

[Theorem 7.1](contact.tex) handles graphs formed by identifying subdivision vertices of quartic pieces in pairs. Two spanning trees and a choice of distinct endpoints for the remaining links allow local kernel vectors to be selected independently at certain pieces. Corollary 7.2 gives a family with both $\Gamma$ and rank deficiency unbounded. The [explicit witnesses](checks/witness/) include partitions on 60, 98, 152 and 304 vertices. The 304-vertex example has nonconstant weights. The [independent reader](checks/replay.py) checks the graph, every cycle, the exact partition and the rank using component equations.

## Scope

The method does not establish the required structure for all graphs. Odd orders of girth below 48 still need an argument for unit weights. At even order or larger girth the remaining cases outside these sufficient conditions include graphs with $\Gamma\ge8$ for which no applicable assembly has been established. No nondecomposable graph satisfying the question is known from this work. The earlier [order bound](../separators/) still excludes all orders up to 30.

The [build script](bundle.py) needs Python 3.12 or later and pdfLaTeX. Run `python3 bundle.py` to create a new directory under `.build/`. It constructs the source bundle, compares each extracted file, compiles the extracted text three times with shell escape disabled and checks the log. See [the mathematical checks](checks/README.md) and [Lean notes](lean/README.md) for replay. This is a research manuscript with partial formal verification. It has not been externally peer reviewed or submitted to arXiv.
