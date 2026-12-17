# Separating triples and even-cycle decompositions of quartic graphs

**Partial answer to [Markström’s question](https://arxiv.org/html/2611.41240v1#S7).** A counterexample must have **at least 31 vertices**. Every simple triangle-free 4-regular graph with edge connectivity at least four on at most 30 vertices has an edge partition into simple even cycles (Theorem 17.4). The cycles may share vertices. The number of cycles is unrestricted.

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Source bundle and ancillary files](arxiv.tar.gz) · [Checks and credit](checks/record.md) · [Replay](checks/README.md) · [Lean 4 coverage](lean/README.md) · [Earlier bound of 26](../README.md) · [Research plan](../../../RESEARCH_PLAN.md#m37)

The question assumes 3-vertex-connectivity. Every cut of a 4-regular graph is even. In a simple quartic graph each shore of a two-edge cut has at least three vertices, so deleting the endpoints on one shore would disconnect the graph. The theorem therefore applies.

## What is proved

| Result | Where to start |
| --- | --- |
| A simple triangle-free quartic graph under the vertex hypothesis admits a partition into balanced simple cycles for **every** binary edge weighting of even total through order 28. Balanced means that the edge weights on the cycle sum to zero modulo two. | [Theorem 21.1](signed.tex) |
| A simple quartic atom of order 18 has the same signed property, even in the presence of triangles. An atom has no cut of size below six with at least two vertices on each shore. | [Contact rules](incidence.tex) and [Theorem 12.1](eighteen.tex) |
| A triangle-free atom with a separating triple decomposes at any order if a complete sequence of splits at separating triples leaves pieces of order at most 15. Both children retain the separating vertices and acquire a triangle on them. | [Theorem 1.1](paper.tex) and [verification](verification.tex) |
| For the question's graphs, splitting along four-edge cuts gives a signed theorem at arbitrary order if the simple atoms have order at most 15 except for one which itself satisfies the signed conclusion. There is also a numerical variant. | [Theorem 20.3](responses.tex) |
| A nonzero coefficient of the linear term in the polynomial counting edge colourings with each colour of even degree suffices for all even signings. A counterexample must have zero coefficient and a multiple of 72 proper four-colourings. | [Theorem 19.1](cumulant.tex) and [Theorem 18.1](colours.tex) |
| An induced cycle whose deletion leaves a connected bipartite graph suffices at any order. | [Theorem 23.1](cycle.tex) and [trees attached to a cycle](unicyclic.tex) |
| A family built on simple 3-edge-connected cubic graphs of chromatic index four has even-cycle decomposition index exactly three, including the earlier 85-vertex example. | [Theorem 22.1 and Corollary 22.2](cubic.tex) |

The finite bound uses the [earlier study](../README.md), the rank estimate, substitutions for small cuts, and special reductions at squares, twins and hexagons. The computation checks positive witnesses on the reduced problems. It does not enumerate all quartic graphs on 30 vertices. See [the proof for cuts](edges29.tex), [squares](square29.tex) and [girth at least five](hex29.tex).

## What remains open

The reductions do not exclude a large atom that fails the signed or routing conditions. There is no general argument that the simple cycles can always be made even in such an atom or after expanding it across cuts. A zero coefficient alone cannot certify a counterexample. [Example 20.5](responses.tex) gives an 18-vertex graph satisfying all the hypotheses with coefficient zero, yet every even signing decomposes. Failure of a two-layer partition is also insufficient, as the 85-vertex example shows.

## Reproduction

From this directory, the following commands check the smaller certificates, check the Lean development and make a fresh archive with its own PDF.

```sh
python3 -B checks/verify.py --small --replay-only
sh lean/verify.sh
python3 -B bundle.py
```

For the full finite proof use the [complete resumable run](checks/README.md#complete-run) and the [earlier verification files](../checks/verification.md). The short run stops the triangle test at order 11. The full run checks it through 15. The [builder](bundle.py) needs Python 3.12 or later and pdfLaTeX. It checks the extracted archive against the source files and compiles the extracted manuscript three times with shell escape disabled. In the extracted archive, run the proof checks from `anc/separators/`. For the digests, run `shasum -a 256 -c anc/SHA256SUMS` at its top level.

This is a research manuscript. The general question is open and the work has not undergone external peer review.
