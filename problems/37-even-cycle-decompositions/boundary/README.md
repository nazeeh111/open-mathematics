# Boundary conditions for even-cycle decompositions of quartic graphs

**Research checkpoint.** This is a partial answer to [Markström’s question](https://doi.org/10.1016/j.disc.2011.12.007), [Question 4 of Diko and Mazák](https://arxiv.org/html/2611.41240v1#S7). The general problem remains open.

Consider simple triangle-free quartic graphs in which every cut leaving at least three vertices on each side has at least eight edges. The result excludes counterexamples of every even order and every graph containing a square or having girth at least 48. A counterexample in this class would have odd order and girth between 5 and 47.

The proof also gives a weighted criterion for prescribing a connected bipartite part, a version for binary edge weights and a large-girth theorem allowing some smaller cuts. A graph on 33 vertices attains equality in the bound at a square. Its ten simple even cycles are listed in the paper.

[Manuscript](paper.tex) · [Example and independent checks](checks/) · [Proof and credit record](checks/record.md)

Run `python3 -B bundle.py` with Python 3.12 or later and pdfLaTeX on the path. It writes a source archive in a fresh build directory, verifies the extracted files and compiles that copy three times. This checkpoint contains the mathematical arguments. Formal replay and final PDF review are in progress.
