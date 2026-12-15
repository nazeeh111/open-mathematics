# Meeting times and an upper bound for the number of stable matchings

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Self-contained arXiv source](arxiv.tar.gz) · [Proof checks and Lean scope](../delay-verify.md)

For every positive n, all complete strict profiles have fewer than 2.614^n stable matchings. Theorem 1.1 gives the degree-dependent estimate. Appendix A gives a one-direction branch test with a different set of weights. The preprint includes both tables, the finite tests, and proofs covering all larger indices.

Extract the archive into an empty directory. Run the following command three times with a recent TeX Live installation.

~~~sh
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -file-line-error paper.tex
~~~

Two fresh extractions of the single-file package with TeX Live 2026, SOURCE_DATE_EPOCH=1797310800 and FORCE_SOURCE_DATE=1 produced identical 15-page PDFs. The final logs were clean and all rendered pages were inspected. The PDF SHA-256 is 4358f1949ed647ed7edb1a9631d59ab955e69339eaaec8e0212d508ab78a62ef. The computational supplement is pinned to [revision d9434f3](https://github.com/nazeeh111/open-mathematics/tree/d9434f386a160614b6c41f70fea2bac90f00024e/problems/irving-leather-power-of-two).
