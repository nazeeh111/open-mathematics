# Meeting times and an upper bound for the number of stable matchings

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Self-contained arXiv source](arxiv.tar.gz) · [Proof checks and Lean scope](../delay-verify.md)

For every positive n, all complete strict profiles have fewer than 2.614^n stable matchings. Theorem 1.1 gives the degree-dependent estimate. Appendix A gives a one-direction branch test with a different set of weights. The preprint includes both tables, the finite tests, and proofs covering all larger indices.

Extract the archive into an empty directory. Run the following command three times with a recent TeX Live installation.

~~~sh
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -file-line-error paper.tex
~~~

The [December 16 revision](https://github.com/nazeeh111/open-mathematics/commit/838c307ba021c853349260bcc22575464cbe36ae) specifies the two reverse indices in Lemma 4.3. The December 17 revision adds the earlier order-eight reference. The current archive contains only paper.tex. Two clean builds from separate extractions with TeX Live 2026, SOURCE_DATE_EPOCH=1797483600 and FORCE_SOURCE_DATE=1 compiled to the same 15-page PDF with clean final logs. All pages were inspected. The PDF SHA-256 is 8321ce676359cd3f2fbcb04d05e596e777c95eb53f7b2548948214e32c0d513d.

The computational supplement is pinned to [revision d9434f3](https://github.com/nazeeh111/open-mathematics/tree/d9434f386a160614b6c41f70fea2bac90f00024e/problems/irving-leather-power-of-two).
