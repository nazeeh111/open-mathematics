# Meeting times and an upper bound for the number of stable matchings

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Self-contained arXiv source](arxiv.tar.gz) · [Proof checks and Lean scope](../delay-verify.md)

For every positive n, all complete strict profiles have fewer than 2.614^n stable matchings. Theorem 1.1 gives the degree-dependent estimate. Appendix A gives a one-direction branch test with a different set of weights. The preprint includes both tables, the finite tests, and proofs covering all larger indices.

Extract the archive into an empty directory. Run the following command three times with a recent TeX Live installation.

~~~sh
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -file-line-error paper.tex
~~~

The [December 16 revision](https://github.com/nazeeh111/open-mathematics/commit/838c307ba021c853349260bcc22575464cbe36ae) specifies the two reverse indices in Lemma 4.3. The published 15-page PDF was built with pdfTeX 1.40.25 and has SHA-256 665e49943fdfcb220c76edc0bc8cd15a7654369004d35bbd4221684d8d06a93f. All fifteen rendered pages were inspected. The archive contains just the current paper.tex. Two separate clean builds from it with TeX Live 2026, SOURCE_DATE_EPOCH=1797397200 and FORCE_SOURCE_DATE=1 had clean logs and produced identical PDFs with SHA-256 e9d5b09345fa123a4f40998858b59c0c5d94c8c260468c895f82f2012812b924. The different pdfTeX versions produce different bytes. The extracted text agrees with the published PDF on every page after whitespace removal.

The computational supplement is pinned to [revision d9434f3](https://github.com/nazeeh111/open-mathematics/tree/d9434f386a160614b6c41f70fea2bac90f00024e/problems/irving-leather-power-of-two).
