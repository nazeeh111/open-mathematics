# Rank sums of stable matchings at powers of two

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Self-contained arXiv source](arxiv.tar.gz) · [Replay and Lean scope](../rank-verify.md)

The ordinary count is the value at q = 1 of the generating polynomial by the men's total zero-based rank. The paper determines the extremum at powers of two on 0 < q ≤ 1/2 and q ≥ 2, and gives the sharp bound on the first degree where another profile can differ from the canonical coefficients. Section 10 explains the obstruction at q = 1.

Extract the archive into an empty directory and run the following command three times. All references, equations and tables are in paper.tex.

~~~sh
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -file-line-error paper.tex
~~~

Two clean builds from separate extractions with TeX Live 2026, SOURCE_DATE_EPOCH=1797483600 and FORCE_SOURCE_DATE=1 gave the same 22-page PDF with clean final logs. Every page was inspected. The PDF SHA-256 is 9d5a0e409a7df254abbb087905ca718735a52aada3e9952b26907d3378306edf. The computational supplement is pinned at [revision 1740b1d](https://github.com/nazeeh111/open-mathematics/tree/1740b1d8cde2e6f334949b9e02d534edd0198a52/problems/irving-leather-power-of-two).
