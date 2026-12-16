# Stable matchings on sixteen couples with layers of even cycles

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Self-contained arXiv source](arxiv.tar.gz) · [Proof checks and attribution](../rounds-verify.md)

The maximum is 195,472 among sixteen-couple profiles admitting a complete sequence of rotations in full layers of even cycles. Equality holds exactly for the binary histories. This includes the sharp bound for every ordering of the translations of a group of order sixteen. Proposition 2.6 gives a criterion for binary translation histories at every power of two. The unrestricted maximum at sixteen remains open.

The archive contains only paper.tex, including the references and numerical table. Extract into an empty directory and run this command three times with TeX Live.

~~~sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error paper.tex
~~~

The two clean builds used TeX Live 2026, SOURCE_DATE_EPOCH=1797397200 and FORCE_SOURCE_DATE=1 in separate extractions. The final logs had no warnings or box defects. Both builds produced identical 16-page PDFs. Every rendered page was inspected. The PDF SHA-256 is c179d2d34958997c3ad2a809d66279c09891cd4b7885b22a7ba450f0a1bfccb1.

The numerical supplement is pinned to [revision dd5236f](https://github.com/nazeeh111/open-mathematics/tree/dd5236fc9c397c960031f58fe3fa2a5bfb44b62c/problems/irving-leather-power-of-two). The [current verification note](../rounds-verify.md) also describes the Lean equivalence for complementary ranks.
