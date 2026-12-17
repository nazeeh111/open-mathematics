# Stable matchings on eight couples by changes of cut

[PDF](paper.pdf) · [LaTeX](paper.tex) · [Self-contained arXiv source](arxiv.tar.gz) · [Checks, Lean verification scope and contributions](../changes-verify.md)

The preprint gives an alternative proof of the unrestricted bound for complete strict profiles, classifies all six equality cases, and proves simultaneous coefficient inequalities after expanding the antichain polynomial at one. It replaces the earlier large searches with a width-three argument, a potential on complementary pairs and the local table of 55 four-couple words. The unrestricted higher powers remain open.

Extract the archive into an empty directory. It contains only paper.tex, including tables and bibliography. In the TeX Live 2026 reference environment run

~~~sh
set -eu
export SOURCE_DATE_EPOCH=1797483600 FORCE_SOURCE_DATE=1
for i in 1 2 3; do
  pdflatex -halt-on-error -file-line-error -interaction=nonstopmode -no-shell-escape -recorder paper.tex
done
~~~

Two clean extractions compiled to the identical 17-page PDF with SHA-256 `cf361f1cf8268e44b4d92c306b9dbf0b893a3d1ccd967fc21fd1906978d0a555`. The final logs were free of warnings, box diagnostics, missing characters and unresolved references. Every rendered page was inspected. The archive is prepared for submission. The paper is unrefereed and has not been submitted to arXiv.
