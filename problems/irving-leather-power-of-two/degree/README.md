# Stable matchings with at most four stable partners per person

[Preprint](paper.pdf) · [LaTeX](paper.tex) · [Submission archive](arxiv.tar.gz) · [Numerical tests, Lean scope and attribution](../degree-verify.md)

For complete strict preferences on n couples, with at most four stable partners for every person on both sides, the count is at most $10^{n/4}$. The paper gives a sharper product for mixed list sizes, proves a pointwise antichain inequality for all real weights at least one, determines equality for the histories and applies the result to doublings. The conjecture for unrestricted larger powers remains open.

Extract the archive in an empty directory. The single source file contains the tables and bibliography. In the reference TeX Live 2026 environment run

~~~sh
set -eu
export SOURCE_DATE_EPOCH=1797483600 FORCE_SOURCE_DATE=1
for i in 1 2 3; do
  pdflatex -halt-on-error -file-line-error -no-shell-escape -interaction=nonstopmode -recorder paper.tex
done
~~~

Two clean extractions produced the same 15-page PDF. Each final page was inspected. The last logs had no warnings, undefined references, missing characters or box diagnostics. SHA-256 of the PDF is `cbe2c3f216e7e29ddf6fbc5e9810d05317712cf673cf8e6f5085c84d66cc871f`. The archive is prepared for submission. No submission or external peer review is claimed.
