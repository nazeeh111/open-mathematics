# Antichains in rotation histories and the extremal stable marriages of order eight

[Preprint](paper.pdf) · [Source](paper.tex) · [Self-contained arXiv source package](arxiv.tar.gz) · [Computations and independent review](../weighted-verify.md) · [Lean scope](../lean/README.md)

The 24-page preprint classifies all order-eight maximizers, proves an antichain inequality, and obtains sharp substitution bounds at every power of two. It also characterizes and counts all profiles having the canonical stable lattice. The maximum over other stable lattices at order sixteen remains open.

For the build, extract the archive into a new empty directory. It contains only paper.tex, with the bibliography and tables included. Use standard TeX Live packages with amsart. The following settings reproduce the recorded TeX Live 2026 build.

~~~sh
set -eu
export SOURCE_DATE_EPOCH=1797282000 FORCE_SOURCE_DATE=1
for run in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -recorder -file-line-error paper.tex
done
~~~

The two independent extractions compiled to identical PDF bytes. The final logs had no warnings, undefined references, missing characters or box diagnostics. Each rendered page was inspected. The archive is prepared for submission. No arXiv submission is asserted.

| File | SHA-256 |
|---|---|
| paper.tex | 8b06febf6271ef947e9a7549871ad67baefa2fadfac2d3eb260cb8c9fa5a3d66 |
| paper.pdf | dba4744e951d985a580e300fa62b22ffd1389e5a22d52b2b01e8361539581b46 |
| arxiv.tar.gz | 56582a1e60180e7a498af47a656f8654a71b998e8ef58fd8346b2fbf17f2e5a5 |

The linked [proof revision](https://github.com/nazeeh111/open-mathematics/commit/08978547788cbbd30cfa28ec2dd7986fc5b9adb1) contains the programs, certificate outputs and full mathematical notes.
