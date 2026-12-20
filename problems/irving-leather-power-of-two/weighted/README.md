# Antichains in rotation histories

[Preprint](paper.pdf) · [Source](paper.tex) · [Self-contained arXiv source package](arxiv.tar.gz) · [Computations and a separate review (not by a third party)](../weighted-verify.md) · [Lean scope](../lean/README.md)

The 24-page preprint proves an antichain inequality and obtains sharp substitution bounds at every power of two. It also characterizes and counts all profiles having the canonical stable lattice. The maximum over other stable lattices at order sixteen remains open.

For the build, extract the archive into a new empty directory. It contains only paper.tex, with the bibliography and tables included. Use standard TeX Live packages with amsart. The following settings reproduce the recorded TeX Live 2026 build.

~~~sh
set -eu
export SOURCE_DATE_EPOCH=1797483600 FORCE_SOURCE_DATE=1
for run in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -recorder -file-line-error paper.tex
done
~~~

The two separate extractions compiled to identical PDF bytes. The final logs had no warnings, undefined references, missing characters or box diagnostics. Each rendered page was inspected. The archive is prepared for submission. No arXiv submission is asserted.

| File | SHA-256 |
|---|---|
| paper.tex | da5caa3bd351a681f3369670812fd03ca566f39a5d63bb0ba75868c896bd50e8 |
| paper.pdf | 32047541cf57f5d96aad3257d6772c3d2511b63f1d29b87ab321a3f874771180 |
| arxiv.tar.gz | 522944bf5486785c56d314ef2fadac4ad16abe2c9630cda050880bf466710cb2 |

The linked [proof revision](https://github.com/nazeeh111/open-mathematics/commit/08978547788cbbd30cfa28ec2dd7986fc5b9adb1) contains the programs, certificate outputs and full mathematical notes.
