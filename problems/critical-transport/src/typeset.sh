#!/bin/sh
set -eu
mkdir -p tmp/pdfs/cache output/pdf
cd paper
export TEXMFVAR="$PWD/../tmp/pdfs/cache"
for name in "$@"; do
case "$name" in main|continuum|onearc|ordered|slopes|laws|length|order|stability|signs|layers|ratio|edge) ;; *) exit 2;; esac
for pass in 1 2 3; do
 pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=../tmp/pdfs "$name.tex" > "../tmp/pdfs/$name-build.log" 2>&1 || { tail -20 "../tmp/pdfs/$name-build.log"; exit 1; }
done
if grep -E 'Overfull|undefined|LaTeX Warning' "../tmp/pdfs/$name-build.log"; then exit 1; fi
grep -E 'Overfull|undefined|LaTeX Warning|Output written' "../tmp/pdfs/$name-build.log" || true
done
