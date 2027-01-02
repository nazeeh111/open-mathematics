#!/bin/sh
set -eu
cd "$(dirname "$0")"
out="$(cd .. && pwd)/work/typeset"
mkdir -p "$out"/tex-var "$out"/tex-config "$out"/tex-home
export TEXMFVAR="$out/tex-var" TEXMFCONFIG="$out/tex-config" TEXMFHOME="$out/tex-home"
export SOURCE_DATE_EPOCH=1798675200 FORCE_SOURCE_DATE=1
if [ "$#" -eq 0 ]; then set -- schiffer exterior-maps four-receivers one-or-two power-of-feedback one-wave-menu wall-detail one-sided one-tone second-look two-drives one-current contact-scan main; fi
for doc in "$@"; do
  case "$doc" in
    main) dst=inverse-physics ;;
    contact-scan|one-current|schiffer|exterior-maps|four-receivers|one-or-two|power-of-feedback|one-wave-menu|wall-detail|one-sided|one-tone|second-look|two-drives) dst="$doc" ;;
    *) echo 'Select schiffer, exterior-maps, four-receivers, one-or-two, power-of-feedback, one-wave-menu, wall-detail, one-sided, one-tone, second-look, two-drives, one-current, contact-scan or main' >&2; exit 2 ;;
  esac
  for pass in 1 2 3; do
    pdflatex -no-shell-escape -halt-on-error -file-line-error -interaction=nonstopmode \
      -output-directory="$out" "$doc.tex" >"$out/$doc-pass-$pass.log" || {
        tail -26 "$out/$doc-pass-$pass.log" | cut -c1-188
        exit 1
      }
  done
  if grep -E 'undefined references|Citation .* undefined|LaTeX Error|multiply defined' "$out/$doc.log"; then exit 1; fi
  grep -E 'Overfull|Underfull|Warning|Output written' "$out/$doc.log" | head -38 || true
  cp "$out/$doc.pdf" "$dst.pdf"
done
