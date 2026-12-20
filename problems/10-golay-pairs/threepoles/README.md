# Four nondyadic rotations are necessary at odd part 85

[Paper](threepoles.pdf) · [LaTeX](threepoles.tex) · [Self-contained arXiv source](threepoles-arxiv.zip) · [Source check](../status-2026-12-20.md)

For **every** length $85\cdot2^a$, including 170, at least four positions in the normalized rational rotation list of a binary aperiodic Golay pair must have reduced denominators divisible by an odd prime. Count positions even when a prime or a value repeats. This raises the [previous lower bound](../rotations/) from three to four. There is no limit on the number of ordinary rotations, the exponent of two or the individual delays. Existence at 170 remains open.

Theorem 2.2 also works at other lengths. At an odd prime, suppose exactly two denominators have valuation one and just one rotation between them is singular modulo that prime. If there are singular rotations on both outer sides, the interior norm cannot have valuation one. If its valuation is at least two, it forces two reflections. The theorem gives the latter test for arbitrary pole orders whose sum is at most the interior valuation.

## Reproduction

Use Python 3.10 or later from this directory with assertions enabled. Only the standard library and the neighboring project modules are needed.

~~~sh
set -eu
work=$(mktemp -d)
python3 -B arithmetic.py > "$work/words.txt"
cmp words.txt "$work/words.txt"
python3 -B core.py > "$work/products.txt"
cmp products.txt "$work/products.txt"
python3 -B controls.py > "$work/controls.txt"
cmp controls.txt "$work/controls.txt"
~~~

* [Arithmetic](arithmetic.py) enumerates 40 triples of magnitudes, then 30 lists passing both directional tests. Reduction modulo three and the necessary residue reflections leave [19 lists](words.txt). Each line after the counts gives the index, the offset $h$, the number of parameters active modulo three minus $a$, and the ordered exceptional magnitudes.
* [Products](core.py) recomputes these lists and the [coefficient bounds](products.txt). The data after the colon give the multiplicity, weight, singleton bound, odd multiplier and distance bound. The smaller bound applies. With the indicated formal delays no base-five digit exceeds four, so the calculation treats all delays allowed by the reflections, including further coincidences after specialization.
* [Controls](controls.py) checks the original nonwrapping lag sums, extracts and multiplies the full signed rational lists, and tests the restrictions on [373 binary pairs](controls.txt). They include all pairs normalized at the two initial signs at lengths 10 and 20, the 64 symmetry variants of the length-26 seed, and five products at 52, 100 and 104. The seeds are from [Borwein and Ferguson, Theorem 1.2](https://www.norbertwiener.umd.edu/crowds/documents/borwein_ferguson.pdf). At 26 the two poles at 37 have an interior singularity of multiplicity two. Flipping the initial sign of one row in one example at each length is rejected.

The paper proves the finite bounds and the divisions for arbitrary delays. Its two earlier inputs are [the lower bound of three](../rotations/rotations.pdf) and the [one-site theorem](../chains/chains.pdf). Two separate Codex reviews examined the proof. The first reconstructed the lists and 348 five-rotation products with independent variables. It corrected the tabulated upper bound for index 11 at $k=1$ to $39/2$. The second checked the divisions, including coincident exponents and reordering the two sides at index 2, and clarified the integrality hypothesis. These are internal checks.

## Lean 4

Use Lean 4.19.0 with [Mathlib at the tested revision](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). Set MATHLIB to a built checkout and start here.

~~~sh
set -eu
src="$PWD"
cd "$MATHLIB"
deps=$(lake env printenv LEAN_PATH | python3 -c 'from pathlib import Path; import sys; print(":".join(str(Path(p).resolve()) for p in input().split(":") if p))')
cd "$src"
LEAN_PATH="$deps" lean +leanprover/lean4:v4.19.0 -j1 -s 65536 -DwarningAsError=true Obstruction.lean
~~~

[Obstruction.lean](Obstruction.lean) proves the rotation identity and the contradiction for two simple poles given the endpoint conditions in Theorem 2.2. The endpoint conditions are explicit hypotheses in the general algebraic lemma. The manuscript proves them for the rotations. The printed axiom sets use only `propext`, `Classical.choice` and `Quot.sound`. There are no proof placeholders or added axioms. The [existing normalization theorem](../rotations/BinaryChain.lean) starts at the original sign and lag predicates. The passage between these formal results and the remaining classification and exclusions are outside Lean.

## Manuscript

Extract the zip in an empty folder and run `pdflatex -no-shell-escape -halt-on-error threepoles.tex` three times. The bibliography is inline. The PDF was built from the unpacked file and all 15 rendered pages were inspected.

Nazeeh Abdul-Hadi developed the research framework, chose and directed the investigation and specified verification and publication requirements. OpenAI Codex developed the argument, programs and formal lemmas, ran the computations and prepared the manuscript.
