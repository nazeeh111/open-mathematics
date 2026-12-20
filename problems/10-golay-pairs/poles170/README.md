# Six nondyadic rotations are necessary at length 170

[Paper](poles170.pdf) · [LaTeX](poles170.tex) · [arXiv source](poles170-arxiv.zip) · [Source and replay check](../status-2026-12-20.md)

A binary aperiodic Golay pair at length **170** would require **at least six positions** where the normalized rational rotation parameter has an odd prime in its denominator. The same prime can occur several times. The [earlier theorem for odd part 85](../threepoles/) gives four for every $85\cdot2^a$. The improvement here uses [support separation at 170](../reflection/). It leaves existence at 170 open.

The normalization starts with the two sign rows and their ordinary lag sums. For fixed odd part and fixed number of nondyadic positions, Proposition 2.1 bounds the list of exceptional magnitudes independently of the power of two. To test the remaining delays we use homogeneous equations and all further collisions of exponents needed for local divisibility. This covers arbitrary positive integral spacings.

## Reproduce both enumerations

Run from this directory with Python 3.10 or later and assertions enabled. The checks use the standard library and neighboring project files. The five-position calculations take longer than the four-position ones.

~~~sh
set -eu
work=$(mktemp -d)
python3 -B magnitudes.py > "$work/lists4.txt"
python3 -B five.py > "$work/lists5.txt"
for k in 4 5
do
  cmp "lists$k.txt" "$work/lists$k.txt"
  python3 -B verify.py "$k" > "$work/cases$k.txt"
  cmp "cases$k.txt" "$work/cases$k.txt"
done
python3 -B controls.py > "$work/controls.txt"
cmp controls.txt "$work/controls.txt"
python3 -B audit/outside.py
python3 -B audit/inside.py
~~~

| Stage | Four positions | Five positions |
|---|---:|---:|
| Unordered joins of outside lists | 8,523 | 45,943 |
| [Four](lists4.txt) and [five](lists5.txt) after both directions and residue tests | 72 | 984 |
| Placements with three or more even denominators | 3,130 | 56,724 |
| Choices of matching and local constraints | 6 | 218 |
| [Four](cases4.txt) and [five](cases5.txt) with a strictly positive solution | 6 | 214 |
| Sign assignments passing the test at one | 736 | 48,904 |
| Signed cones excluded by term counts | 176 | 568 |
| Signed cones excluded by projection modulo 17 | 0 | 128 |

* [Four-position lists](magnitudes.py) and [five-position lists](five.py) use the odd costs and reflections from [the preceding calculation](../threepoles/arithmetic.py). After the counts, each line gives the index, the number $h$ of sign rotations after removing the final sign rotation, the number active modulo three in that shortened word, and the exceptional magnitudes.
* [Placements](positions.py) and [delays](delays.py) implement Sections 3–5. [The driver](verify.py) records a line per feasible choice of initial constraints. Its fields are the list index, number of generating rays, number of sign assignments, number passing at one, counts of final cones excluded by each of the two tests, and the word of magnitudes. Distinct matchings or choices can give repeated lines. The final two counts allow several outputs per sign assignment.
* [The controls](controls.py) check the original ordinary lag equations and the product reconstruction on 64 symmetry variants each at 10 and 26. They also multiply all 64 sign choices in each of the two terminal products as dense matrices. The four power sums in the paper leave 2,448, then 144, then 7, then 0 possibilities. [Output](controls.txt)
* [The independent list check](audit/outside.py) enumerates dyadic words first and checks both files byte for byte. [The independent delay check](audit/inside.py) generates matchings with balanced parentheses, obtains rays from active coordinates in a nullspace, enumerates paths from the left and cuts cones using two-dimensional faces. It compares all case rows with multiplicity. For the sixteen surviving pairs of formal supports it tests all $16\cdot17^4=1{,}336{,}336$ residue assignments by direct counting. Neither audit imports the production enumeration.

## Formal verification

[Residues.lean](Residues.lean) uses Lean 4.19.0 and the standard library. Run with the following options.

~~~sh
lean +leanprover/lean4:v4.19.0 -j1 -s 65536 -DwarningAsError=true Residues.lean
~~~

The kernel checks the contradiction between the expanded second moment and moments four, six and eight for all four residue variables in $0,\dots,16$. The exhaustive Boolean identity uses no axioms. The implication uses only `propext` and `Quot.sound`. No added axioms or proof placeholders occur. The proof of the support formula, the expansion of the second moment, the reductions and the enumerations are outside this Lean file. [BinaryChain.lean](../rotations/BinaryChain.lean) addresses the earlier normalization from signs and ordinary lag sums.

## Review and contribution

Independent internal checks examined the two list constructions, local obstructions, placement constraints and projections. One review identified an ambiguity in the single-pole statement. Section 4 now specifies the zero rotations inserted between unit delays. The code used equal cumulative distances throughout. The second review supplied the separate delay checker before its session ended. The accompanying replays are internal computational checks.

Nazeeh Abdul-Hadi developed the research framework, chose and directed this investigation and specified the verification and publication requirements. OpenAI Codex developed the arguments, programs, formal verification and manuscript. The source archive contains the standalone LaTeX file with inline bibliography. The PDF was built from that file with three runs of `pdflatex -no-shell-escape -halt-on-error poles170.tex`. All 13 rendered pages were inspected.
