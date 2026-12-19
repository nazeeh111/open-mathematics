# Small integral factors and powers of two in the Golay problem at length 170

[Paper](normalization.pdf) · [LaTeX](normalization.tex) · [Self-contained arXiv source](normalization-arxiv.zip) · [Source check](../status-2026-12-19.md)

A product of integral complementary pairs of weights at most nineteen or equal to 34 cannot give a binary Golay pair of length 170 after division by any power of two. This permits arbitrary signed monomial shifts, arbitrary spans and any number of factors. The argument also applies to binary arrays on a box of volume 170.

The original equations require cancellation at **every positive aperiodic lag**. The paper derives the disjoint column of weight 85 and applies the [minimum-energy bound](../energy170/) at five. This limits changes of the column space modulo two during normalization. The last two candidates violate the [one-site theorem](../chains/) after a translation and reversal. A pair outside this product class could still exist.

## Reproduction

Use Python 3.10 or later with assertions enabled. Run from this directory in a checkout containing the neighboring [ternary](../ternary/) and [triple](../triple/) directories. The two native traversals use a C++17 compiler supporting 128-bit integers. Set `CXX` to the compiler path if necessary. No external Python packages are required.

```sh
python3 -B check.py --mode saved
python3 -B audit/counts.py
python3 -B check.py --mode controls
python3 -B check.py --mode full
```

* The saved check reads both weighted lists, tests all stated lags, compares the classes, checks recorded solutions modulo four, rebuilds the two direction lists and reconstructs the exceptional sites. It does not establish exhaustive coverage on its own.
* [The separate count](audit/counts.py) enumerates sign choices on the cited ternary supports, checks the weighted families including their signs and counts admissible assignments by grouping equal degree, weight, tag and scale bounds. It imports the parsing and equivalence routines from `weighted.py`. It counts the search domain independently of the loops in both C++ programs.
* The controls build the two convolution searches and both mask programs. They regenerate every first-return record. They also build signed pairs at lengths ten and twenty-six from catalogue entries, check every ordinary lag, recover their splits, and require both programs to retain the prescribed masks. The unequal exponent cases are exercised at twenty-six.
* The full command additionally regenerates both weighted searches and the complete length-170 traversals. It is the default. All builds occur in a temporary directory.

### Integral factors and the congruence modulo four

[weighted.py](weighted.py) uses [first.cpp](../triple/first.cpp) and [second.cpp](../triple/second.cpp) in temporary copies with just the allowed target weights changed. In [records/weighted](records/weighted/) each filename starts with the number of sites, the number of coefficients of magnitude two, and the number of magnitude three. A line marked `family` or `cone` describes positions as linear functions of the generating rays. There is no search cutoff on the span. The nine extra letters 45 through 53 are the nonaligned patterns in the order of [13-1-0.first](records/weighted/13-1-0.first). The original indices 1 through 44 refer to [pairs.tsv](../ternary/pairs.tsv).

[returns.cpp](returns.cpp) extends a convolution from the low end until the first return to zero. [meet.cc](audit/meet.cc) joins pieces from the two ends at the first site reaching energy ten, or the final site if the entire energy is smaller. The [sorted output](records/returns.txt) contains 240 count records and 884 signed rows.

* A count line gives the letter, reversal flag for the second row, energy, first returns, returns primitive at two, and primitive returns of constant norm.
* A row line gives the letter, reversal flag, energy, primitivity flag and two words. Each character represents its code point minus that of `E`. Low exponents come first. The rows include all energy-eight witnesses and all primitive constant-norm solutions of energies sixteen and twenty.
* Letters 26, 46 and 47 have energy-eight witnesses in both orientations. They are excluded at a change of line only. There remain 196 candidate rows of norm twenty.

### Masks

[The direction list](records/directions.txt) contains one binary polynomial per line in increasing order of exponent, followed by a tag marking membership in the single-letter list. There are 25 single-letter and 65 change polynomials. The union has 77 elements. The 3,145 scaled entries give 3,105 distinct polynomials. The assignment count retains repetitions from different initial polynomials.

| Step | [Remainder method](transport.cpp) | [Power series](audit/series.cc) |
| --- | ---: | ---: |
| Assignments | 2,374,634,546 | 2,374,634,546 |
| Preliminary test passed | 1,487,839 | 1,515,584 |
| First exact divisions | 1,487,839 | 1,487,839 |
| Units modulo the interval polynomial | 996,658 | — |
| Second exact divisions | — | 1,498 |
| Final masks | 2 | 2 |

The first method recovers the other mask by inversion. The second uses another division and checks the transversal and both line equations directly. Both preliminary tests are necessary linear conditions followed by exact operations. The assignment total includes 3,223,072 redundant equal-exponent boundary tests. [First output](records/transport.txt) and [second output](records/series.txt) both give, in order, the zero-based input index and scale, output index and scale, $s,t,L,e$, and the masks $U,V$. Both assignments give $A+B^{\#}=z^{83}$ in the notation of the paper.

## Lean 4 scope

[Transport.lean](Transport.lean) verifies the mask identity, both transport identities, the exponent and height arithmetic, divisibility in the integral Laurent ring and the norm ratio. It proves seven lemmas without proof placeholders or problem-specific axioms. The classification, search coverage and application of the earlier results to every factorization are outside this Lean file. See [OneSite.lean](../chains/OneSite.lean) for the final support obstruction.

With Lean 4.19.0 and [Mathlib at the tested revision](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) and its dependencies on `LEAN_PATH`, run from `problems/10-golay-pairs`

```sh
set -e
out=$(mktemp -d)
export LEAN_PATH="$out:$LEAN_PATH"
for f in division/LaurentDiv normalization/Transport
do
  (cd "${f%/*}" && lean -j1 -s 65536 -DwarningAsError=true \
    -o "$out/${f##*/}.olean" "${f##*/}.lean")
done
```

The printed axiom sets are contained in `propext`, `Classical.choice` and `Quot.sound`.

## Paper and credit

Unzip the submission archive into an empty directory and run `pdflatex -no-shell-escape -halt-on-error normalization.tex` three times. The bibliography is included. The checked PDF has fourteen pages.

Nazeeh Abdul-Hadi developed the research framework, directed the investigation and set the verification and publication requirements. OpenAI Codex developed the arguments, implemented and checked the two computations, formalized the stated lemmas and prepared the paper. A fresh Codex review tested the reductions, recovered the trial counts, and compared the native searches with exact checks on smaller sets. The full searches were rebuilt separately. These were internal checks. No external review is claimed.
