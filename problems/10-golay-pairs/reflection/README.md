# Support separation and rotation denominators at length 170

[Paper](reflection.pdf) · [LaTeX](reflection.tex) · [Self-contained arXiv source](reflection-arxiv.zip) · [Prior work](../status-2026-12-19.md)

Equation (2) of the paper splits two sign rows into two ternary rows with a total of 85 occupied sites. Translate each support to begin at zero. Either support may be reflected.

* Under every relative shift, at least **seven** sites must occur in exactly one support. Equivalently the intersection has size at most 39.
* With both starts at zero, the symmetric difference must itself differ from its reversal in at least **six** places.
* At least **three** of the normalized rational rotation parameters must have even reduced denominator. At least seven have both numerator and denominator odd. The least integral scalar denominator is divisible by eight.

The denominator bound needs the zero and two-term reflection cases only. For every odd half-length greater than five the same proof requires at least two even denominators. Theorem 7.1 also gives a family at every half-length $12c+5$ with $c$ positive. The unsigned masks pass all the lag parity tests, but eight ordinary lags rule out all signs. The unrestricted length question and the case 170 remain open.

## Reproduce the calculations

Run these commands here. Use Python 3.10 or later with assertions enabled. The native tests require a C++17 compiler with unsigned 128-bit integers, such as Clang or GCC. Set `CXX` to the compiler path if needed. No package installation or input download is required.

```sh
python3 -B check.py --mode saved
python3 -B check.py --mode controls --portable
python3 -B audit/direct.py
python3 -B audit/controlled.py
python3 -B check.py --mode full
```

The [saved test](check.py) checks the input counts against finite sums, decodes the [records](records/), and verifies each partition and each ordinary lag parity. It tests the sign contradictions and the edge table for the first twenty members of the infinite family. Exhaustiveness requires the full enumerations. The full command includes the saved and control tests and can take substantial time. The `--portable` option disables the ARM polynomial multiply in the series computation.

The control calculation reconstructs both selectors by direct inversion at half-lengths 5, 9, 13 and 17, and compares the native lists. At 25 it compares the native methods to one another. At 13, eight signings of one four-term record give genuine binary pairs of length 26. The test reconstructs them and verifies the original aperiodic equations and the denominator counts. The full calculation sweeps the following domains.

| Test | Inputs | Surviving records |
| --- | ---: | ---: |
| Reflection weight 2 | 136,430 | 1 |
| Reflection weight 4 | 3,244,472 | 0 |
| Three sites, all shifts | 1,948,114 | 0 |
| Five sites, all shifts | 8,051,100,141 | 5 |
| Three sites, separate equal-start test | 660,100 | 0 |
| Three sites, separate unequal-start test | 16,384 | 0 |
| Five sites, separate equal-start test | 961,170,462 | 1 |
| Five sites, separate unequal-start test | 90,180,288 | 4 |

[Squaring modulo a polynomial](minor.cpp) and [factorization by degree and trace](audit/split.cc) recover the same palindrome factors by two methods. In the four-term case both give 1,331,736,340 divisor choices and 228,357,936 choices with the required orders. The [two-term study](records/short.json) also checks every half-length congruent to one modulo four from 5 to 85, inclusive. Its 776,162 inputs leave [17 records](records/short.txt).

[Series inversion](series.cpp) gives the two all-shift counts. The [equal-start calculation](audit/aligned.cc) uses the lower half of a mask, the [unequal-start calculation](audit/offset.cc) the polynomial inverse from the [displaced-support theorem](../mismatch/). The all-shift lists agree with the sorted union of these separate lists. The single equal-start record at five sites coincides with the two-term reflection record. It fails at ordinary lags 42, 62 and 104. The four displaced records have only one unmatched site after alignment, which contradicts [Theorem 5.1](../chains/chains.pdf).

### Record format

The first line of each text file is a decimal count. A reflection row has fields `hit m s t L w weight U V` with $w$ the first exponent of the reflection difference. A displacement row has `hit m k s t L h d U V` with $h$ the relative shift of the second support and $d$ the span after taking the symmetric difference. Both selectors are written from low to high exponent. These are mask solutions before the sign tests.

[Totals](records/totals.json) lists the integer counters in the terminal output order of each program. The first and last counters count input records and survivors. For the reflection runs the next counter counts divisors. The largest number of divisors for one input in the first program is a maximum. Each native program accepts a range if a calculation needs splitting. For reflection the optional final arguments are the last and first $s$, in that order. For the series and unequal-start programs the final arguments give the inclusive range of $d$. For the equal-start program they give the inclusive range of $d+t$. The unpartitioned calls are in `run_one` in [check.py](check.py).

### Separate audit

[Direct lag elimination](audit/direct.py) chooses one site of each pair of reflected positions and solves for the row occupying it. An edge with row bits $b_i,b_j$ contributes $1+b_i+b_j$ to lag parity. This yields 4, 4, 18 and 22 normalized support pairs at half-lengths 5, 9, 13 and 17. [The comparison](audit/controlled.py) compiles all five programs and checks their complete lists and input counts on all 45 applicable cases. The direct script also checks the signings at length 26 by rational arithmetic and the eight-lag obstruction through $c=100$ and at $c=500,1000$. The project ran both full methods for each domain. A separate internal Codex review reconstructed the proofs and supplied these smaller tests without rerunning the large domains.

## Lean 4 and scope

[Reflection.lean](Reflection.lean) checks the minor and recovery equations and proves the sign contradiction on the exact supports, with no sign enumeration. [Offsets.lean](Offsets.lean) checks the displacement identities, bounds and order selection. [Words.lean](Words.lean) checks the reflection consequence of halving and of two divisions with a monomial middle factor modulo two. The hypotheses on the matrices are explicit in the lemmas. The general decomposition, finite enumerations and full theorems are outside these files.

With Lean 4.19.0 and [Mathlib at the tested revision](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) and its dependencies on `LEAN_PATH`, use the following from this directory.

```sh
set -e
out=$(mktemp -d)
export LEAN_PATH="$out:$LEAN_PATH"
for src in division/LaurentDiv division/IntegralSupport skew/LaurentEnds chains/OneSite dyadicfilters/Columns dyadicfilters/ParityLaurent dyadicfilters/Normalize reflection/Words reflection/Offsets reflection/Reflection
do
  (cd "../${src%/*}" && lean -j1 -s 65536 -DwarningAsError=true -o "$out/${src##*/}.olean" "${src##*/}.lean")
done
```

The printed axiom lists use only `propext`, `Classical.choice` and `Quot.sound`. The proofs use no placeholders or problem-specific axioms.

## Manuscript and contributions

Extract the source archive in an empty directory and run `pdflatex -no-shell-escape -halt-on-error reflection.tex` three times. The bibliography is in the source.

Nazeeh Abdul-Hadi developed the research framework, directed the investigation and specified the verification and publication requirements. OpenAI Codex developed the arguments, implemented the computations and Lean checks, prepared the paper and carried out the separate internal review. No outside peer review is claimed.
