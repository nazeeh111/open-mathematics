# Five nondyadic rotations are necessary at every length of odd part 85

[Paper](fourpoles.pdf) · [LaTeX](fourpoles.tex) · [arXiv source](fourpoles-arxiv.zip) · [Exact records](records.txt) · [Source check](../status-2026-12-20.md)

For **every** $n=85\cdot 2^a$, a binary aperiodic Golay pair would need at least five positions in its normalized rotation list where an odd prime divides the reduced denominator. The same prime can occur repeatedly. This raises the [uniform lower bound of four](../threepoles/). At $170$ the [bound of six](../poles170/) remains stronger. The existence question stays open.

## What makes the calculation finite

The number of ordinary sign rotations can increase without bound with $a$. In some intervals the reflections at odd primes force copies of the same delays. Their contributions to the number of distinct exponents grow too slowly to allow many copies. In the remaining intervals we cut the product at every gap unused by either a required piece or the matching at two. Each resulting integral factor must have ternary coefficients. A factor containing exceptions then has a bounded number of additional sign rotations.

The factor tests leave **only weights 5 and 10** for factors containing exceptions. All other factors have power-of-two weight. Since the weights multiply to $85\cdot2^a$, the absence of the prime 17 rules out the whole list.

[Theorem 2.1](fourpoles.pdf) is local. With two simple poles in the same gap and ordinary words between the four distinguished rotations, it gives an identity over the rationals, equal outer spans and a congruence modulo the square of the prime. In particular if one singular endpoint has multiplicity one, so does the other. The argument applies at every odd prime.

## Replay

Use Python 3.10 or later from this directory with assertions enabled. All dependencies are in the standard library or the project. The first check regenerates the [72 magnitude lists](../poles170/lists4.txt). The [preceding paper](../poles170/) gives a second, dyadic-first enumeration.

~~~sh
set -eu
work=$(mktemp -d)
python3 -B ../poles170/magnitudes.py > "$work/lists4.txt"
cmp ../poles170/lists4.txt "$work/lists4.txt"
python3 -B verify.py > "$work/records.txt"
cmp records.txt "$work/records.txt"
python3 -B controls.py > "$work/controls.txt"
cmp controls.txt "$work/controls.txt"
python3 -B audit/mirrors_check.py --compare
python3 -B audit/factor_check.py
python3 -B audit/geometry.py
~~~

| Stage | Single-pole reflections | Two poles in one gap |
|---|---:|---:|
| Lists after necessary gap tests | 51 | 13 |
| Choices of intervening words before the coefficient tests | 100 | 93 |
| Cases after the coefficient and valuation tests | 30 | 9 |
| Feasible factor choices | 67 | 30 |
| Sign assignments | 6,732 | 5,892 |
| Cones after divisibility tests | 492 | 36 |
| Terminal cones of weight 5 | 4 | 4 |
| Terminal cones of weight 10 | 40 | 0 |

* [Mirrors](mirrors.py) identifies the alternatives and handles single-pole reflections. [Shared gaps](paired.py) constructs the other words using Theorem 2.1. The `single` lines in [the record](records.txt) give the index in the 72 lists, inserted counts, word length, number of rays, weight, sign count, number of different sign classes tested, and number of passing assignments. The `shared` lines give the index and the parameters $k,r,m$ of Section 4 followed by the rule at the join. The remaining fields are the same, with an explicit reason if a test stops earlier.
* [Intervals](intervals.py) tries consecutive sets of pieces and noncrossing partial matchings. [Verification](verify.py) tests each signed product and specializes delays where coefficients have to collide. The `factor` lines give a serial number, the original list index, inserted counts as a string, endpoints in the expanded list, the weight and the five successive counts for signs, evaluation at one, coefficient bounds, local divisibilities and ternary output. A `witness` records one successful factor with its signed parameters and generating rays. All indices start at zero. Final counts allow several outputs per choice.
* [Controls](controls.py) starts with 132 actual pairs at lengths 10, 26, 52, 100 and 676. It checks all nonwrapping lags, multiplies the extracted rotation lists back to the sign rows and recovers the matching and an integral ternary factor. The seeds come from [Borwein and Ferguson, Theorem 1.2](https://www.norbertwiener.umd.edu/crowds/documents/borwein_ferguson.pdf). It also checks the second-order obstruction at five with an exterior reflection, then changes a delay, a sign, or an ordinary rotation. [Output](controls.txt)

## Independent checks

[The first reconstruction](audit/mirrors_check.py) starts at the 72 lists. It uses integer compositions for counts, elimination over the rationals, strict Fourier–Motzkin feasibility tests and first-row products. It compares all 193 choices of intervening words and the 39 sets of final constraints. [The second reconstruction](audit/factor_check.py) takes those 39 inputs, generates matchings with balanced parentheses, multiplies from the left and tests all signs. It compares the 97 factor records with multiplicity. [Geometry and path checks](audit/geometry.py) reconstruct generating rays and replay the surviving factors by scalar paths. All computational reviews were internal.

## Lean and manuscript

[Gap.lean](Gap.lean) was checked with Lean 4.19.0 and [Mathlib at the tested revision](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). Set `MATHLIB` to a built checkout, starting from this directory.

~~~sh
set -eu
src="$PWD"
cd "$MATHLIB"
deps=$(lake env printenv LEAN_PATH | python3 -c 'from pathlib import Path; import sys; print(":".join(str(Path(p).resolve()) for p in input().split(":") if p))')
cd "$src"
LEAN_PATH="$deps" lean +leanprover/lean4:v4.19.0 -j1 -s 65536 -DwarningAsError=true Gap.lean
~~~

The three lemmas prove separation of a skew Laurent term after shifting it to a polynomial, the diagonal test for a singular rotation times a unit and the norm identity. They use only `propext`, `Classical.choice` and `Quot.sound`. There are no added axioms or proof placeholders. The construction of the matrix product, the valuation and matching arguments and the enumerations remain outside these lemmas.

Extract the ZIP and run `pdflatex -no-shell-escape -halt-on-error fourpoles.tex` three times. The bibliography is inline. Nazeeh Abdul-Hadi developed the research framework, chose and directed this investigation and specified the verification and publication requirements. OpenAI Codex developed the arguments, software, formal lemmas and manuscript.
