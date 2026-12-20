# Binary Golay pairs with dyadic rotation parameters

[Paper](dyadicfilters.pdf) · [LaTeX](dyadicfilters.tex) · [arXiv source](dyadicfilters-arxiv.zip) · [Source check](../status-2026-12-17.md)

After fixing the two initial signs, extract the unique list of rational rotation parameters from the half-sum and half-difference of the rows. A pair is dyadic when each reduced denominator is a power of two.

* **Theorem 1.1** gives the full list of allowable stages and delays. A dyadic pair consists of blocks of sizes two and ten. Product order and significance order are independent, and both can be recovered.
* **Corollary 1.2** gives exactly the lengths $2^a10^b$. The normalized ordered count is $2^{a+5b}\binom{a+b}{b}(a+b)!$. Multiplying by four recovers the expression in [Wang, Lemma 2, equation (7)](https://arxiv.org/pdf/2606.17651#page=8) for the construction from these two seed sizes. The inverse statement here uses only the arithmetic of the extracted parameters.
* **Proposition 2.1** identifies the least scalar denominator for a product of constant integral rotations and signed shifts. It equals the product of the reduced denominators in the parameter list. In the dyadic case it is $2^b$.
* **Theorem 6.1** gives an exact test on words of weight-two and odd primitive ternary factors through weight nineteen. The word may be divided by any specified power of two.

At length twenty the dyadic condition covers 1,024 of the 1,088 ordered pairs. The unrestricted question at length 170 remains open.

## Checks from the ordinary lag equations

Run from this directory with Python 3.10 or later and a C17 compiler. Use Python with assertions enabled.

```sh
python3 -B check.py
cd audit
cc -std=c17 -O3 -Wall -Wextra -Werror outer.c -o outer
python3 -B series.py
python3 -B words.py
```

[The main check](check.py) matches sign rows by opposite ordinary autocorrelations at lengths 1, 2, 4, 8, 10, 16 and 20. It then synthesizes every predicted normalized pair at lengths 32, 40 and 100, checks all positive lags and recovers each parameter list. The counts for the last three lengths are 3,840, 2,304 and 2,048.

[The other search](audit/outer.c) fills the two ends inward in the disjoint coordinates. [Its Python check](audit/series.py) returns to the original sign rows, checks the whole set of lag equations and extracts the rational parameters using power series. It found exactly the same 32 normalized lists at ten and 256 dyadic lists at twenty. At twenty it also found 16 normalized pairs with first nondyadic denominator five.

[Direct Laurent multiplication](audit/words.py) tests the nested reduction on six signed exponents. It also verifies the length-ten example at the end of Section 6, the 32 allowable choices among 896 four-stage candidates with the exception in the second position, and 2,592 cases of the single division with bounded shifts. The general proofs do not extrapolate from these tests.

## Lean 4 scope and replay

[DyadicLength.lean](DyadicLength.lean) proves `DyadicGolay.length` and `DyadicGolay.no170`. The input in [BinaryChain.lean](../rotations/BinaryChain.lean) consists of two sign rows and their ordinary positive-lag sums. The dyadicity hypothesis in [DyadicGate.lean](DyadicGate.lean) applies to the unique normalized list. The checked conclusion is $n=2^s5^t$ for nonnegative $s,t$. In particular no dyadic pair exists at 170.

[Columns.lean](Columns.lean) proves the term bound. [ParityLaurent.lean](ParityLaurent.lean) applies the [one-site theorem](../chains/OneSite.lean) when a reduction is a unit. [Normalize.lean](Normalize.lean) proves closure of the indicated words under repeated division by two when integral. [DyadicGate.lean](DyadicGate.lean) and [Encode.lean](Encode.lean) encode each rational stage as integral factors using doubled exponents. The proof of the stronger inequality $s\ge t$, the two orders, the count, the minimum denominator and the box criterion are outside this Lean formalization.

Use Lean 4.19.0 with [Mathlib at the tested revision](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) and its dependencies on `LEAN_PATH`. From the parent directory `problems/10-golay-pairs`, run

```sh
set -e
out=$(mktemp -d)
export LEAN_PATH="$out:$LEAN_PATH"
for f in division/LaurentDiv division/IntegralSupport skew/LaurentEnds \
  chains/OneSite rotations/Gate rotations/Decomposition rotations/BinaryChain \
  dyadicfilters/Columns dyadicfilters/ParityLaurent dyadicfilters/Normalize \
  dyadicfilters/DyadicGate dyadicfilters/Encode dyadicfilters/DyadicLength
do
  (cd "${f%/*}" && lean -j1 -s 65536 -DwarningAsError=true \
    -o "$out/${f##*/}.olean" "${f##*/}.lean")
done
```

The final theorems print only `propext`, `Classical.choice` and `Quot.sound`. There are no proof placeholders or problem-specific axioms.

## Manuscript and contributions

Unzip the source package in an empty directory. Run `pdflatex -no-shell-escape -halt-on-error dyadicfilters.tex` three times. The single source includes its bibliography. The checked PDF has eleven pages.

Nazeeh Abdul-Hadi developed the research framework, directed the investigation and specified the verification and publication requirements. OpenAI Codex developed the proofs, code and formalization and prepared the manuscript. A separate fresh-context Codex review supplied the checks in `audit/` and prompted the clarification about permutations in Section 6. This was an internal review.
