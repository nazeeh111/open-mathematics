# Division by a binary Golay pair through a polynomial congruence

[Paper](division.pdf) · [LaTeX](division.tex) · [Self-contained arXiv source](division-arxiv.zip)

Let $F=(X,Y)$ be a binary aperiodic Golay pair of length $n>1$. Let $A,B$ be arbitrary sign polynomials of a common positive length $L$. The paper classifies all solutions of

$$
n\mid XB-YA
$$

coefficient by coefficient. For $n=2m$ with odd $m>1$, the solutions are exactly the concatenations of $\pm F$ and $\pm(-Y^*,X^*)$, with a star denoting reversal. In this case one can use the modulus $m$. The description includes every composite odd $m$.

For general $n$, Theorem 4.3 gives the complete list of building blocks. Theorem 6.2 counts those solutions that are Golay. Such a solution yields a binary Golay pair of length $L/n$ unless the agreement sites of $X$ and $Y^*$ or their complement form the initial interval of length $n/2$. In that case it yields one of length $2L/n$, and the seed yields a pair of length $n/2$. Both cases give strict descent for $n>2$.

A separate result concerns just one word pair of length $2m$, with $m>1$ odd. Divisibility of all its combined positive-lag sums by $m$ already forces all of them to vanish. In particular, the full question at length 170 is equivalent to the original nonwrapping equations modulo 85. There is no assumption of a shorter pair in this equivalence.

These results give no reason a hypothetical pair at 170 must pass a filter accepting a word of length ten. In fact a filter modulo five admitting such a word is impossible at 170, since it would yield a pair of length 17. Theorem 8.1 constructs reduced filters at a fixed prime with arbitrarily long first words, even after excluding substitution of $z^r$ for $z$ with $r>1$. It does not classify all later words of these longer filters. The unrestricted question remains open.

## Independent checks

The theorems have proofs in the paper. The following finite tests allow separate checks of the statements and of the computations quoted there. Use Python 3.10 or later with assertions enabled from this directory. There are no third-party dependencies.

```sh
set -e
cd audit
for check in audit finite descent filters long_first families
do
  python3 -B "$check.py"
done
```

* [Direct lag search](audit/audit.py) enumerates end signs before inner signs, imposing the ordinary long lags as soon as possible. It obtains 128 ordered pairs of length ten and 64 of length 26.
* [Literal equations and tilings](audit/finite.py) matches all lag residue vectors through length 14. The first complete blocks found from the leftmost hole agree on all 32,767 normalized mirror masks through width 30. Every branch closes or fails within ten pieces. The test of Section 5 uses the literal two Laurent rows through eight cells, including the 2,097,152 mixed assignments at eight cells. Neither type of tile is presumed to come from an actual seed in this test.
* The same script enumerates determinant solutions by coefficients. It compares the full output sets with the decoded sets, checks uniqueness and counts the complementary solutions using actual lag sums. It uses every seed for $n\le10$ in the table, then one per mask. The length limits are in `audit_determinants`.

| Seed length | Seeds tested | Ordered seed and output combinations |
| ---: | ---: | ---: |
| 2 | 8 | 125600 |
| 4 | 32 | 181824 |
| 8 | 192 | 282880 |
| 10 | 128 | 3840 |
| 16 | 4 | 18564 |
| 20 | 12 | 10412 |

* [Two-row arrays](audit/descent.py) starts from all vector lags through width eight and constructs the predicted shorter pairs. [Reciprocal filters](audit/filters.py) checks the 32 classes modulo five and a longer example modulo 25. The latter has four accepted words through length 100, all of length 100. [First words](audit/long_first.py) tests the endpoint equations at lengths 20, 40, 80 and 160.
* [Doubling families](audit/families.py) reduces the actual binary polynomials by a Euclidean algorithm and checks the predicted degrees, distinct fractions and absence of proper dilations. It searches all words through the first length for the cases of lengths ten and twenty. For larger lengths it checks the constructed words and the inverse fraction step. The counts below refer to the constructed families. Other filters can exist.

| Modulus | First lengths | Filters constructed at those lengths |
| ---: | --- | --- |
| 5 | 10, 20, 40, 80 | 32, 64, 128, 256 |
| 13 | 26, 52, 104, 208 | 16, 32, 64, 128 |

### Independent enumeration of the first words

The [second implementation](first/) starts with an end-sign search in C++ without the mirror rule. For each reduced fraction $b/a$ the accepted pairs satisfy $A=ah$, $B=bh$ modulo the prime. The [verifier](first/allfirst.cpp) enumerates possible common cofactors $h$ for every positive length up to the predicted first length. Since $a(0)=1$, each next sign of $A$ determines the next coefficient of $h$. The test checks every remaining coefficient of both products when the cofactor stops. It compares the resulting words with the predicted set, rejects missing filters and detects earlier admissions.

All 720 constructed filters had exactly four first words and none shorter. All 48 controls using substitution of $z^2$ for $z$ in a base filter had sixteen first words and none shorter. This implementation also checks the modular theorem through length 18 and the integral reconstruction on polynomial and Laurent inputs.

```sh
set -e
dir=$(mktemp -d)
echo "$dir"
cp first/*.py first/*.cpp "$dir"
cd "$dir"
c++ -O3 -std=c++17 -Wall -Wextra -Werror bases.cpp -o bases
c++ -O3 -std=c++17 -Wall -Wextra -Werror allfirst.cpp -o allfirst
./bases > bases.txt
python3 -B tests.py
python3 -B roots.py
./allfirst 4 < cases.txt
python3 -B dilation.py
./allfirst 16 < controls.txt
python3 -B modular.py
python3 -B laurent.py
```

## Lean 4

Use Lean 4.19.0 and [mathlib at c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). Set `MATHLIB` to a built mathlib directory. Run from this directory.

```sh
set -e
out=$(mktemp -d)
cp ../lean/Golay.lean ../lean/Mirror.lean ../gaps/FoldEnergy.lean ./*.lean "$out"
cd "$MATHLIB"
deps=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$deps"
cd "$out"
for unit in Golay Mirror FoldEnergy ModularOdd LaurentDiv IntegralSupport Words Split
do
  lean -j1 -s 65536 -DwarningAsError=true -o "$unit.olean" "$unit.lean"
done
```

* [ModularOdd.lean](ModularOdd.lean) proves `LengthModulus.odd_half_iff` and `LengthModulus.length170` from the original [binary predicates](../lean/Golay.lean), using a signed fold at the last failing lag.
* [Words.lean](Words.lean) proves the Laurent norm identity from those same predicates. [LaurentDiv.lean](LaurentDiv.lean) proves the integral criterion and [IntegralSupport.lean](IntegralSupport.lean) proves equality in the support counts.
* [Split.lean](Split.lean) constructs both signed columns using the [mirror rule](../lean/Mirror.lean). Theorems `GolayDivision.determinant` and `GolayDivision.tiles` deduce the unique Laurent coefficients, ternary bounds and exact support tiling directly from the original hypotheses. The second quotient absorbs the shift by $n-1$ in the definition of reversal.

All modules rebuilt in an empty directory. The named results report only `propext`, `Classical.choice` and `Quot.sound`. The full modular classification, the classification of tilings, the mixture argument, the counts and the filter theorems rely on the mathematical proofs outside Lean.

## Sources and contributions

The paper cites the earlier [filter calculations](../filter-descent.pdf), the equal-run result of [Borwein and Ferguson](https://www.norbertwiener.umd.edu/crowds/documents/borwein_ferguson.pdf), the [modular work of Eliahou and Kervaire](https://doi.org/10.1002/jcd.1007) and [Craigen's product theorem](https://ajc.maths.uq.edu.au/pdf/34/ajc_v34_p269.pdf). The [source check](../status-2026-12-14.md) records the scope of the priority search.

Nazeeh Abdul-Hadi developed the research framework, selected and directed the investigation and set the verification and publication requirements. OpenAI Codex developed the arguments and formal proofs, ran the checks and prepared the manuscript. A separate fresh-context Codex review supplied the first five audit scripts and the initial doubling observation behind Section 8. A second fresh-context review contributed the independent cofactor enumeration in `first/`. Both sets of tests were repeated from the published sources.

Extract the ZIP into an empty directory and run `pdflatex -no-shell-escape -halt-on-error division.tex` three times. It contains a single amsart source with its bibliography included. All thirteen pages were inspected after rendering.
