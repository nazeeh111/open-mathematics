# Skew and symmetric rows in ternary complementary pairs

*Status: author claim, not independently reviewed.*

[Paper](skew.pdf) · [LaTeX](skew.tex) · [Self-contained arXiv package](skew-arxiv.zip) · [Lean theorem](SkewConjecture.lean)

A ternary row has entries $0,1,-1$. The weight counts nonzero entries across both rows. Complementarity means that the two ordinary autocorrelations cancel separately at every positive lag. A skew row changes sign when reflected about its centre, which may lie between two sites.

**A nonzero skew row forces weight four.** Up to independent signs and translations, the only possibility is $1-z^d,1+z^d$ with $d>0$. This proves Conjecture 4 of [Craigen and Koukouvinos](https://doi.org/10.1006/jcta.2001.3189) as restated by [Craigen, Georgiou, Gibson and Koukouvinos, Section 4.4](https://doi.org/10.1016/j.jcta.2005.07.013). Allowing an arbitrary ternary entry at the centre raises the bound to five.

**At a nonsquare weight above two, a symmetric row forces weight five.** This proof factors over a real quadratic field and counts which sums and differences can occur among the sites of a factor. The skew-row proof uses Gaussian integers. Both classifications extend to finite arrays.

## What this says about binary lengths

* For a binary Golay pair of length greater than four, no nontrivial real linear combination of the rows can be symmetric or skew away from the centre, even after independent translations and reversals.
* The [disjoint splitting](../short/short.pdf) of a length-$n$ pair has weight $n/2$. Above length ten, neither split row can be skew away from its centre. If $n/2$ is nonsquare, neither can be symmetric.
* For **170** the split weight is $85$. Both restrictions apply. They leave pairs with neither symmetry untested. Existence at 170 and the unrestricted binary length question remain open.

## Lean formalization

[SkewOrdinary.lean](SkewOrdinary.lean) defines `ordinary` by the two sums over the original sites at each positive lag. A row is an integer function on the integers with finite support. Both the zero extension and the absence of wraparound are part of this definition. The hypotheses of `skew_classification` are the ternary alphabet, the ordinary lag equations and the reflection identity for one row. There is no assumption on the other row's symmetry.

| File | Role |
| --- | --- |
| [SkewCount](SkewCount.lean) | Unordered sums for squares and the quantitative support bound |
| [LaurentEnds](LaurentEnds.lean) | Divisors of a nonzero constant and the units |
| [SkewFactor](SkewFactor.lean) | The two relatively prime factors and their divisors |
| [GaussianPair](GaussianPair.lean) and [GaussianUnits](GaussianUnits.lean) | Integral coordinates, involutions, signs and shifts |
| [GaussianDescent](GaussianDescent.lean) | The two product identities and removal of the content condition for sign rows via [SkewBound](SkewBound.lean) |
| [SkewCenter](SkewCenter.lean) | Doubling, centring and the square weight |
| [LaurentSplit](LaurentSplit.lean) | The decomposition property over the Gaussian Laurent ring, proved by clearing powers of the variable |
| [SkewOrdinary](SkewOrdinary.lean) and [SkewConjecture](SkewConjecture.lean) | The univariate classification, including the zero case and the two supports, signs and spacing |
| [FreeCenter](FreeCenter.lean) | The bound five with a free central entry |

The formal proof also establishes the univariate forward factorization for an integral pair with specified positive square root of its weight and second row of content one, and the integral support bound. The latter condition is expressed by the existence of a linear combination of coefficients equal to one. The final theorems discharge the ring decomposition property. All reported dependencies are among `propext`, `Classical.choice` and `Quot.sound`. The uniqueness assertion for the Gaussian factor, arrays, the real quadratic proof, the classification of symmetric rows and the binary applications are outside the Lean verification.

Use Lean 4.19.0 and a built [mathlib checkout at c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). Set `MATHLIB` to that directory. These commands start in this directory and build all local modules in an empty directory.

```sh
set -e
out=$(mktemp -d)
cp ../division/LaurentDiv.lean ../division/IntegralSupport.lean ./*.lean "$out"
cd "$MATHLIB"
deps=$(lake env printenv LEAN_PATH)
cd "$out"
export LEAN_PATH="$out:$deps"
for f in LaurentDiv IntegralSupport LaurentEnds SkewCount SkewFactor GaussianPair \
         GaussianUnits GaussianDescent SkewCenter SkewBound SkewOrdinary LaurentSplit \
         SkewConjecture FreeCenter
do
  lean -j1 -s 65536 -DwarningAsError=true -o "$f.olean" "$f.lean"
done
```

## Independent checks

Two fresh-context reviews examined the Gaussian and the real quadratic arguments separately. They supplied the independent checks below. The programs use the Python standard library. Run with assertions enabled.

```sh
python3 -B check.py
python3 -B symmetric.py
```

* [Skew rows and linear combinations](check.py) checks ordinary lag vectors on intervals and boxes. It enumerates 71,793 normalized integral partner rows at width at most five and coefficient bound five. It also checks both reflection signs by exact ranks at every binary length from two through sixteen. The 653,920 systems at lengths above four all have rank two. Large relative shifts give the same test as disjoint adjacent intervals.
* [Symmetric rows](symmetric.py) tries 1,456 normalized symmetric rows at positive spans through twelve and 531,440 possible partners. It checks the square-weight factorization and the two disjoint split rows against ordinary binary input. It verifies the weight-five classification on boxes of shapes $3\times3$, $4\times3$ and $3\times2\times2$.

These checks are independent of the proofs of the general statements. Both programs were replayed. The review identified two translation details, now explicit in the proof, and supplied the length-ten example showing sharpness.

The [arXiv ZIP](skew-arxiv.zip) contains one amsart source with an embedded bibliography. Extract into an empty directory and run `pdflatex -no-shell-escape -halt-on-error skew.tex` three times. The committed PDF comes from this build. All nine pages were inspected after rendering.

Nazeeh Abdul-Hadi developed the research framework, directed the investigation and specified the verification and publication requirements. OpenAI Codex developed the arguments, formal proofs, checks and manuscript. The [source review](../status-2026-12-14.md) records the previous results and the limits of the literature search.
