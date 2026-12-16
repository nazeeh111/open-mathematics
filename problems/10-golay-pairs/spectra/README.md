# Integral spectra of mean three

[Paper](spectra.pdf) · [LaTeX](spectra.tex) · [arXiv package](spectra-arxiv.zip) · [Lean proof from the binary equations](GolaySpectrum.lean) · [Independent exact checks](verify.py)

## Classification and consequence

For a Laurent polynomial $P$ in any finite number of variables with integer coefficients, write $P^*$ for inversion of the variables. If $P$ is nonnegative on the whole torus and its constant coefficient is three, the possibilities are

* the constant three,
* $3+\epsilon(z^v+z^{-v})$,
* $3+\epsilon(z^v+z^{-v})+z^{2v}+z^{-2v}$,
* $ff^*$ with $f=1+\epsilon z^u+\eta z^v$.

Here $v$ is nonzero, the signs are independent, and the three sites of $f$ must be distinct. A key step uses the first moments in the residue classes. If the average of $P$ on $z^k=\pm1$ is one in one variable, the value at every such root is one.

Take a binary aperiodic Golay pair $(X,Y)$ of length $2m$, and write $C=(X+Y)/2$, $E=(X-Y)/2$. Let $d\mid m$, $d\equiv1\bmod 4$. For integral solutions $d\mid CB-EA$, suppose no solution has coefficient energy $d$. Every solution of energy $3d$ then has just one or three positive lags with nonzero combined autocorrelation. In the latter case the lags are $t,l,t+l$ and the scaled coefficients at the first two multiply to the third. The top lag forces a signed reduction of mass one.

For **length 170**, the first energies left by the [complementary-divisor paper](../energy170/) are 15 and 51 at the respective moduli 5 and 17. These results constrain a vector at those energies if it exists. The unrestricted length question is still open.

## Cosine sums

For every finite set $A$ of at least four distinct positive integers, the sum of $\cos(ax)$ over $a\in A$ stays strictly above $-1-1/\sqrt 2$ on the real line exactly for the dilations of $\{1,2,3,4\}$, $\{1,2,4,5,6\}$ and $\{1,2,4,6,7,8\}$. The proof is uniform in the number and size of the frequencies. The three optimizers were reported previously, as detailed in the [source review](../status-2026-12-15.md). This result does not establish the asymptotic Chowla conjecture.

## Lean scope

Lean 4.19.0 with [mathlib at c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) checks the following in the integral Laurent ring. The period variable `s` in Lean is the coefficient in $1+sz^k$, so the quotient satisfies $z^k=-s$.

| Module | Formal statement |
| --- | --- |
| [Moment](Moment.lean) | Signed folded constant coefficient, nonnegativity of folded two-square norms and first-moment divisibility |
| [UnitAverage](UnitAverage.lean) | Every other folded coefficient vanishes at mean one for $dP=AA^*+BB^*$ with $d>0$ |
| [OuterLag](OuterLag.lean) | Signed reflection and the coefficient equation for each lag above half the greatest lag |
| [Three](Three.lean) | Classification of positive-lag coefficients at mean three under that scaled norm representation |
| [GolaySpectrum](GolaySpectrum.lean) | Starting with binary rows and ordinary lag equations, a vector of energy $3d$ gives an energy-$d$ solution or one of the restricted shapes and a top fold of mass one |

The Lean midpoint argument multiplies by a binomial and uses exact divisibility at three times the middle lag. The univariate general analytic statement without a representation, multivariate specialization and quantitative cosine theorem use written proofs. The axiom reports list only `propext`, `Classical.choice` and `Quot.sound`.

For a fresh build start here with the indicated Lean toolchain. Set `MATHLIB` to the absolute path of the built checkout.

~~~sh
set -e
out=$(mktemp -d)
cp ../lean/Golay.lean ../lean/Mirror.lean ../gaps/FoldEnergy.lean ../division/*.lean ../short/*.lean "$out"
cp ../energy170/Duality.lean ../energy170/BinaryInput.lean ../energy170/VectorFactor.lean ./*.lean "$out"
cd "$MATHLIB"
deps=$(lake env printenv LEAN_PATH)
cd "$out"
export LEAN_PATH="$out:$deps"
for f in Golay Mirror FoldEnergy ModularOdd LaurentDiv IntegralSupport Words Split Parity OddEnergy \
         Binomial Perturb Window Tallies Coincide Factor Orbit Duality BinaryInput VectorFactor \
         Moment UnitAverage OuterLag Three GolaySpectrum
do
    lean -j1 -s 65536 -DwarningAsError=true -o "$f.olean" "$f.lean"
done
~~~

## Independent checks

Run these programs from this directory with Python 3.10 or later, using only the standard library.

~~~sh
python3 -B verify.py
python3 -B probes.py
~~~

The [positive-polynomial verifier](verify.py) starts with the three sets and uses the homogeneous Chebyshev recurrence. It checks all 220 coefficients of the certificates, with minima 32, 4032 and 22388992. The [finite probes](probes.py) test signed spectra up to degree five, folded identities through span 24, frequency sets of maximum at most 12 and cancellation modulo nine. These bounded tests complement the proofs of the unrestricted statements.

Extract the single-source archive in an empty directory and run `pdflatex -no-shell-escape -halt-on-error spectra.tex` three times. The published PDF comes from this build. All nine pages were inspected.

Nazeeh Abdul-Hadi developed the research framework, directed the investigation and specified verification and publication requirements. OpenAI Codex developed the arguments and formalization and prepared the manuscript. An independent Codex review supplied both checks and identified the need to specify matching end signs for the equally spaced descent.
