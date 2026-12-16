# Rank-two Hermitian forms and Golay congruences

[Preprint](hermitian.pdf) · [LaTeX](hermitian.tex) · [arXiv package](hermitian-arxiv.zip) · [Lean theorem for binary pairs](SupportInvariant.lean) · [Independent tests](check.py)

Write $R=\mathbb Z[z,z^{-1}]$ with reversal $a^*(z)=a(z^{-1})$. The mass of a vector is the constant coefficient of its Hermitian norm. A form represents two if a vector has full Laurent norm equal to the constant two. An extended form admits an integral constant Gram matrix in some basis.

## Results

* The positive definite unimodular Hermitian forms of rank two over $R$ representing two are classified by binary polynomials $f$ coprime to their reciprocals. We identify shifts and reversals. The corresponding lattice consists of integral columns $(x,y)$ with $f y=f^* x$ modulo two, using half the standard inner product. Only the constant parameter gives an extended form.
* Every period at least $2\deg f$ detects nonextension when $f$ is nonconstant. This threshold is sharp for infinitely many degrees. A single cyclic reduction of period greater than four times the maximum degree distinguishes inequivalent forms if the comparison respects the cyclic shift.
* If $-1$ is a square modulo $d>1$, there are infinitely many inequivalent positive definite unimodular rank-two forms with minimum mass $d$. This gives unbounded minimum at fixed rank. They can have standard cyclic reductions at every period up to a prescribed bound.
* For a set $S$ of $d$ integers, a test with an odd number $w$ of translates gives a lower bound on the number of holes left by packings with $S$ and its reflection. The example $S=\{0,1,2,3,7\}$ has odd minimum five and maximum packing density $5/6$. The odd minimum alone does not imply tiling.

## What the classification recovers for binary pairs

Let $F=(X,Y)$ be a binary pair of length $n$ satisfying all ordinary lag equations. For an odd divisor $d>1$ of $n$, take the columns $(A,B)$ satisfying $d\mid XB-YA$ coefficientwise and divide the standard inner product by $d$. The resulting lattice is unimodular. Its least odd mass is $d$.

It represents two exactly when there is a [short solution](../short/) of coefficient energy $2d$. In this case its isometry class recovers the common support of that solution up to translation and reversal, with no need to specify a basis. Conversely that support determines the isometry class.

At $n=2m$ with $m>1$ odd there is always a short solution at $d=m$. At each period $r$ dividing $2m$ the ordinary integral lattice is standard for odd $r$ and is $D_{2r}^+$ for even $r$. These reductions depend only on the period. At **170** this gives a necessary structure at modulus 85. The existence of a binary pair there and the unrestricted length problem remain open.

## Lean scope

The formalization uses Lean 4.19.0 and [mathlib at c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b).

| Module | Checked statement |
| --- | --- |
| [BinaryLine](BinaryLine.lean) | Reduction modulo two and impossibility of a nonzero word of total weight at most four on a line whose ratio is not a monomial |
| [LineBasis](LineBasis.lean) | Exact image of a determinant-two matrix by its reduced columns |
| [RepresentTwo](RepresentTwo.lean) | The determinant and inner product construction of Lemma 3.1 |
| [Realization](Realization.lean) | Integral lifting by Laurent width descent, and construction of a unimodular form representing two for any binary isotropic line |
| [Isometry](Isometry.lean) | The ratio test, expressed by the images of twice the two coordinate columns in each direction |
| [GolayLine](GolayLine.lean) | Both directions of the coordinate change in Theorem 1.3, pairing identity and uniqueness |
| [SupportInvariant](SupportInvariant.lean) | Coprimality for short supports, nonmonomial ratio and the translation or reversal test on the resulting line lattices |
| [Examples](Examples.lean) | Infinitely many distinct classes from the supports $\{0,k,3k\}$, $k>0$ |
| [Sidon](Sidon.lean) | The support count for the large-minimum construction directly from the initial coefficients and congruence, even at composite moduli |

The Golay input is the [Frame](../short/OddEnergy.lean) built from the original sign rows and their ordinary positive-lag sums. The proofs use no problem-specific axioms. The axiom reports have dependencies only among `propext`, `Classical.choice` and `Quot.sound`. The reduction of an arbitrary rational line to a normalized parameter, positivity on the unit circle, the general composite-modulus basis argument, cyclic reductions, the remainder of the large-minimum construction and packing theorems use written proofs.

To build from sources start here and set `MATHLIB` to the absolute path of the built mathlib checkout. These commands use an empty build directory.

```sh
set -e
out=$(mktemp -d)
cp ../lean/Golay.lean ../lean/Mirror.lean ../gaps/FoldEnergy.lean ../division/*.lean "$out"
cp ../short/*.lean ../skew/LaurentEnds.lean ./*.lean "$out"
cd "$MATHLIB"
deps=$(lake env printenv LEAN_PATH)
cd "$out"
export LEAN_PATH="$out:$deps"
for f in Golay Mirror FoldEnergy ModularOdd LaurentDiv IntegralSupport Words Split Parity OddEnergy Binomial \
         Perturb Window Tallies Coincide Factor Orbit LaurentEnds BinaryLine LineBasis \
         RepresentTwo Realization Isometry GolayLine SupportInvariant Examples Sidon
do
    lean -j1 -s 65536 -DwarningAsError=true -o "$f.olean" "$f.lean"
done
```

## Independent checks and paper build

A fresh-context review checked the mathematical statements against the input hypotheses. It supplied the following independent program. Run it with Python 3.10 or later and assertions enabled.

```sh
python3 -B check.py
```

The tests cover 85 parameters through degree eight and 2,461 cyclic reductions, the finite comparison at period 33, the distinct-difference construction at moduli 2, 5, 10 and 25, all 32 length-ten binary pairs with both initial signs normalized, and small sharp packing instances. A rotated periodic example tests the distinction between ordinary and circular lag sums.

The arXiv archive has one amsart source and an inline bibliography. In an empty directory extract it and run `pdflatex -no-shell-escape -halt-on-error hermitian.tex` three times. The PDF is from the isolated build. All 12 rendered pages were inspected.

Nazeeh Abdul-Hadi developed the research framework, directed the investigation and specified verification and publication requirements. OpenAI Codex developed the arguments, implemented the proofs and checks and prepared the manuscript. The independent Codex review supplied the sharp five-site inequality example and the density proof for the counterexample. The [source review](../status-2026-12-14.md) records earlier work and the limits of the search.
