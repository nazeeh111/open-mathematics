# Complementary divisors and short vectors for disjoint Golay rows

[Paper](energy170.pdf) · [LaTeX](energy170.tex) · [arXiv package](energy170-arxiv.zip) · [Records](records/) · [Independent check](verify170.py)

Let $X,Y$ be two sign rows of length $n=2de$ whose aperiodic autocorrelations sum to zero at each positive lag. Write $C=(X+Y)/2$, $E=(X-Y)/2$. For integral Laurent columns $(P,Q)$ with $d\mid CQ-EP$ coefficientwise, put
$$
\lambda_d(X,Y)=\min_{(P,Q)\ne(0,0)}\frac1d\sum_i(P_i^2+Q_i^2).
$$

## Results

* Reversing $Y$ exchanges $d$ and $e$ by an isometry of the full modules with their scaled Laurent inner products. Even divisors and common factors are allowed.
* Minimum one detects an integral factor in the disjoint split. If its combined support is symmetric, there are binary pairs of lengths $d$ and $n/d$. For every $2\le d\le19$, minimum one either forces descent by a known multiplier or is impossible. In the least length outside the classical family, a nontrivial integral factorization of the split would therefore require **both factor norms to be at least 20**. Below 800 this forces the split to be primitive.
* At **length 170**, both $\lambda_5$ and $\lambda_{17}$ are between three and five. Thus the lower bounds on coefficient energy are 15 and 51. There is no degree or span cutoff. For the original congruence $d\mid XB-YA$ the resulting bound $6d$ requires $A\equiv B\bmod 2$.
* **Length 170 remains open.** The classification through 169 and the separate exclusions at 212 and 244 are [recorded here](../). This search covers every pair admitting the indicated small column. We have no proof that a binary pair would admit one.

## Reproduction

Use Python 3.10 or later with assertions enabled, a C++17 compiler and the surrounding problem directory from this revision. Start in this directory.

~~~sh
python3 -B replay.py
python3 -B verify170.py ..
python3 -B exchange_examples.py
python3 -B terminal.py
python3 -B -u replay.py --rerun --build-dir "$(mktemp -d)"
~~~

The first command checks saved records, including every transfer and the final sign tests. The last command compiles all three programs, runs the searches and compares each output byte for byte. Use an empty build directory. The executables remain there. With the default temporary directory omit the entire `--build-dir` option. Negative branches require the full replay.

The [cases](cases.py) use the [classification of weight ten](../ternary/), the [short-solution criterion](../short/) and the exact tests in the parent directory. The complete replay must give the following counts.

| Search | Input | Recursive calls | Output records | Deferred triples |
| --- | ---: | ---: | ---: | ---: |
| [Primitive channels](channel.cpp) | 28 | 287,320,662 | 0 | 0 |
| [Larger coefficients](channel.cpp) | 10 | 305,252,062 | 12 | 0 |
| [Magnitudes](magnitude.cpp) | 33,347 | 1,524,567 | 112 | 976 |
| [Signed coefficients](signs.cpp) | 976 | 310,344,306 | 0 | 194 |
| [Final magnitudes](magnitude.cpp) | 194 | 899,942 | 2 | 0 |

The initial coefficient test retains 33,347 of 92,428 triples. It tracks the nonzero status of the auxiliary coefficient in the paper. A work limit transfers a case intact. The final stage has a peak of 32,885 calls per input. Including the 85 initial block patterns gives 155 distinct [first masks](records/selectors.tsv). The polynomial inversion test rejects 62 nonunits and the ordinary coefficient identity rejects 88 more. Of the [five remaining cases](records/five.tsv), two fail the first sign bit, two fail the next bit and one leaves eight assignments. All eight give combined autocorrelation $-288$ at lag four.

A separate Codex review found a missing orientation in the written argument for a coefficient of magnitude two. Both orientations occur in the enumerator. The proof now includes $2l=3i$ as well as $l=3i$. The reviewer supplied two separate Python programs (both by the author) using only the standard library. [The first](verify170.py) reconstructs the channels, prefix possibilities and transfers, checks the reported hits in the channels, derives the terminal tests separately and evaluates the ordinary lag sums. It checks records for the long negative traversals. [The second](exchange_examples.py) checks 45 exchanges, ten factorizations and eight compressions on actual binary pairs.

## Lean scope

The following files use Lean 4.19.0 and [mathlib at c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b).

| Module | Formal statement |
| --- | --- |
| [Duality](Duality.lean) | The two determinant conditions, inverse coordinate equations, Laurent pairing and mass relation |
| [BinaryInput](BinaryInput.lean) | Construction from the sign rows and ordinary lag equations, with signed row reversal, and the odd-modulus change of coordinates |
| [VectorFactor](VectorFactor.lean) | A mass-one column has constant norm and is equivalent to a first factor of the specified norm |
| [Energy](Energy.lean) | Energy ten in the modulus-five problem gives constant norm ten or a solution of energy five |
| [Terminal](Terminal.lean) | Kernel checks for the five archived pairs of masks, in both orders, with an explicit parse of the archive |

The sign of the reversed row in the formal input fixes a leading coefficient. Sign changes merely swap or negate the disjoint rows. The Lean definition `mass` denotes unscaled coefficient energy. The equation for pairing is cross-multiplied. The files have no proof placeholders or additional axioms. The classification, tiling arguments, native traversals and completeness of the five-mask list remain outside these formal proofs.

The build passes the absolute source path so that `include_str` can resolve `records/five.tsv`. To build in isolation, set `MATHLIB` to the absolute path of the built checkout and start here with the indicated Lean toolchain.

~~~sh
set -e
out=$(mktemp -d)
cp ../lean/Golay.lean ../lean/Mirror.lean ../gaps/FoldEnergy.lean ../division/*.lean "$out"
cp ../short/*.lean ./*.lean "$out"
for f in SelectorIdentity FromGolay SignParity QuadraticSigns MajoritySigns OddSignArchive \
         Walsh136 GenericPacked GenericWalsh ExactCharacterTree BinaryWitness
do
    cp "../lean/$f.lean" "$out"
done
mkdir "$out/records"
cp records/five.tsv "$out/records/"
cd "$MATHLIB"
deps=$(lake env printenv LEAN_PATH)
cd "$out"
export LEAN_PATH="$out:$deps"
for f in Golay Mirror FoldEnergy ModularOdd LaurentDiv IntegralSupport Words Split Parity OddEnergy \
         Binomial Perturb Window Tallies Coincide Factor Orbit Duality BinaryInput Energy VectorFactor \
         SelectorIdentity FromGolay SignParity QuadraticSigns MajoritySigns OddSignArchive \
         Walsh136 GenericPacked GenericWalsh ExactCharacterTree BinaryWitness Terminal
do
    lean -j1 -s 65536 -DwarningAsError=true -o "$f.olean" "$PWD/$f.lean"
done
~~~

## Paper and credits

The arXiv archive contains the single amsart source with an inline bibliography. Extract it into an empty directory and run `pdflatex -no-shell-escape -halt-on-error energy170.tex` three times. The PDF comes from this build. All 16 rendered pages were inspected.

Nazeeh Abdul-Hadi developed the research framework, directed the investigation and specified verification and publication requirements. OpenAI Codex developed the arguments, search, formal proofs and manuscript. A separate Codex review supplied the checks and mathematical correction above. The [source review](../status-2026-12-14.md) distinguishes this result from earlier work.
