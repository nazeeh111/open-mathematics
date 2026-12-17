# Spacing of the determinant congruences

[Preprint](spacing.pdf) · [LaTeX](spacing.tex) · [Self-contained arXiv source](spacing-arxiv.zip) · [Replay](check.py) · [Records](records/) · [Lean reduction](Length170.lean)

Let $C=(X+Y)/2$ and $E=(X-Y)/2$ for a binary aperiodic Golay pair of length $2m$. For $d>1$ dividing $m$, spacing $h$ means that $CQ-EP$ is divisible coefficientwise by $d$ for some polynomials with each component confined to one class modulo $h$, allowing different classes and a shift, with the first component normalized as in equation (3) of the paper.

* At $d=m$ and $m>2$ the only possible spacings above one are 2, 3 and 4. They force a binary pair at length $m$, length ten for the original pair, or a binary pair at length $m/2$, respectively.
* At length **170**, the only spacing at $d=85$ or $17$ is one. At $d=5$, the spacing is **at most four**. Equivalently, over the field of five elements, $E/C$ cannot be a monomial times a rational function of $z^h$ for $h\ge5$.

The calculations do not force any extra spacing. An unrestricted pair at length 170 has not been excluded. The main dependencies are the [short-vector bounds](../energy170/), the [three-class result](../triple/) and earlier [descent and exclusion](../length164/).

## Verifying the records

Run with Python 3.11 or later from this directory. Keep assertions enabled. The native steps use C++17 with the 128-bit integer support and bit-count builtins of GCC or Clang. The largest transient stream is 973,078,528 bytes. Allow additional temporary space for compilers and extracted records.

~~~sh
python3 -B check.py
python3 -B check.py --rerun small
python3 -B check.py --rerun full
~~~

The default checks inputs, complete sets and counts against saved traversals. The small setting adds native controls. The full setting performs the expensive enumeration in a temporary directory, including the second methods. Use `--part binary`, `--part long`, `--part six`, `--part signed` or `--part five` to select a calculation. Each ZIP contains plain records. The checks use exact integers and compare actual sets where applicable. Checking saved witnesses and counts alone does not certify that a search visited every node.

| Part | Contents | Final test |
|---|---|---|
| [binary](records/binary.zip) | Successive binary powers over all indicated residue sets | Ordinary polynomial equations at spacings 6 through 16 in Section 6 |
| [long](records/long.zip) | Weight 15 through span 23 | 22,414,060 starts at spacings 7 through 20 |
| [six](records/six.zip) | Weight 15 through span 27 | 111,437,310 starts at spacing 6 |
| [signed](records/signed.zip) | Four classes at spacing 6 | 82 remaining series give vectors of energy 10 |
| [five](records/five.zip) | Both lists of Section 8 | 759,116 and 170,484 nonempty starts at spacing 5 |

The mass-three searches normalize both endpoints, test every ordinary Laurent coefficient modulo five and compare both orders of each quotient. The [separate implementation](audit/) uses two halves of the multiplier and the two reflections on residue classes. Controls include sign rows at lengths 2, 10 and 26 checked directly at every positive aperiodic lag, and 2,008 small graph comparisons including 24 with closed paths. In the spacing-six signed test all 61,326 integral words were checked at every cyclic lag and both methods found the same 18,740 survivors of the capacity test. A signed remainder in an early prototype was corrected before the production runs. The final series are checked by polynomial multiplication, with deliberately corrupted records as negative controls.

### Spacing five

[Programs for Section 8](five/) use the weight-15 enumeration through span 33 and a second list from weight-20 classes. With a class of weight 15, [seeds.cpp](seeds.cpp) handles spans through 27 and [the wider generator](five/seeds.cpp) handles 28 through 33. The separate [inward enumeration](five/words.cc) covers all 27 spans. Both orders of the reduced ratios are kept. The [comparison](audit/compare.py) recomputes norms and determinant equations from the signed rows.

Without a class of weight 15 the three-class result forces weights 20, 20, 20 and 25. [powers.cpp](five/powers.cpp) generates the 121,634,816 binary images and [signs.cpp](five/signs.cpp) matches signed reductions. [join.cpp](five/join.cpp) projects the two lists to cosets of the space of permitted second bits and tests the remaining capacities by flow. The exact sets have 6,100 and 3,380 words before and after all subset tests. [anchors.cpp](five/anchors.cpp) and [classes.cpp](five/classes.cpp) give the same 12,102 normalized pairs. [extract.py](five/extract.py) checks the ordinary correlations modulo five and extracts the 11,960 directions.

For both lists [supports.cpp](five/supports.cpp) and [edges.cpp](five/edges.cpp) agree on the centered masks, number of queries and starts. Neither finds a closed path. At the fixed class of the second reflection, the number of nonzero sites in a single support is the projected energy, which explains the bound 15 on that mask. A fresh-context Codex review rechecked all quotient lists by series through degree 66, the period-four cover, all cyclic norms and capacity counts at period forty, and four cases by direct multiplier enumeration. The earlier spacing-six and larger-spacing reviews tested the binary traversal, signed lifting and support graph. These are internal checks.

## Formal scope

Use Lean 4.19.0 with [Mathlib at the tested revision](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). From this directory, set `MATHLIB` to a built checkout, then run

~~~sh
SRC="$PWD"
cd "$MATHLIB"
DEPS="$(lake env printenv LEAN_PATH | python3 -c 'from pathlib import Path; import sys; print(":".join(str(Path(p).resolve()) for p in input().split(":") if p))')"
cd "$SRC/.."
export LEAN_PATH="$PWD/lean:$PWD/gaps:$PWD/division:$PWD/short:$PWD/energy170:$PWD/spacing:$DEPS"
for p in lean/Golay \
         lean/Mirror \
         gaps/FoldEnergy \
         division/LaurentDiv \
         division/IntegralSupport \
         division/ModularOdd \
         division/Words \
         division/Split \
         short/Parity \
         short/OddEnergy \
         short/Binomial \
         short/Perturb \
         short/Window \
         short/Tallies \
         short/Coincide \
         short/Factor \
         short/Orbit \
         energy170/Duality \
         energy170/BinaryInput \
         energy170/Energy \
         spacing/Projection \
         spacing/BinarySpacing \
         spacing/MirrorClasses \
         spacing/Stride \
         spacing/Lag168 \
         spacing/Decimation \
         spacing/Length170 \
         spacing/Powers
do
  (cd "${p%/*}" && f="${p##*/}" && lean +leanprover/lean4:v4.19.0 -j1 -s 65536 -DwarningAsError=true -o "$f.olean" "$f.lean") || exit 1
done
~~~

[Projection.lean](Projection.lean) proves the projection and one-class dichotomy. [Decimation.lean](Decimation.lean) gives the parity descent. From the original binary lag equations, [Length170.lean](Length170.lean) proves the full-modulus result and reduces a nontrivial spacing at 17 to energy 17 or 34. Excluding these energies uses the earlier work. [Powers.lean](Powers.lean) proves the linearization and the necessary polynomial norm identity. The reported axioms are contained in `propext`, `Classical.choice` and `Quot.sound`. The full two-class argument, finite searches and signed tests are outside Lean.

## Manuscript and contributions

Extract the archive in an empty directory and run `pdflatex -no-shell-escape -halt-on-error spacing.tex` three times. The amsart source includes its bibliography. The PDF was compiled from the unpacked source and all twenty rendered pages were inspected.

Nazeeh Abdul-Hadi developed the research framework, directed the investigation and specified the verification and publication requirements. OpenAI Codex developed the arguments, computations, Lean verification and manuscript. See the [source review](../status-2026-12-17.md).
