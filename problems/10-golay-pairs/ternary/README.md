# Primitive ternary complementary pairs and binary Golay products

[Paper](ternary.pdf) · [LaTeX](ternary.tex) · [arXiv source](ternary-arxiv.zip) · [Signed representatives](pairs.tsv) · [Lean packing theorem](WeightSeventeen.lean)

A pair of ternary rows has entries in $\{0,1,-1\}$ and weight equal to the number of nonzero entries in both rows together. The two autocorrelations must cancel separately at each ordinary positive lag. A primitive pair has no decomposition into factors of weights greater than one under the product of Section 2. The equivalences include independent translations and reversals and common changes of scale.

## Arbitrary lengths

The classification through weight 19 imposes **no bound on length**. Reduced length is one plus the span after translating the two rows to start at zero and removing their common spacing. We assign length one to the two monomial cases.

| Weight | Primitive classes | Largest reduced length |
| ---: | ---: | ---: |
| 1 | 1 | 1 |
| 2 | 1 | 1 |
| 5 | 1 | 3 |
| 8 | 1 | 9 |
| 10 | 8 | 14 |
| 13 | 7 | 19 |
| 16 | 15 | 29 |
| 17 | 12 | 33 |

All other positive weights through 19 have no primitive pair. Within this range, primitive pairs on the same supports are equivalent. The table verifies the finiteness and support conjectures in the [prior work](../status-2026-12-14.md) in this range. The decision theorem in Section 2 gives an algorithm for any fixed weight. It does not prove finiteness simultaneously for all weights.

A separate classification covers **symmetric rows** at every weight strictly between 5 and 100. There is one class at weight 16 and two at weight 25. No other weights in that range occur. It uses the [symmetric-row theorem](../skew/skew.pdf).

## Binary consequences

For a binary Golay pair $F=(X,Y)$ of length $n$ and an odd divisor $d>1$ of $n$, a short solution consists of two integral Laurent polynomials $A,B$ such that $d$ divides every coefficient of $XB-YA$ and the sum of the squared coefficients of $A,B$ is $2d$. See the [short solution criterion](../short/).

* At $d=13$ a short solution forces a pair of length $n/26$. Section 6 counts all such outputs, including the possible dilations of the length-26 seed.
* At $d=17$ no short solution exists at any binary length. A separate packing argument shows that translated and reflected copies of any one of the 24 weight-17 shapes under a fixed additive map injective on that shape cover at most $17/18$ of an interval or a finite abelian group. Two copies modulo 36 attain equality.
* At length $2m$ with $m>1$ odd, the two norms in a nontrivial integral product of the disjoint split column must both be at least 25. In particular, the split is primitive for $m<625$. At **170**, any solution would therefore require a primitive pair of weight 85. This leaves existence at 170 and the general binary length question open.

## Replaying the calculation

Use Python 3.10 or later with assertions enabled, a C99 compiler and a C++17 compiler supporting 128-bit integers. Run these commands in this directory. They use the Python standard library. Temporary directories must allow execution of the compiled programs.

```sh
set -e
python3 -B catalog.py
python3 -B channels.py
python3 -B squares.py
```

The first command checks both sets of records, computes the signings from the supports and compares them with [pairs.tsv](pairs.tsv). The two trivial classes are implicit. Entry numbers start at one, excluding the header. The other commands reproduce the interval and symmetric-row calculations.

**For full negative coverage** rebuild both traversals and compare all outputs byte for byte. Allow several hours for this step.

```sh
python3 -B catalog.py --rerun
```

[First traversal](first.cpp) and [second traversal](second.cpp) make different choices of canonical orientation, pivot and order of comparison. Both enumerate cones of possible distances, using the alignment exclusion for even weights. The programs are intended only for the weights in the driver. Their final-weight call counts provide additional checks.

| Weight | First | Second | Distinct support pairs |
| ---: | ---: | ---: | ---: |
| 16 | 79,896,820 | 81,799,994 | 15 |
| 17 | 626,787,025 | 642,773,881 | 12 |

### Independent checks

Two fresh-context reviews examined the classification and applications separately. Their tests below use the local manuscript, code and records. The sanitizer run needs a Unix-like environment and a compiler supporting the undefined behavior sanitizer.

```sh
set -e
for test in verify replay windows finite packing fast energies lemmas binary
do
  python3 -B "audit/$test.py"
done
```

* [Joint signs](audit/verify.py) enumerates sign vectors independently and scans all reduced spans through eleven in the search range. [Replay](audit/replay.py) runs the small cases and checks the successful layouts of weights 16 and 17 with instrumentation. The latter check only sees layouts arising from reported successes. It cannot replace the full traversals.
* [Start histories](audit/windows.py) reconstructs the interval argument on 344 orientations plus 16 at weight 25. [Direct exact cover](audit/finite.py) tests 372,182 finite instances with at most eight tiles. It finds the predicted 96 successes.
* [Packing](audit/packing.py) compares the support, manuscript and Lean tables, checks all local witnesses, verifies sharpness and tests 128,056 injective shape and map choices in small groups.
* [Binary search](audit/fast.py) compiles the [ordinary-lag checker](audit/search.c) and reproduces the normalized inputs at lengths 10, 20 and 26. [Energy](audit/energies.py), [structural checks](audit/lemmas.py) and [binary outputs](audit/binary.py) test the congruences, examples, seed multiplicities, dilations and the need for the specified row reversal at length $20d$.

### Lean 4

Use Lean 4.19.0 and a built [mathlib checkout at c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). Set `MATHLIB` to its absolute path. Start in this directory.

```sh
set -e
out=$(mktemp -d)
cp ./*.lean "$out"
cd "$MATHLIB"
deps=$(lake env printenv LEAN_PATH)
cd "$out"
export LEAN_PATH="$out:$deps"
for f in NoCover Packing WeightSeventeen
do
  lean -j1 -s 65536 -DwarningAsError=true -o "$f.olean" "$f.lean"
done
```

[NoCover](NoCover.lean) and [Packing](Packing.lean) prove the abelian group argument. [WeightSeventeen](WeightSeventeen.lean) checks all 24 templates in the kernel. The final theorems `weight17` and `packing17` exclude a covering even in infinite groups and give the finite bound in a set containing the copies and their test sites. The only reported dependencies are `propext`, `Classical.choice` and `Quot.sound`.

The interval containment of the test sites, sharpness, identification of the templates with the records, completeness of the two native searches, symmetric classification, interval calculations and new binary applications are outside this Lean proof. The [earlier Lean development](../short/) establishes the underlying determinant criterion from ordinary binary autocorrelations.

## Manuscript and contributions

The [submission ZIP](ternary-arxiv.zip) contains one amsart source with an embedded bibliography. Extract into an empty directory and run `pdflatex -no-shell-escape -halt-on-error ternary.tex` three times. The committed PDF comes from this build. All 22 rendered pages were inspected.

Nazeeh Abdul-Hadi developed the research framework, directed the investigation and specified verification and publication requirements. OpenAI Codex developed the arguments, programs, formal proofs and manuscript. Separate Codex reviews provided the independent checks in this directory.
