# Recovering binary Golay products from repeated agreement blocks

[Paper](dyadic.pdf) · [LaTeX](dyadic.tex) · [Self-contained arXiv source](dyadic-arxiv.zip) · [Problem and current status](../README.md)

Suppose the agreement mask of a binary Golay pair of length $LM$ consists of $M>1$ identical blocks of length $L$. If the block indicator is coprime to $J_L=1+\cdots+x^{L-1}$ over $\mathbb F_2$, **$L$ is twice an odd number, $M$ is even, and the two rows come from a product of binary Golay pairs of lengths $L$ and $M$**. The number of ordered outputs is $g(L)g(M)/4$, with $g(t)$ counting ordered Golay pairs. Reversal of the second row gives the same test for the other agreement mask. A missing length $M$, for example [164](../length164/), excludes these patterns for every $L$.

The [previous inverse theorem](../product/) assumed $M\equiv2\pmod4$. If $4\mid M$, the outer mask and $J_M$ always have a common factor. The new proof divides the whole matrix of column inner products by the exact power of two in $M$. A sum of two squares gives a relation between its positive and negative degrees. The two sums let us recover separate column equations from overlapping ordinary lags. One more division recovers the signs.

With no gcd hypothesis, Proposition 6.1 tests a finite matrix over $\mathbb F_2(x^L)$, independent of $M$. For $L=2p$ with $p$ an odd prime and $2,-1$ generating the units modulo $p$, Theorem 6.2 leaves a product or equal runs of size one or $p$. Either conclusion gives descent. The theorem does not require the displayed period to be minimal. It does require repetition. A width-34 example in Section 7 shows a limitation of the rank test.

## Reproduce the finite controls

From this directory run Python 3.10 or newer with assertions enabled. No input files outside this directory or additional Python packages are needed. Each bit index is the corresponding site, starting at zero. For a binary row a set bit denotes a negative sign.

~~~sh
set -eu
for test in edges controls rank mixed columns
do
  python3 -B "$test.py"
done
~~~

| Test | Independent checks |
| --- | --- |
| [edges.py](edges.py) | Starts with all ordered short Golay pairs by ordinary integer autocorrelations and tests the boundary cases. Exhibits a nonconstant polynomial kernel vector at width 34. |
| [controls.py](controls.py) | Computes relations on inner coefficients, tests overlap at positive and negative outer degrees, and checks the examples showing why the two sums and the stronger mixed divisibility matter. |
| [rank.py](rank.py) | Computes rank by polynomial elimination. Enumerates all normalized mirror blocks for half-widths through 13 and at 17. It also treats complementary halves at 19, 23 and 29. Tests both masks without gcd or rank pruning at $(p,M)=(3,3),(3,4),(5,3),(5,4)$. |
| [mixed.py](mixed.py) | Tests the column implication through $M=20$ in steps of four. For $M=20$ there are 4,160 individual columns passing the diagonal congruence and 1,311,744 ordered comparisons on common supports. Of these 139,520 pass divisibility by four and 16,640 pass the stronger mixed test. |
| [columns.py](columns.py) | Compares the exact sets of ordered products and recovered pairs at $L=10$ by separate searches. It tests the actual signs on the original nonwrapping lags. |

For the last check, direct matching of the shorter rows uses integer evaluation in a base larger than twice the row length. The reverse search starts with the long masks and solves the binary product equation. It uses the sign constraints at the ordinary lags, without assuming the new divisibility conclusion. When the outer supports are translates, it also uses shift alignment and the [equal-run compression](../compression/), with a direct check after lifting. The output sets and all four-element fibers are checked by equality. These finite checks support the audit. No theorem in this paper depends on assuming that a program exhausted an infinite family.

| $M$ | 4 | 6 | 10 | 12 | 20 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Ordered outputs | 1,024 | 0 | 4,096 | 0 | 34,816 |

The additional unrestricted period test at $L=10,M=4$ returns 1,024 coprime outputs and 2,176 with alternating agreement. At $p=17$ the two generators fail to cover the unit group. Among the 65,536 normalized mirror words at width 34, exactly 186 nonregular words have nontrivial gcd and rank below 33. A rank deficiency alone does not imply existence.

## Lean 4

Use Lean 4.19.0 and a built [Mathlib checkout at c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). Set `MATHLIB` to its absolute path. From this directory, the following builds in a fresh directory, including [Separation.lean](../product/Separation.lean) from the earlier paper.

~~~sh
set -eu
work=$(mktemp -d)
cp ../product/Separation.lean DyadicGram.lean DyadicTail.lean ColumnSigns.lean "$work/"
(
  cd "$MATHLIB"
  export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
  for f in Separation DyadicGram DyadicTail ColumnSigns
  do
    lean -j1 -s 65536 -DwarningAsError=true --root="$work" -o "$work/$f.olean" "$work/$f.lean"
  done
)
~~~

- [DyadicGram.lean](DyadicGram.lean) checks the determinant identity, the divided Gram identity and the parity of the positive-degree sums.
- [DyadicTail.lean](DyadicTail.lean) applies the two-sided recurrence to finite chains with equal sums.
- [ColumnSigns.lean](ColumnSigns.lean) proves the column conclusion with integer polynomials, given the support and divisibility conditions. It shifts the inner products to remove negative degrees and takes the component containing site zero first.

A clean rebuild printed only dependencies among `propext`, `Classical.choice` and `Quot.sound`. There are no proof holes or problem-specific axioms. The reduction of the sequence problem to these formal lemmas, the factor reconstruction and count, the rank argument and the prime-period dichotomy are proved in the paper. There is no end-to-end formalization of the main theorem.

## Source and review

The ZIP contains the single source with an inline bibliography. In an empty directory extract it and run `pdflatex -no-shell-escape -halt-on-error dyadic.tex` three times. The PDF was built from an extracted copy and every page was inspected.

Nazeeh Abdul-Hadi developed the research framework, directed this investigation, and specified the proof, reproducibility and publication requirements. OpenAI Codex derived the arguments, wrote the verification programs and Lean proofs, checked sources and drafted the manuscript. An independent fresh-context review reconstructed the argument, tested the rank calculation and compared the finite sets in both directions. The revision distinguishes the observed column from the choice of generating column and specifies minimality of the length. This was an internal audit. No external peer review or arXiv submission is claimed.
