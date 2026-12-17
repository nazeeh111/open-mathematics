# Integral complementary pairs and three residue classes

[Paper](triple.pdf) · [LaTeX](triple.tex) · [Self-contained arXiv source](triple-arxiv.zip) · [Lean](Square.lean) · [Records](records/) · [Prior work](../status-2026-12-17.md)

At integral squared norms 13 and 17, all common nonzero roots of a row and its reciprocal lie on the unit circle. The proof allows arbitrary gaps. At 17 there are infinitely many integral pairs even up to changes of scale. The displayed family has coefficients of magnitude two, so it does not give new binary lengths.

## Three classes

Let $p$ be 13 or 17 and $d$ a positive integer. Take a ternary pair of norm $dp$ and divide its sites into classes modulo $h$. Suppose exactly three classes are occupied and each of the three determinants between the corresponding columns is divisible by $d$. Then either the indices lie in a coset of a subgroup of order three or four, or two differ by half a period and the pair factors with norms $d,p$. An explicit example modulo six shows why the half-period alternative matters.

At binary length $2dp$ with $d>1$ odd, a direction $(U(z^h),z^s V(z^h))$ with $U(0)=1$ in the determinant module at $d$ forces at least four active classes whenever $h\ge5$. The classes here are those of the first row and the second row shifted by $-s$ in the weight-$dp$ ternary split. At length 170, $d=5$, this leaves only four or five classes by the [minimum-energy bound](../energy170/). This is a necessary condition. Existence at 170 and the unrestricted length problem remain open.

## Exact checks

Use Python 3.11 or newer, assertions enabled. The optional rebuilds require a C++17 compiler supporting 128-bit integers and the population count, trailing zero and parity builtins of GCC or Clang. From this directory run

~~~sh
python3 -B check.py
python3 -B check.py --rerun small
python3 -B check.py --rerun weighted
python3 -B check.py --rerun all
~~~

* The default reads both transcripts, checks the budgets, evaluates every ordinary lag of every fixed pattern, computes the polynomial gcds over the rationals and checks the variable-gap formulas on all generating rays. It also tests all $12\cdot 2^{15}$ assignments of signs with first entries positive on the twelve supports of the [ternary classification](../ternary/pairs.tsv). Exactly 26 satisfy all lags.
* The small rebuild runs both searches through eleven occupied sites. The weighted rebuild runs all the stored cases including the 14-site search and the 13-site ternary control. It compares the resulting transcripts byte for byte.
* The last option also searches the full 17-site ternary case, which is much slower. The paper uses the previously proved support classification for this case. The earlier [arbitrary-span records](../ternary/records/) contain two traversals on supports. The present programs output signed patterns, so the last comparison is on the normalized signed sets.

A filename `p-N.first` or `p-N.second` records the norm and number of occupied sites. Each program takes three integers giving the number of sites, twos and threes. A site is counted once even when its coefficient has absolute value two or three. The first program chooses the least position patterns up to symmetry. The second chooses the greatest and uses a separate cone implementation. Both build on the [unweighted searches](../ternary/). In fixed rows a letter encodes its alphabet position relative to E, so E is zero, D is minus one and F is one. For variable gaps each site records the arm, radius index and magnitude or signed value. The first format supplies a separate sign mask. Each list following a slash is a generating ray in the coordinates of successive radii and the half-span. If the centre is empty, the half-span may be half-integral before scaling.

The 11-site outputs at norm 17 have three open ranges for the ratio $b/a$ in equation (9). The checker matches the two rows as polynomial identities in the gap coordinates. This includes the full interiors of the cones. Further equality cuts are tested even when the current cone admits a signing.

## Formal scope

[Square.lean](Square.lean) works over an arbitrary unique factorization domain. `GolayTriple.square_factor` assumes $J\mid D$, $J\ne0$, $J$ relatively prime to $p$, $pJ=D^2M+tb$ and $D\mid tA-bB$ for primitive lists $A,B$. It gives $J=r^2k$ with $k$ a unit, $r\mid t$ and $r\mid b$. In the paper, $b=t^*$ and the two lists come from stacking equation (6) with its conjugate. `block_primitive` covers the required coprimality step. This verifies the square extraction used in Theorem 2.1. The specialization to Laurent polynomials, root tests, searches, ternary exclusion and binary consequences are outside the formal statements.

Use Lean 4.19.0 and [Mathlib at the tested revision](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). Set `MATHLIB` to the built checkout and run

~~~sh
SRC="$PWD"
cd "$MATHLIB"
lake env lean -j1 -s 65536 -DwarningAsError=true "$SRC/Square.lean"
~~~

The axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`.

## Checks and credit

A fresh Codex review read a fixed packet of the proof, programs and records. It checked 366 fixed rows with integer pseudo-remainders and 36 records of families as Laurent identities. It also checked the difference cases through modulus 99 and the binary identities on the 90 normalized sign pairs through length ten. In that review the two programs regenerated 21 of 22 target transcripts before the CPU allowance for the first program expired. The main verification completed both programs on all these cases, including the 14-site one. A separate comparison of the two complete sets is part of `check.py`. The review also supplied the simplification to determinants alone. All checks here are internal to the project.

The paper uses amsart and includes its bibliography. Extract the archive into an empty directory and run `pdflatex -no-shell-escape -halt-on-error triple.tex` three times. The PDF was built from the unpacked source and all twelve rendered pages were inspected.

Nazeeh Abdul-Hadi developed the research framework, directed the investigation and specified verification and publication requirements. OpenAI Codex developed the proof, code and formalization, carried out the internal review and prepared the manuscript.
