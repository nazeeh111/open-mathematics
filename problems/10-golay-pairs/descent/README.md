# Finite descent for binary Golay pairs and the case of three exceptional rotations

**Unrefereed preprint · 20 December 2026 · Investigation paused**

[Paper](descent.pdf) · [LaTeX](descent.tex) · [Standalone source package](descent-arxiv.zip) · [Test output](controls.txt) · [Source and certificate review](../status-2026-12-20.md)

A binary aperiodic Golay pair consists of two sign rows of length $n$ whose two autocorrelations sum to zero at each positive lag below $n$. All products use ordinary overlap. Whether a length outside $2^a10^b26^c$ occurs remains open. The first unresolved candidate in the project is **170**.

## Results

Normalize the first signs to $+1$. Expand the half-sum and half-difference by the unique rational rotations of equation (2). Let $e$ be the number of parameters outside $0,\pm1$ and $k$ the number whose reduced denominator has an odd prime factor. A parameter of $1/2$ contributes to $e$ alone. A parameter of $1/5$ contributes to both. These are counts of positions.

| Result in the paper | Conclusion |
|---|---|
| Theorem 1.1(1) | If $e>0$ and $n>2^{10e-4}$, then $n$ is a product of two strictly smaller binary Golay lengths greater than one. |
| Theorem 1.1(2) | If $e>0$, some $n'\le\min(n,2^{(10e-4)^2})$ has the same odd part and admits a pair with the same signed exceptional list in order. |
| Corollary 1.2 | For fixed odd $m$ and fixed $k$, the exponents $a\ge0$ for which $2^a m$ admits such a pair form an empty set or an integer interval from a computable minimum onwards. |
| Theorem 7.1 | For exactly $e$ exceptions with $0\le e\le3$, every parameter is dyadic and the possible lengths are exactly $2^j10^e$ for $j\ge0$. |

The proof matches singular rotations at each denominator prime. It controls nested matches by a two-by-two matrix identity over the residue field. The resulting relations on delays force repeated exponents in the expansion. This leaves only a bounded number of ordinary sign rotations inside the matched intervals. Cutting at the others gives a tiling of an integer interval. Shortening sufficiently long gaps between the mixed radix digits preserves every coefficient cancellation, including zeros outside the support.

The existence test can be very large. The [earlier list bound](../poles170/) gives $e\le k+\lfloor\log_5(2^k m)\rfloor$. Apply Theorem 1.1(2) to each positive $e$ up to that bound and test the finitely many possible lengths and sign rows. The empty list occurs at length one and its doublings. Doubling preserves a signed exceptional list, so finding the first exponent settles the whole ray for a given $m,k$. There is no uniform upper bound here on $k$ for a hypothetical counterexample. At odd part 85 the existing lower bound is [five](../fourpoles/) and at length 170 it is [six](../poles170/).

## Reproduction

Run from this directory in a checkout of the repository, using Python 3.10 or later with assertions enabled. Dependencies are the standard library and two neighboring project modules. The expected output is tracked. The example checks do not enter the proof as an exhaustive search.

~~~sh
set -eu
work=$(mktemp -d)
python3 -B controls.py > "$work/controls.txt"
cmp controls.txt "$work/controls.txt"
python3 -m zipfile -e descent-arxiv.zip "$work"
cmp descent.tex "$work/descent.tex"
cd "$work"
for pass in 1 2 3
do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error descent.tex
done
~~~

[Local checks](local_check.py) implement exact integer matrix products, splitting, both choices of matching order, the centered shear test, erasure and signed-delay groups. The tests exercise a constant interchange in characteristic two, two nested arcs with identical projected endpoints at five, and three rejected perturbations.

[Controls](controls.py) start from ordinary sign rows. They check their lag sums, recover the list by peeling, multiply it back, split into blocks and check the packed sign pairs. XOR and population counts compute the ordinary overlaps. Literal summation cross-checks the results through length 52.

* The 374 inputs comprise all 32 and 272 initially normalized pairs at 10 and 20, 64 symmetry variants of a length-26 seed, and six products at 52, 100, 260 and 676. Seeds come from [Borwein and Ferguson](https://doi.org/10.1090/S0025-5718-03-01576-X). At 37 two projected intervals can share a split endpoint. A one-bit sign change at each length fails the lag test.
* Eight examples at $2^j10^e$ for $0\le e\le3$ and $j=0,1$ pass all 3,325 positive lags combined. Lowering a gap of nine binary digits to eight gives lengths 51,200 and 25,600. Both pass every lag and have the same exceptional list $(1/2,1/2)$. A separate sparse matrix test preserves two canceled sites under a change of place value.
* Independent coordinate expansion of $LL^\mathsf T$ checks all 127 sign lists for $0\le r\le6$. In particular the numbers of nonzero formal matrices are 16, 44 and 120 for $r=2,3,4$.

The [164 archive replay](../length164/reproduction.md), the [direct sign check](../length164/direct_signs.py) and the [earlier denominator calculations](../status-2026-12-20.md) have separate inputs. No unfinished search at 170 is used here.

## Formal scope

Checked with Lean 4.19.0 and [Mathlib revision c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). Set `MATHLIB` to the built checkout and run from this directory.

~~~sh
set -eu
src="$PWD"
cd "$MATHLIB"
deps=$(lake env printenv LEAN_PATH | python3 -c 'from pathlib import Path; import sys; print(":".join(str(Path(p).resolve()) for p in input().split(":") if p))')
cd "$src"
for file in Shorten.lean Three.lean
do
  LEAN_PATH="$deps" lean +leanprover/lean4:v4.19.0 -j1 -s 65536 -DwarningAsError=true "$file"
done
~~~

* [Shorten.lean](Shorten.lean) defines the column coefficients recursively over a field. `GolayDescent.shorten` constructs lifted delays for a word with positive delays, nonzero rotations and invertible rotation weights. It assumes the original support has the stated high and low parts and both place values exceed $2^s L$, where $s$ is the word length and $L$ bounds the absolute low parts. It preserves the ordered rotations, positivity and coefficients at corresponding sites, and excludes any new nonzero site. In Lemma 6.2 use $V_i R(1)$ and $L=P-1$.
* [Three.lean](Three.lean) proves the numerical consequence of the two-term recurrence for $r\ge4$, the two rational quadratic estimates for $r=2,3$, and the last two numerical comparisons for $r=1$.

No proof placeholders or added axioms are used. The printed dependencies are contained in `propext`, `Classical.choice` and `Quot.sound`. The local matching, shear and counting arguments, mixed radix tiling, the reflection reduction and the assembly of the main theorems remain mathematical proofs outside these Lean files.

## Credit and audit

Nazeeh Abdul-Hadi developed the research framework, selected and directed the investigation, and specified the verification and publication requirements. OpenAI Codex developed the mathematical arguments, formal lemmas, software and manuscript. Separate Codex reviews examined the prime-by-prime proof, overlap count, packing, quantitative bounds and the three-exception application. The revised paper distinguishes preservation of the exceptional list from ordinary packing, keeps the constant interchange at two and states why an active binary digit survives. The reviews were internal. No external peer review or publication priority is claimed.
