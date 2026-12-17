# Standard periods of rank-two Hermitian forms

[Preprint](smallperiods.pdf) · [LaTeX](smallperiods.tex) · [Self-contained arXiv source](smallperiods-arxiv.zip) · [Lean](Seed.lean) · [Finite checks](check.py)

For a positive definite unimodular Hermitian form of rank two over $\mathbb Z[z,z^{-1}]$, specialize $z^k=\sigma$, $\sigma=\pm1$, then take the constant coefficient of the pairing. The resulting integral lattice has rank $2k$. Call $k$ standard for this sign when the lattice has an orthonormal integral basis.

## Results

* An infinite set of standard periods for either sign forces the form itself to be standard. Every period then works for both signs.
* For the positive sign the finite sets are exactly the divisor-closed sets containing $1,\ldots,5$. The same description holds for the periods standard for both signs. Each occurs for infinitely many forms of minimum mass two.
* For the negative sign alone, a finite set must contain $1,\ldots,5$ and be closed under division by odd factors. These conditions suffice. Theorem 1.2 also prescribes the odd positive periods independently and achieves every even positive period allowed by the resulting divisibilities. It produces infinitely many forms of minimum mass five.
* For every binary aperiodic Golay pair of length $2m$, set $C=(X+Y)/2$, $E=(X-Y)/2$ and take $d\mid m$. The module $d\mid Cv-Eu$ with pairing divided by $d$ has reduced minimum one at both signs for $1\le k\le5$. One must project the whole module. Imposing the congruence only after folding can enlarge its image, as the length-four control demonstrates.

At 170 this complements the [bound for periods at least 151](../periods/) at $d=5,17$. The realization examples are general Hermitian forms. Whether any binary pair exists at 170 remains open.

## What was checked

Run from this directory with Python 3.10 or later and assertions enabled. Only the standard library is required.

~~~sh
python3 -B check.py
~~~

A separate Codex review reconstructed the proofs and supplied the tests. It also supplied the direct odd prime-power argument in Lemma 6.1. The proof states the strict span bound for the last period range and explains the energy of each residue class in the substitution argument. The checks include the following.

* All 125 transitions in Proposition 5.1, with a separate count of twisted circuits of energy five through period 64 for each sign.
* All 126 permissible slopes at nine, including the six standard slopes, and direct tests of the prime-power constructions through selected examples up to 169.
* Simultaneous congruences through 33 in characteristic five, with repeated roots. In the example, the positive periods through 33 are $1,2,3,4,5,6,8,9,10,11,12,20$, and the negative periods are $1,2,3,4,5,6,7,10,16$.
* A degree-114 primitive binary example. Both signs give exactly $1,2,3,4,5,6,8,9,11,12,16$. The direct check runs through 228 and the [primitive rotation bound](../hermitian/) covers all higher periods.
* Two hundred finite tests of the rank and multiplicity estimates and an example explaining the odd-period restriction on the positive sign at five.
* Direct sign-row controls at 4, 8, 10 and 20. At 10 and 20 the check enumerates every projected energy-five column for both twists through period five. There are exactly $4k$ in each case.

These finite tests supplement the proofs of the infinite statements. The paper uses the classical classification of unimodular integral lattices in ranks below twelve. The [source review](../status-2026-12-17.md) describes the literature search.

## Formal scope

[Seed.lean](Seed.lean) uses Lean 4.19.0 and [Mathlib at the tested revision](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). From this directory set the path to a Mathlib checkout with its dependencies built in `MATHLIB`, then run

~~~sh
SOURCE="$PWD"
cd "$MATHLIB"
lake env lean -j1 -s 65536 -DwarningAsError=true "$SOURCE/Seed.lean"
~~~

The theorem `SmallPeriods.period_bound` starts with arbitrary integer rows, the signed period law, the coefficient congruence in Proposition 5.1 and energy five. It gives $k\le5$. The local table is checked by the kernel. The proof uses only `propext`, `Classical.choice` and `Quot.sound`. The lattice constructions, the short-vector criterion, the starting congruence from the polynomial and the period classifications are outside the formalization.

## Paper and credit

Extract the archive into an empty directory and run `pdflatex -no-shell-escape -halt-on-error smallperiods.tex` three times. The single amsart source includes its bibliography. The PDF was built from this unpacked source. All twelve rendered pages were inspected.

Nazeeh Abdul-Hadi developed the research framework, directed the investigation and specified verification and publication requirements. OpenAI Codex developed the proofs and the formalization, conducted the separate review and prepared the manuscript. This is an internal mathematical and computational audit.
