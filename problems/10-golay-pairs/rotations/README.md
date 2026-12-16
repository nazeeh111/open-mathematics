# Rational rotations for binary Golay pairs with few exceptional stages

[Preprint](rotations.pdf) · [LaTeX](rotations.tex) · [Self-contained arXiv source](rotations-arxiv.zip) · [Related work](../status-2026-12-15.md)

Normalize both initial signs to one and write the first column as the half-sum and half-difference. In the unique product of a unit delay and a rational rotation at each stage, call a parameter outside $\{0,1,-1\}$ exceptional.

* With exactly two exceptions, both have magnitude $1/2$ and occur at the centers of disjoint triples in the nonzero list. Each triple is equally spaced in the full list. The possible lengths are exactly $25\cdot2^a$ with $a\ge2$.
* If the odd part has at most two prime factors with multiplicity, a decomposition using only dyadic parameters exists exactly at lengths $2^a5^b$ with $0\le b\le2$ and $a\ge b$.
* At every length $85\cdot 2^a$, at least three parameters have an odd prime in their reduced denominators. Somewhere a denominator has a prime $p\equiv1\pmod4$ other than 5 and 17. These restrictions leave the unrestricted case at 170 open.

## Exact checks

From this directory, use Python 3.10 or later with assertions enabled. No third-party packages are needed.

```sh
python3 -B checks.py
python3 -B poles.py
python3 -B independent.py
```

* [checks.py](checks.py) constructs sign rows at lengths 10, 100 and 200, tests every ordinary lag, and recovers the rational list. It checks the switch and order arguments on 2,160 base products, including 4,752 double switches in different gaps and 12,936 in the same gap. The control with gap lengths 3, 2, 5, 4, 8 exhibits the failure of an estimate when a signed relation is allowed. The script also exercises Gaussian valuations, reflection modulo five and the parity calculations for disjoint and nested intervals. These bounded tests supplement proofs for unbounded exponents.
* [poles.py](poles.py) reproduces the three possibilities for the two denominators with odd parts in Section 6, the absolute coefficient tables and the four successive divisions. It uses different place values to track independent delays.
* [independent.py](independent.py) uses divisor enumeration, path products and independent exponent coordinates. The raw absolute sums for the two table rows are 1,136 and 348. All 128 terminal histories for two independent delays have 42 occupied first-column positions before specialization. The script checks the single-delay identities including all 64 midpoint tests. The proof in the paper explains why the symbolic cases cover arbitrary positive delays, including equalities.

Two fresh Codex reviews checked the proofs separately. The second review identified an additional order of division following the midpoint operation. Its test has constant term one. The text and independent script include this case.

## Lean 4

Use Lean 4.19.0 and [Mathlib at the tested revision](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). With the current directory and the compiled Mathlib dependencies on `LEAN_PATH`, run

```sh
set -e
for f in Gate Decomposition BinaryChain
do
    lean -j1 -s 65536 -DwarningAsError=true -o "$f.olean" "$f.lean"
done
```

[Gate](Gate.lean) handles one delay. [Decomposition](Decomposition.lean) proves extraction and uniqueness at a fixed length. [BinaryChain](BinaryChain.lean) proves `RationalGolay.binary_chain` from two sign rows with the original finite sums. It includes normalization, the exact number of stages and the product of their squared norms. Its printed axioms are `propext`, `Classical.choice` and `Quot.sound`. The exceptional-stage classification, valuation arguments and case eliminations are mathematical proofs outside Lean.

## Building the paper

Unpack the submission archive in an empty directory and run `pdflatex -no-shell-escape -halt-on-error rotations.tex` three times. The archive contains the complete source, with its bibliography inline. The compiled PDF has 19 pages.

Nazeeh Abdul-Hadi developed the research framework, directed the investigation and set the verification and publication criteria. OpenAI Codex developed the proofs, programs and Lean formalization and prepared the manuscript.
