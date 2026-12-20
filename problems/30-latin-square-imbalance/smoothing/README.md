# Uniform row distances in Latin squares of prime-minus-one order

[Paper](smoothing.pdf) · [LaTeX](smoothing.tex) · [arXiv source bundle](smoothing-arxiv.zip) · [Tests](checks/) · [Lean 4](lean/) · [Attainment problem](../)

**Partial result.** For every fixed $\varepsilon>0$ and every sufficiently large prime $p$, let $n=p-1$. There is one cyclic Latin square of order $n$ with

$$
\max_{i\ne j}\left|D(i,j)-\frac{n(n+1)}3\right|
\ll_{\varepsilon}\frac{n(\log\log n)(\log\log\log n)}{\log n},
\qquad I(L)\le n^{2+\varepsilon}.
$$

The first bound is $o(n)$ for **every** row pair. Each distance sums ordinary absolute differences in positions over all symbols. This applies to infinitely many eligible orders, namely those with $p\equiv2\pmod3$. Theorem 2.3 also permits any fixed finite set of prescribed limiting errors divided by $p$ at rational row ratios, with the same uniform accuracy elsewhere.

The starting point is a shifted [Williams design](https://doi.org/10.1214/17-AOS1674) with a deleted rank. The construction uses the exact profile and first variation from [Latin squares of small imbalance](../imbalance.pdf). Products of primes let the Fourier series correct a chosen ratio while limiting their effects at other ratios. Swaps within disjoint intervals of ranks implement the changes.

## Why this does not settle attainment

At eligible orders the two allowed errors are $-2/3$ and $4/3$. Theorem 7.1 bounds the maximum absolute error from below for a class of changes to the starting design. In particular, with bounded root mean square of the columnwise maximum rank movements and $o(p)$ total variation of the mean movement in residue order, the maximum error is at least a positive constant times $p$. The quantitative version also forces a growing error for the specific construction in Theorem 2.3. It allows larger or more irregular changes and does not exclude unrestricted Latin squares.

The [deletion result](../deletions/) gives a different restriction. A repair after deleting one row and one symbol from a perfectly balanced table has imbalance at least $(\pi/36-o(1))n^3$ if the root mean square rank movement is $o(\sqrt n)$. Neither restriction applies to all squares. The first eligible order still lacking a certificate in this project is 88.

## Reproduction and coverage

Run the following from this directory, or use [the archive instructions](ancillary.txt) after extraction.

```sh
python3 -B checks/williams.py
python3 -B checks/response.py
python3 -B checks/frequencies.py
python3 -B checks/permutation.py
cd lean
lake exe cache get
lake build
lake env lean -DwarningAsError=true SmoothingCheck.lean
```

The tests compare exact formulas on 5,973 nonidentity ratios, integrate 358 signed rational cases, check the frequency decomposition and test 1,015 signed rank exchanges. A separate six-frequency illustration reduces the maximum at $p=89,251$ and increases it at $p=503,1013$. These small inputs illustrate the rounding operation with fixed parameters. The existence proof uses different parameters.

Lean 4.19.0 checks the starting distances, the inversion and sum formulas for multiplication tables, the residual estimate given a crossing set, the unique resonant ratio, coefficient arithmetic, the rank involution and its Latin property. [SmoothingCheck.lean](lean/SmoothingCheck.lean) audits 40 dependencies, including the earlier equality result. The analytic and probabilistic components and the full asymptotic theorems have written proofs. The formal files contain no admissions or new axioms.

The byline follows the parent research project. OpenAI Codex assisted with the proof, manuscript, formalization and tests. Four fresh automated reviews examined the selection argument, prime estimates, distance identities, converse and discrete realization. The paper is an unrefereed preprint.
