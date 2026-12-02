# 23 · Proper learning of decision trees

**Status on 2 December 2026 — partial result.** Nazeeh Abdul-Hadi selected the uniform membership-query problem, specified the admissible tree output and directed the comparison with the coding reduction. The general polynomial-time learner and an applicable hardness barrier remain open in this investigation. Codex developed the proofs, wrote the manuscript and implemented the checks.

[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [Lean verification scope](lean/README.md)

## What the paper proves

A character on a binary subspace can extend to many functions on the cube. Among extensions that respect the character under every subspace translation, the minimum possible exact tree size is two raised to the minimum Hamming weight of a character extension. Theorem 1 gives the exact best uniform approximation at every smaller leaf budget. The binary digit count in its formula charges the leaves spent covering inputs where the predictor has zero correlation. For minimum weight three, a four-leaf tree can agree on at most five eighths of inputs. Five leaves can reach three quarters.

Theorem 2 handles approximate symmetry. If a function is within error δ of an s-leaf tree and violates a random signed translation with probability η, put α = 1 − 2δ − 2η. For positive α, the required frequency coset contains a coefficient of magnitude at least α/s whose weight is at most floor(log₂(s/α)). A membership-query algorithm lists a witness in polynomial time given a positive lower bound on α. This extracts a sparse syndrome representative directly from certain proposed completions. It supplies neither a general learner nor hardness for learning.

Section 4 identifies a separate sufficient condition on the algorithmic side. Supplied with actual leaves of a common hidden tree covering all but ε mass, one can compile them in polynomial time. Discovering such leaves from queries is unresolved.

## Reproduce the checks

From this directory run the following commands with Python 3.10 or newer and Tectonic. The PDF is also buildable from the single LaTeX source with two standard LaTeX passes.

```sh
(cd code && python3 -B -m unittest -v test_coset_fourier frontier)
tectonic paper.tex
```

The seven tests include 56,326 positive-α cases across dimensions zero through three, every function, subspace character and nonredundant leaf budget there. A separate optimum-tree recurrence checks the frontier formula for all budgets through ten-bit parity and for every positive-minimum-weight affine coset through three variables, maximizing over all equivariant completions up to overall sign. Seeded oracle tests and exact estimator checks exercise the constructive algorithm. Its returned list contains every coefficient at the target threshold on the confidence event. It may also contain coefficients down to half that threshold.

[Lean 4.19 replay instructions](lean/README.md) cover the leaf extraction counting argument, capped-tree coverage and the popcount lower bound. The Fourier identities, probability estimates, extremal construction and learning problem are outside the machine proof.

## Literature and novelty

The [COLT open problem](https://arxiv.org/html/2206.14431) permits weakly proper output. The [almost-polynomial algorithm](https://arxiv.org/abs/2109.00637) returns a tree of at most the requested size. The [coding reduction](https://arxiv.org/html/2409.13096) uses random labeled examples under a constructed distribution. The [product-space greedy learner](https://arxiv.org/abs/2605.12983v2) has a depth-dependent exponential guarantee. We found no full resolution in the primary literature reviewed. The paper cites prior parity cancellation and heavy Fourier search. The exact frontier and robust coset extraction statements have self-contained proofs. Priority for those formulations remains unestablished.
