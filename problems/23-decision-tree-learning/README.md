# 23 · Proper learning of decision trees

**Status on 2 December 2026 — partial result.** Nazeeh Abdul-Hadi selected the uniform membership-query problem, specified the admissible tree output and directed the comparison with the coding reduction. The general polynomial-time learner and an applicable hardness barrier remain open in this investigation. Codex developed the proofs, wrote the manuscript and implemented the checks.

[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [Lean verification scope](lean/README.md)

## A fixed-error obstruction to adaptive influence rankings

A second [paper](adaptive-greediness.pdf) ([LaTeX](adaptive-greediness.tex)) tests the split schedule suggested in Section 3 of the COLT open problem. There is an explicit family with trees of size at most exp(O(h log log h)). At error 1/32, allowing arbitrary splits for the first O(log s / log log s) levels and then selecting only from a constant number of top-influence variables requires exp(Ω(h²)) output leaves. The theorem even permits adaptively placed exceptions and additive tolerance 1/(128h) in ranking. Consequently every polynomial-size accurate tree for the family has a path with more than h/2 splits outside the top h/2. Finding those low-ranked splits efficiently remains open.

The proof counts queries into previously untouched fallback conjunctions. The first query into such a conjunction competes with a separate parity block in each layer whose gate has not yet been touched. Six [Python tests](code/deferred_greedy.py) check components and small cases, including 2,448 exact influence comparisons for fresh fallback tribes. The [Lean file](lean/GreedyGate.lean) formalizes the finite counting arguments under explicit hypotheses. The probability and Boolean influence arguments are given in the paper. The gated-parity and tribes constructions build on [Blanc, Lange and Tan](https://arxiv.org/abs/1911.07375). Priority for the adaptive extension is unestablished.

## Parity extensions and coding hardness

A character on a binary subspace can extend to many functions on the cube. Among extensions that respect the character under every subspace translation, the minimum possible exact tree size is two raised to the minimum Hamming weight of a character extension. Theorem 1 gives the exact best uniform approximation at every smaller leaf budget. The binary digit count in its formula charges the leaves spent covering inputs where the predictor has zero correlation. For minimum weight three, a four-leaf tree can agree on at most five eighths of inputs. Five leaves can reach three quarters.

Theorem 2 handles approximate symmetry. If a function is within error δ of an s-leaf tree and violates a random signed translation with probability η, put α = 1 − 2δ − 2η. For positive α, the required frequency coset contains a coefficient of magnitude at least α/s whose weight is at most floor(log₂(s/α)). A membership-query algorithm lists a witness in polynomial time given a positive lower bound on α. This extracts a sparse syndrome representative directly from certain proposed completions. It supplies neither a general learner nor hardness for learning.

Section 4 identifies a separate sufficient condition on the algorithmic side. Supplied with actual leaves of a common hidden tree covering all but ε mass, one can compile them in polynomial time. Discovering such leaves from queries is unresolved.

## Reproduce the checks

From this directory run the following commands with Python 3.10 or newer and Tectonic. The PDF is also buildable from the single LaTeX source with two standard LaTeX passes.

```sh
(cd code && python3 -B -m unittest -v test_coset_fourier frontier deferred_greedy)
tectonic paper.tex
tectonic adaptive-greediness.tex
```

The seven parity-extension tests include 56,326 positive-α cases across dimensions zero through three, every function, subspace character and nonredundant leaf budget there. A separate optimum-tree recurrence checks the frontier formula for all budgets through ten-bit parity and for every positive-minimum-weight affine coset through three variables, maximizing over all equivariant completions up to overall sign. Seeded oracle tests and exact estimator checks exercise the constructive algorithm. Its returned list contains every coefficient at the target threshold on the confidence event. It may also contain coefficients down to half that threshold.

[Lean 4.19 replay instructions](lean/README.md) cover the leaf extraction counting argument, capped-tree coverage and the popcount lower bound. The Fourier identities, probability estimates, extremal construction and learning problem are outside the machine proof.

## Literature and novelty

The [COLT open problem](https://arxiv.org/html/2206.14431) permits weakly proper output. The [almost-polynomial algorithm](https://arxiv.org/abs/2109.00637) returns a tree of at most the requested size. The [coding reduction](https://arxiv.org/html/2409.13096) uses random labeled examples under a constructed distribution. The [product-space greedy learner](https://arxiv.org/abs/2605.12983v2) has a depth-dependent exponential guarantee. We found no full resolution in the primary literature reviewed. The paper cites prior parity cancellation and heavy Fourier search. The exact frontier and robust coset extraction statements have self-contained proofs. Priority for those formulations remains unestablished.
