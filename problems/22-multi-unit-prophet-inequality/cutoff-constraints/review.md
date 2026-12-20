# Verification of the cutoff comparison

## What is being compared

The [paper](gate.pdf) concerns a sufficient estimate in a proof of [ORdős Problem 58](https://github.com/ordos-problems/ordos-problems.github.io/blob/main/api/problems/kunit-prophet-iid-monotonicity-in-T.json). The longer guarantee is fixed before the [dual transfer](../stopped-moment/) is applied to each shorter law. The model allows independent randomization, atoms and unbounded rewards of finite positive mean.

The [threshold dual](../threshold-duality/) gives the labels on the binary tree. The [earlier universal argument](../monotonicity/) estimates the cost by charging interior decisions. The [unrestricted calculation](../deletion-polynomials/) discards the selection budget. The [five-choice example](../uniform-lower-bound/) tests a bound that uses a permissible cutoff and arbitrarily many selections. The new example retains both budgets and uses the cutoff from the true longer infimum. The [public two-choice submission](https://github.com/ordos-problems/ordos-problems.github.io/pull/6) concerns the actual infima.

The constant $k^{k+1}e^{-k}/k!$ occurs in [Yan, Lemma 4.2](https://arxiv.org/pdf/1008.1843v2#page=7) as the deficit in a binomial limit. Here a supporting line in the remaining selection budget gives a bound at every state. Theorem 7.1 uses the [Brownian loss theorem and uniqueness](../gaussian-limit/) for the joint convergence. The [sharp difference theorem](../sharp-differences/) supplies the comparison of the resulting sufficient bound with the actual leading coefficient of the adjacent difference.

## Independent checks

Five fresh Codex readings examined the mathematical claims on fixed inputs. These checks are internal to the project.

1. The first reader checked the finite Poisson bound, the strict curvature correction, the fixed-capacity limit and the two-block layer guarantee. Direct rational evaluation gave an upper bound $0.496$ on the actual loss and a lower bound greater than $0.504$ on the relaxation.
2. The second reader checked the stopped variance, the adjustment depending on earlier indicators, the cost $5/8$ in the quadratic constraint and all three stopping events. A separate enumeration covered the small asymmetric pairs $(3,13)$ and $(13,3)$ and the pair $(8,8)$.
3. The third reader checked the growth-rate dichotomy, the selection budget in the lower construction, and both transition calculations.
4. The fourth reader traced the extended signed count, independence of the coupled block pairs, the two projections and the sign of the limiting residual. The manuscript now states the expectation explicitly in the mean-square binomial coupling estimate.
5. A separate reading checked the two strict inequalities, the variational derivative and the contradiction from small-time Gaussian regression. The proof now uses disjoint intervals between the infimum and supremum of each section of the monotone support. The limiting regression ratio is $4/9$.

The [first calculation](anc/check.py) uses exponential and logarithmic series and an elementary bound for the Poisson approximation. The [second](anc/alternate.py) works directly with the binomial probabilities by directed squaring and integrates the positive series on the complementary interval. Both compare squares with rational enclosures of $\pi$. Their [first](verified/check.txt) and [second](verified/alternate.txt) outputs include the finite obstruction and the transition tests. At both comparison points the squared margins exceed $10^{-7}$.

## Lean verification

[GateComplete](../monotonicity/lean/Prophet58/GateComplete.lean) defines the attainable expected payoffs by induction. The definition includes zero as an interior probability, both possible child values, and clipping. The application [Check.lean](anc/Check.lean) proves that the set at the root is nonempty and its supremum satisfies the non-strict Poisson bound. It also checks the bound for a tree satisfying the original marking and budget conditions. The [28 dependency reports](verified/lean.txt) include 26 local theorems and both applications. The only permitted axioms are propositional extensionality, classical choice and quotient soundness.

The [application checks](verified/pin.txt) reject removal or substitution of either final result and a changed application with unchanged names. The [source checks](verified/sources.txt) reject a missing module and a one-byte change. An independent Codex reader reconstructed the finite bound, tested clipping and equality at the threshold, and checked the dependency and inventory reports. The formal result is for a probability at each binary history. Conditioning on an independent policy seed extends the mathematical upper bound to randomized controls. This last step and the interpretation as a Poisson expectation are outside this Lean proof.

The strict refinement, limiting statements, numerical example, and implications for the original infima rely on the mathematical proofs and the indicated arithmetic outside this formalization. The joint limit does not provide a finite error bound on the calibrated cost.

## Publication files

Two independent extractions and three pdfLaTeX passes on each, with shell escape disabled, gave identical 21-page PDFs. Every page was inspected, with byte comparisons for unchanged renderings. The final logs contain no warnings or box diagnostics. The 38-file archive contains the amsart manuscript, two arithmetic programs, the verification script and application, and a pinned project including 29 local modules.

| File | SHA-256 |
| --- | --- |
| `gate.tex` | `9892a6df210f9c2b276267ff213257ae60ff7a4994496926d9ddc3eea3578433` |
| `gate.pdf` | `d7b84997a554baa63f735751ec5c65d5755540935bfe63b07b3188f8de713a0f` |
| `arxiv.tar.gz` | `776120a4c8ec31670a19980f13820d5de1b21a70ca18e298eb063e33a7017577` |

## Contributions

Nazeeh Abdul-Hadi selected the problem, specified the known-law model, directed the two-choice investigation and required a uniform transfer, the shared dual correction, exact tests, independent review, formalization and a reproducible publication package. OpenAI Codex developed the arguments and implementations, wrote the manuscript, carried out the computations and conducted internal reviews in separate contexts. The article has not been submitted to arXiv or externally refereed.
