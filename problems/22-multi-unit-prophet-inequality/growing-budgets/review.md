# Verification of the comparison with growing budgets

The [paper](transfer.pdf) concerns adjacent infima with the same $k$. Its conclusion is uniform as both $k$ and $N-k$ diverge. No numerical lower cutoff is inferred from the asymptotic argument.

## Review of the proof

Independent internal readers examined the finite deletion step, the convergence argument, the control calculation and the integrated proof. The checks of the model included the expectation in the denominator, the finite positive mean condition, optimal decisions with ties and the permission to change laws. The lower bound for the short horizon follows from coverage for every law.

Several details matter for replay.

* In the auxiliary count for Section 5 the original and auxiliary decisions use exactly the same action in the interior. This makes the terminal shortfall occur only on forced paths.
* In Section 6 the auxiliary uniform is sampled conditional on the current original action, independently of the flag given that action and the entire previous original history. All earlier randomizations of the control are included in that history.
* The stopped variable handles a proposed deletion that exceeds the available unmarked fraction. The [rational tree test](stopped.py) checks 75 history-dependent examples with 330 first stops of this kind. The stopped bound is strict in 16 examples.
* Both $D/k$ and $D/m$ tend to zero. The proof uses relative moments and their reciprocals. A separate numerical stress test of the beta integral included one budget as large as $10^{80}$, with the two roles reversed in another series of tests. The analytic estimates justify convergence.

## Gaussian checks

[lower.py](lower.py) evaluated $0.333419128707-0.178261048197=0.155158080510$ as a lower bound for the difference in Lemma 7.1. A separate direct rational evaluation matched the result.

[upper.py](upper.py) uses downward mass rounding and exact decimal convolution for the 96-step control. [independent.py](independent.py) instead uses an alternative arctangent identity, positive series for the normal integrals and integer convolution in base $2^{144}$. It reads the same [action table](upper.json) with SHA-256

```
a3eefc6b181363b09da0c5451a302830ed90a3f7ee5ec2d70a022e6f0a4a0be7
```

The independent computation checked 90,860 normal interval boundaries and 401 strikes. The missing mass was $2016828/10^{21}$ and the retained half absolute moment was $18972281217218943184497/(128\cdot10^{21})$. The largest upper estimate on the strike grid was below $0.000013527$ at $3.42$. Both calculations certify the $0.1501$ upper bound. The lower and upper tests then leave at least $0.00505$ before the theorem rounds the rescaled limit down to $1/200$.

## Formal and publication scope

The [Lean file](lean/Deletion.lean) compiled with warnings treated as errors against a clean source checkout of the specified Mathlib revision. Its six axiom reports use only standard Lean axioms. This is component verification. The remainder is a mathematical and computer-assisted proof.

The [submission archive](arxiv.tar.gz) contains the source with its bibliography and the two primary programs plus the control table under `anc/`. A fresh extraction compiled with three pdfLaTeX passes and shell escape disabled. The final log contained no warnings or overfull or underfull boxes. All 18 pages were inspected after rendering. The two certificate programs were run from the extracted package.

These checks were performed within OpenAI Codex and do not constitute external peer review.
