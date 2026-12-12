# Horizon monotonicity for i.i.d. prophets with many selections and rejections

[Preprint](transfer.pdf) · [LaTeX](transfer.tex) · [Self-contained arXiv package](arxiv.tar.gz) · [Verification record](review.md) · [Lean 4](lean/) · [Status](../status.md)

Write $v_{k,N}$ for the infimum over known nonnegative i.i.d. laws with finite positive mean of the optimal online $k$-selection reward divided by the expected top-$k$ sum. With $m=N-k$, Theorem 1.1 proves

$$
\liminf_{\min(k,m)\to\infty}
\frac{m(N-1)}{\sqrt{km/N}}\left(v_{k,N-1}-v_{k,N}\right)
\ge \frac{1}{200}.
$$

Thus some absolute $L$ suffices for strict decrease at every pair with $k,m\ge L$. This covers arbitrary relative growth, including $k/N\to 0$ and $k/N\to1$ when both budgets diverge. The argument does not give a numerical $L$. For the original question use $N=T+1$.

## How the proof works

1. A longer-horizon policy covers every quantile layer. Its live visits can be assigned labels whose pooled law is $\operatorname{Beta}(k,m)$. At each unforced visit their conditional mean gives the actual selection probability.
2. A change of beta quantiles provides deletion probabilities. Rearranging one term of those probabilities preserves the lower bound on every layer. The transfer uses the original joint history distribution, so it does not impose separate calibration on the two sides of the [shared separator](../ordered-cuts/branch-separator.md).
3. Simulate a rejection without spending an offer. If the simulation reaches the forced boundary before this happens it must remove a forced selection. A stopped martingale controls the resulting loss, including histories where a proposed skip exceeds the available probability.
4. For diverging budgets, the amount available to pay for this loss and the cost of the deletion admit different Gaussian comparisons. The former has lower limit at least $0.15515$ after normalization. The latter has upper bound $0.1501$ in the limiting comparison. The difference is greater than $1/200$.

## Reproduction

Use Python 3 with assertions enabled. The proposed actions in [upper.json](upper.json) are checked directly. The two main commands also work in the extracted archive's ancillary directory.

```sh
python3 -I -B lower.py
python3 -I -B upper.py
```

An independent upper calculation and finite tests of the stopped identity are available alongside the paper.

```sh
python3 -I -B independent.py
python3 -I -B stopped.py
```

All four programs use the standard library. The numerical comparisons in the proofs use only rational or integer calculations. The optional decimal output in the independent run is for display. These calculations certify the Gaussian constants and test the finite identities. The asymptotic reduction is proved in the paper. See the [component verification](lean/) for the Lean scope.

## What remains

The [two-choice proof](../two-choice/) is effective and covers every horizon. The [full comparison table](../README.md) includes further finite and near-capacity results. The present theorem does not settle the outstanding cases where one budget stays bounded, or identify which individual pairs lie above its threshold.

Nazeeh Abdul-Hadi selected the problem, specified the model and directed the order of attack, verification and publication. OpenAI Codex developed the proofs, programs, numerical inputs, internal checks and manuscript. No external peer review is claimed.
