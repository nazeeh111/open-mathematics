# Horizon monotonicity for the two-choice i.i.d. prophet inequality

[Preprint](transfer.pdf) · [LaTeX](transfer.tex) · [Self-contained arXiv package](arxiv.tar.gz) · [Verification record](review.md) · [Lean 4](lean/) · [Prior work](../status.md)

For every $n\ge2$, the worst optimal ratio with two selections satisfies

$$
\operatorname{val}(2,n)-\operatorname{val}(2,n+1)\ge\frac{10^{-3}}{(n+1)^2}.
$$

The online policy knows the common nonnegative law of positive finite mean. The denominator is the expected sum of the two largest observations. The infima are taken separately. A comparison for a single fixed law would not suffice.

## Proof

For $n\ge14000$ the proof takes a compact optimizer at the shorter horizon, independently retains each of the longer offers with probability $n/(n+1)$ and interpolates the Bellman values. A discrete identity gives a signed comparison of the online interpolation error and the prophet error. Two nested probabilities of still having inventory turn the remaining time weights into a logarithmic sum. Section 6 bounds this sum using rational control certificates. This replaces the continuous approximation in the [previous paper](../two-choice-tail/).

For $2\le n<14000$ the proof uses separate bounds on both infima. A quantile policy gives the lower bound against every law. A finite law with an escaped mean, approximable by ordinary laws, gives the upper bound using the optimal Bellman recursion. The initial value at two draws is one. Section 7 explains the integer arithmetic and all rounding directions.

## Replay

Use Python 3 with assertions enabled and C++17 with an unsigned 128-bit type. Run in this directory, or in `anc/` after extracting the submission archive.

```sh
set -eu
python3 verify.py
c++ -std=c++17 -O3 search.cpp -o search
./search witness.json 3 14000 > bounds.txt
python3 combine.py bounds.txt
```

The Python control check reads [witness.json](witness.json), validates the coverage inequalities, then reports one residual for each of 51 bonus parameters. The C++ run takes much longer. To test the installation first, run `./search witness.json 3 8`. To parallelize, split the inclusive range into intervals with shared endpoints, check each exit status and pass the separate output files to `combine.py` together. It checks consistency on overlaps, coverage, each consecutive gap including the comparison from two and the claimed constant. The logged integers have denominator $2^{61}$.

[search.cpp](search.cpp) and [series.hpp](series.hpp) use floating point to propose witnesses. Only the integer checks in [proof.hpp](proof.hpp) accept them. Different builds can generate different valid bounds. Every proof run must regenerate and check the witnesses. A log alone cannot do this. To save the proposed input for a single horizon, run e.g. `./search witness.json 127 127 .055 input.txt`.

## Scope and credit

This resolves the two-choice part of [ORdős 58](https://ordos-problems.github.io/problems/kunit-prophet-iid-monotonicity-in-T.html). For three or more choices the last inventory estimate needs additional work. The [formal verification](lean/README.md) covers several components. The full proof relies on the mathematics in the paper and the certificate checkers.

Nazeeh Abdul-Hadi selected the problem, specified the model, prioritized the complete two-choice case and directed verification and publication. OpenAI Codex developed the arguments, code, certificates, internal reviews and manuscript. The paper credits Yiheng Fang's contact and cancellation arguments and distinguishes separation from the limit from comparison of consecutive horizons.
