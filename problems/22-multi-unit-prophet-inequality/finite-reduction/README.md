# A finite reduction for horizon monotonicity in i.i.d. prophet inequalities

[Preprint](transfer.pdf) · [LaTeX](transfer.tex) · [Self-contained arXiv package](arxiv.tar.gz) · [Audit](review.md) · [Lean components](lean/) · [Prior work](../status.md)

For each capacity $k$ and horizon $N$, let $v_{k,N}$ be the infimum over known nonnegative i.i.d. laws of finite positive mean of the optimal expected online reward divided by the expected sum of the $k$ largest observations.

**Corollary 1.2 gives strict decrease at every adjacent pair whose longer horizon is at least 160,000.** It applies to every $1\le k<N$. In particular every capacity of at least 159,999 satisfies the full adjacent comparison.

Write $M=N-k$ and $D=\sqrt{kM/N}$. For $k\ge5$, $M\ge2$, Theorem 1.1 gives

$$
v_{k,N-1}-v_{k,N}\ge\frac{D}{10000M(N-1)}
$$

whenever $N\ge160000$, $D\ge90$ or $k\ge64M$. The paper leaves a finite region for further investigation.

The proof splits each live visit according to a beta variable multiplying the rejection odds of its quantile label. The conditional probability that a deletion is still outstanding yields a stopped martingale. The same correction telescopes through both continuations of the calibrated dual. Quantitative bounds use relative entropy, a comparison with a normal variable, a scalar differential equation and an inequality for convex functions checked by exact arithmetic.

## Replay

In this directory or in the extracted archive's `anc/` directory run

```sh
sh replay.sh
```

The programs use Python 3.8 or later and a C++17 compiler with signed 128-bit integer support. Set `CXX` to choose the compiler. Each run prints the new directory for its outputs. The [saved trial table](bounds.txt), [rejection table](columns.txt) and [selection table](feedback.txt) are provided for comparison. The last table can vary slightly with the floating point proposals. The acceptance tests and the final comparisons use integers and rationals.

The supplementary checks use an instrumented build and a separate implementation of the spline inequalities. Run from this repository directory with a compiler supporting the undefined-behavior sanitizer.

```sh
cd audit
sh replay.sh
```

See the [audit record](review.md) for scope, the exact thresholds checked and the distinction between the proof and its formal components.
