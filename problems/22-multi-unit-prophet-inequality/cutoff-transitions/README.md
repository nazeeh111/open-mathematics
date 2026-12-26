# When a cutoff suffices in an adjacent comparison of i.i.d. prophet ratios

[Preprint](cutoffs.pdf) · [LaTeX](cutoffs.tex) · [Self-contained source archive](arxiv.tar.gz) · [Verification and credits](review.md)

Let $N$ be the longer horizon, $k$ the number of selections and $M=N-k$. For a known nonnegative law of finite positive mean the numerator is the optimal online reward and the denominator is the expected sum of the largest $k$ draws. At each horizon minimize the ratio over laws.

The [deletion argument](../monotonicity/) controls the cost of shortening a calibrated policy. Keeping only an upper cutoff on selection probabilities and the two integer budgets makes the cost easier to analyze. The paper asks how much is lost.

| Test for two choices at the true cutoff | Last success | First failure |
| --- | ---: | ---: |
| Strict decrease | $N=38$ | $N=39$ |
| Normalized gap greater than $1/400$ | $N=33$ | $N=34$ |

These classifications apply for every $N\ge4$. Each test fails at all larger horizons. The [original infima](../two-choice-kernel/) decrease strictly throughout.

With the cutoff estimated from the stopped loss and the selection limit removed, there are four exceptions among $k\ge4$ and $4\le M\le17$. They are $(4,15)$, $(4,16)$, $(4,17)$ and $(5,17)$. The paper proves persistence for four and five choices. A charge at a single breakpoint gives the desired comparison at $(5,17)$.

For general cutoffs the paper compares adaptive policies with a sum of independent geometric variables. It gives an explicit error for finite budgets and a uniform compound Poisson approximation for the supremum over selection budgets. The asymptotic analysis locates the first failure and last success of the estimated-cutoff test without assuming a single transition.

## Reproduce the results

With Python 3 and a C++17 compiler supporting signed 128-bit arithmetic, run

```sh
sh anc/replay.sh
```

The script uses a fresh directory and prints its location. The [summary](verified/combine.txt) records the test counts and thresholds. Run `python3 -I -B audit/negative.py` in this directory to check eighteen changes to recorded outputs.

For the Lean proof, extract the source archive and run `sh anc/verify.sh` at the extraction root. It invokes the arithmetic replay and builds the local Lean project with its pinned external dependencies. The [direct statements](anc/Check.lean) and [dependency reports](verified/lean.txt) give the exact formal scope. This includes the two initial failures, the classification through 17 rejections, the comparison of the original infima through 17 rejections and the geometric bounds. The complete two-choice thresholds, the large-budget probability approximation and the transition asymptotics have proofs in the paper.

To rebuild the paper from the extracted sources, run pdfLaTeX on `cutoffs.tex` three times. The bibliography is part of the source. To recreate the archive from this checkout, run `python3 -I -B audit/package.py /path/to/cutoffs.tar.gz` with your chosen destination.
