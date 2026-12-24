# A sharp uniform cutoff bound for shortening i.i.d. prophet policies

[Preprint](lines.pdf) · [LaTeX](lines.tex) · [arXiv source archive](arxiv.tar.gz) · [Review, verification and contributions](review.md)

The [adjacent-horizon proof](../monotonicity/) shortens a policy by keeping track of one pending deletion. This paper studies the resulting cost when each decision probability is bounded by a cutoff $p$ and there are $k$ selections and $M$ rejections. The common incoming deletion probability stays the same for the two rows at a shared history.

* **Finite comparison.** Theorem 2.1 gives an exact recursion on affine functions of the incoming mass. A charge at a visit can depend on the probability of selection. The signed root test applies to the two worst-case ratios, even when the estimated gain is negative.
* **The calibrated cutoff.** With two choices and 160 draws, the supremum over policies respecting the true cutoff and both budgets exceeds the longer loss by more than $27/1000$. [Proposition 2.5](lines.pdf) also verifies a strict decrease between the original infima at 159 and 160 draws. This example shows what is lost by discarding the other calibration constraints.
* **An intermediate count.** At a fixed cutoff the supremum over selection budgets can be represented by the expected positive part of a centered or shifted count. The generating polynomial need not have only real zeros. Proposition 2.3 gives a failure of log-concavity at a reachable state. Proposition 2.4 certifies a nonreal zero at the initial state for $M=20$ and $p=3/100$.
* **Uniform limit.** Without charges, take the supremum over selection budgets and normalize by $\sqrt{Mp}$. Theorem 1.1 approximates this quantity uniformly in $0<p<1$ by a centered compound Poisson expectation depending on $Mp$. Its unique maximum $\Theta$ satisfies $0.1437165<\Theta<0.1437168$. A sequence attaining this asymptotic value needs $k\to\infty$ and $Mp$ approaching the maximizing intensity.
* **Finite examples.** Theorem 1.2 tests whether the limiting constants work at every finite budget. At $k=6$, $M=34$, $p=1/20$ the normalized payoff exceeds $0.143724$, hence also $\Theta$. These are arbitrary cutoffs. The [calibrated comparison](../cutoff-constraints/) imposes further restrictions on the cutoff and on the pooled labels. Both examples are compatible with strict horizon monotonicity.

## Reproduction

The arithmetic uses Python 3 with its standard library. Run from this directory with assertions enabled.

```sh
for name in check walk count roots shortfall fourier intensity maximum alternate
do
    python3 -I -B "anc/$name.py"
done
```

The [integer checks](anc/check.py) read the three affine witnesses. The [direct recursion](anc/walk.py) brackets the two-choice payoff using only the child state equations. The [count test](anc/count.py) verifies the loss of log-concavity for the rejection count at a reachable internal state and independently encloses its first three probabilities. The [probability](anc/roots.py) and [shortfall](anc/shortfall.py) calculations independently test the initial polynomial. The next three programs bound the Fourier tail, construct the outer bounds and certify the unique maximum. The [alternate calculation](anc/alternate.py) recomputes both finite lines and the compact intensity bounds with different enclosures. See the [recorded outputs](verified/).

Extract the source archive into an empty directory and run the following commands there with pdfLaTeX, Lean 4.19.0, Lake and the pinned Mathlib dependencies available.

```sh
for pass in 1 2 3
do
    pdflatex -halt-on-error -no-shell-escape lines.tex
done
sh anc/verify.sh
```

The [standalone application](anc/Check.lean) tests the charged and uncharged representations, simultaneous attainment by a line and a policy, the application to the original infima, the two six-choice examples, and the two-choice calculation at the calibrated cutoff. The script compares the [generated inference steps](anc/generate.py) to the archived source before the build. The Poisson limit and numerical optimization use separate mathematical and arithmetic proofs [outside Lean](review.md).

To regenerate the archive from this repository directory, run `python3 -I -B audit/package.py /tmp/lines.tar.gz`.
