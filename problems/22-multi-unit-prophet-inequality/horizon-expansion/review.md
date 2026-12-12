# Verification of the horizon comparison and expansion

This record concerns the known-law, nonnegative i.i.d. infima with $0<\mathbb E X<\infty$. The online decision can use the law and all preceding observations. The prophet takes the largest $k$. Both are evaluated in expectation. All the comparisons allow the minimizing law to change. The full adjacent theorem remains open in this investigation.

## Mathematical review

Four independent internal readings used the original problem and an immutable draft with the input data. One covered the compact optimizer and finite identities, one the two mesh estimates and asymptotic deductions, one the numerical separation and one the projection obstruction. The review separated the following checks.

1. The policy used to recover the infimum covers every quantile simultaneously. Changing forced cutoffs to the positive body probability preserves the total forced mass, and the contact at the last layer uses the derivative before modification. The proof distinguishes the terminal mean of unused slots from the probability of any unused slot. The latter controls the variance.
2. The integration against the two contact equations gives the sign $+U_0-C$ in (3.5). The review yielded the decomposition (3.6), which strengthens the signed correction in Corollary 3.2. It gives a positive correction even at finite horizon. The same-law margin in (3.7) is a different expression. Its sign is undetermined in general.
3. The slope estimate translates a monotone function of time. It covers jumps of the distribution, without assuming a density. The comparison uses prices at a fixed slot count. Only rows with more than one slot need the support bound in the differential system. The signed order of the two comparisons in (4.8) forces convergence of the leading coefficients by a dyadic argument.
4. The residual for increments of two and three keeps the oscillating weights that would be lost in an ordinary expansion. An integer check of the cell formula covered all 739,800 starting points for $1\le n\le400$ and $1\le d\le9$. The proof of Lemma 5.1 uses a primitive bound valid for $d\ge2$. For one choice, the scalar check in Section 7.1 rules out obtaining the adjacent sign by optimizing only this nonnegative majorant. It does not exclude a stronger estimate for larger capacities. Its nine rational ceilings and the weighted sum 15849 were rechecked separately.
5. For unbounded $k$ we used the [growing-budget paper](../growing-budgets/transfer.pdf), Theorem 1.1 and Section 5. The [earlier record](../growing-budgets/review.md) describes the separate checks of its two Gaussian bounds. The application here uses the theorem only when the shorter rejection budget also diverges. In the bounded shorter-rejection case the longer rejection budget must diverge. These subsequence arguments provide no common explicit threshold.

## Separation in Section 6

The entropy calculation uses the label law at a uniform time. In the reference process the label kernels remain adaptive and the Bernoulli choices for the count are independent. The two logarithmic Poisson bounds, signs of the Taylor remainders and trapezoid error were checked separately. The [main calculation](constants.py) and [integration by parts check](audit/entropy.py) both give the strict constants used at $k\ge576$.

For $1\le k\le575$, [lag.cpp](lag.cpp) passed with undefined-behavior diagnostics enabled. A clean run of the ancillary sources gave the same [table](bounds.txt), with SHA-256

```
20be97fba8d4158c7de6c285413e7bf7ca4abb0dab509fb4885c5e865d6747ff
```

An [independent program](audit/independent.py) constructs each hull by maximum rational slopes. It bounds the Poisson mass at zero along the whole grid by an upper series for $\exp(-1/64)$ and directed rounding at scale $2^{1280}$. The higher masses are rounded up using the recurrence from zero. The resulting prophet lower bounds were tighter by 129 to 2611 units of $2^{-42}$. Every area upper bound was smaller than the one in the main calculation.

A [second recursion](audit/independent.cpp) uses separate old and new arrays, binary search on the integer slope thresholds and direct convex combinations. It matches all 575 online numerators through 2,198,726,400 updates. The [comparison](audit/compare.py) checks both certificates. The tightest case is $k=1$. Even an additional $136855/10^9$ in the required $k/10000$ separation is allowed by every integer test. A [direct check](audit/tightest.py) uses the exponential distribution and scans every action for that row.

## Uniform rejection deletion

At three selections in 100 observations the [joint test](deletion.py) gives a lower bound of $2021906653193604037/2^{61}$ on the actual long infimum and an upper bound of $2021906650632383498/2^{61}$ on the joint guarantee. This calculation makes no hypothesis that the maximizing words are Markov. Live time is an upper bound on the right derivative of coverage at zero for an arbitrary word distribution, since some visits may have selection mass zero. The proof states the direction explicitly.

The [independent enumeration](audit/words.py) recomputes the lower bound, assigns the long and short scores directly, and checks the short contribution for all 161,700 long words and 15,684,900 deletion choices by grouping deletions with identical images. It obtains the same upper bound. This transfer fails by more than $10^{-9}$. It gives no violation of the infimum comparison.

## Build, formal scope and credit

The [submission package](arxiv.tar.gz) contains the [single LaTeX file](comparison.tex) with bibliography and the ancillary verification sources and inputs. Extraction into a fresh directory and three pdfLaTeX passes with shell escape disabled produced [20 pages](comparison.pdf). The last log was free of warnings and box diagnostics. Each rendered page was inspected. The [Lean development](lean/) checks recursive finite identities. All 18 axiom reports contain only standard Lean axioms. The pre-existing Mathlib dependency checkout warned of four deleted files in the auxiliary LongestPole directory. Its revision matched the pin and the Mathlib sources, toolchain and lakefile were unchanged. The verification used the installed compiled dependencies. The proof of the theorems as a whole is a mathematical argument with exact ancillary calculations.

Nazeeh Abdul-Hadi selected the question, fixed the probability model and success criteria, and directed the investigation, verification and publication. OpenAI Codex developed the arguments, prepared the manuscript and code, and ran the internal reviews in separate contexts. Fang's two-choice work motivated the first-order comparison. These checks do not constitute external peer review or establish priority.
