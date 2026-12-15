# Verification of the comparison by reward levels

## Statement and scope

The [article](layers.pdf) concerns the pointwise comparison under preservation of every expected capped count. The cap is $k$, and the horizon changes from $n$ to $N>n$. Integrating the matched counts proves exact equality of prophet denominators. Each numerator is optimized at its own prescribed law. The [general proof](../monotonicity/) allows independent infima over all laws.

The classification covers all integer parameters. The finite checks give explicit examples, including the case where the leading terms initially cancel. The proofs of the classification, fixed-law contraction, smoothing and limiting regret quotient in this paper are mathematical. The publication makes no claim of a complete Lean verification of these results.

## Two rational calculations

The finite test range contains 364 triples $1\le k\le n<N\le13$. Of these, 90 satisfy one of the universal cases by capacity or grouping. Both calculations certify the other 274. These include 66 adjacent pairs and 47 cases with $(N-k+1)/(n-k+1)$ integral.

* [Direct reward calculation](anc/certify.py) · [Log](verified/enclosures.txt). Exact bisection encloses both failure probabilities of the matched distribution. The shorter regret is bounded below by the probability of a particular loss event. A longer policy gives an upper bound on regret. The largest upper to lower ratio was at most $0.997614781$. The extra Bellman test uses the upper endpoints of both failure intervals, which can only reduce the longer reward. For all 47 integral cases the calculation also checks that its unmodified bound would be insufficient.
* [Deficit calculation](anc/independent.py) · [Log](verified/comparison.txt). A rational law with both failure probabilities rounded up is compared directly with the shorter law. Bounds for the binomial shortfall show that the matched law is stochastically larger. The code uses separate input parameters and computes the Bellman recursion in deficits from the maximum possible sum. The largest upper to lower ratio was at most $0.992850842$.
* [One triple](verified/example.txt). For $(2,3,5)$ the bisection calculation uses $s=2^{-32}$ and the second calculation uses $s=10^{-24}$. Only the latter uses the decimal parameter in the article. Neither calculation rounds an algebraic parameter and then assumes exact equality of the prophet values for the rounded law.

## Independent review and controls

Two Codex readers worked separately in fresh contexts from a fixed packet. The mathematical reader examined both the nonintegral and integral cases, the single-decision change, the limiting recursion and the passage to absolutely continuous laws. The evidence reader reconstructed the calculations and checked the quantifiers against the catalogue. Both found the mathematical argument sound. These were bounded internal AI reviews.

Both readers identified the same issue in the first version of the example search. A positive root can lie below the first positive mesh point. At very large capacities the first lower endpoint could then be zero and the check would abort. Bracketing now accepts closed endpoints. Attempts with overlapping intervals or endpoints on the boundary are retried, as are inconclusive Bellman bounds. Relative mesh widths tend to zero at fixed parameters. A [regression test](audit/regression.py) forces a zero endpoint on a small triple, checks that the attempt is rejected and verifies eventual success at higher precision. The [controls](verified/controls.txt) also check four two-sided examples and three universal cases. Both full suites reproduced the reviewed numerical results after the repair.

## Publication record

The [archive](arxiv.tar.gz) contains [layers.tex](layers.tex) and the two certificate programs. Independent extractions using three pdfLaTeX passes with shell escape disabled reproduced the same [ten-page PDF](layers.pdf). The final logs contain no warnings or box diagnostics. Every page was inspected. After reflowing the displays and clarifying the rounding rule, the three changed pages were inspected again and the other seven matched pixel for pixel.

| File | SHA-256 |
| --- | --- |
| `layers.tex` | `ff9f81ca8fce37727ff0d1bbb3ffd35e1af6ab5215e025673b3805cb17f4fb7b` |
| `layers.pdf` | `6b59f91b9ade92447651baf565e561fc51dc0971bf89302a2d8586ed0672af74` |
| `arxiv.tar.gz` | `b9651e615fb48b8468bf752c97935a85314b9f16d9f928762162b209110807f0` |

## Contributions

Nazeeh Abdul-Hadi selected ORdős 58 and specified that proposed comparisons had to be tested by exact finite certificates against the known-law experiment. He directed the investigation of horizon transfers, separate optimization, independent review and publication. OpenAI Codex developed the proofs and tests, wrote the paper and code, and conducted the internal readings in separate contexts. The paper has not been submitted to arXiv or externally refereed.
