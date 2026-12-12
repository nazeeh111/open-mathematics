# Verification record for the four-choice theorem

We checked the [paper](four.pdf) against the original optimization over known i.i.d. laws of finite positive mean on $[0,\infty)$. The numerator is the optimal expected sum with at most four choices. The prophet selects the largest four. Both infima allow a different law at every horizon.

## Long horizons

A fresh reader reviewed the representation, posterior, beta estimates, forced boundary, interpolation and integer table in Sections 1–4. The proof charges both successor positions together. Affine continuation outside the grid uses the nonnegative slopes of the two updates and their weighted mean one. The forced correction is paid at entry. The analytic lower bound for $mg$ at $N=1800$ is $1535987/180000000>0.008$ and improves with $N$.

The primary [grid](upper.cpp) gave a root of 59.984011058 and right slope 0.304378920. The checker now uses the strict comparison in (4.5). The earlier non-strict test had slack of 942 integer units. An [independent program](audit/grid.cpp) rebuilds the concave majorant by maximal secants and uses binary search to test both endpoints and all four slope pairs separately for each of 2,311,200 cells. All 18,489,600 inequalities passed. The smallest unscaled slack was zero. [Rational tests](audit/constants.py) give the interpolation and tail constants and bound the original reward integral between 1.11787603399036722512 and 1.11787603399036722513.

A second reader derived the correction, integrated residual and offline expansion in Section 5 independently. The [primary check](lower.py) uses integer Taylor bounds, tests all rate knots and augments them by every positive multiple of $1/2000$ through 22. The correction is affine between rate knots, so a uniform mesh alone would leave a gap. The checker applies a $10^{-20}$ allowance also to the two saturation tests. The earlier unguarded comparisons had excesses above $10^{-5}$ and 1 respectively. The guarded checks passed. See the [rounding checks](audit/errors.py).

The primary minima before analytic allowances, in billionths rounded down, are 894550002 for $v_4/B$ and 191498775 for $(w_4-0.89454Y)/B$ on the augmented mesh. The variation coefficient divided by $\min(x,1)$ is below 69. A separate [uniformization calculation](audit/coverage.cpp) used nonnegative matrix series and found the same minima to the printed precision. It tested 1,442 knots including endpoints, 45,440 positive test points and 98 discrete-policy examples at seven horizons, including 1,800 and 1,801. The floating-point calculation is a diagnostic. The proof uses the integer calculation and the estimates of Section 5.

## Finite witnesses and the restricted example

The [finite calculation](search.cpp) checks the policy and law via [proof.hpp](proof.hpp) before reporting each enclosure. It completed 1,796 horizons, giving 1,795 internal gaps, plus comparison with $r_4=1$. The smallest integer gap was 160532805516 at 1,799 versus 1,800 draws. After multiplication by the square of the longer horizon, the minimum integer gap was 518672407586787552 at 507 versus 508. The denominator in both reports is $2^{61}$. The SHA-256 of the [complete table](bounds.txt) is

```
43145008336e45071a3a068b784374d38a4ed1e89bc87c7c8f9591f5e7c8aa74
```

A third reader audited the arithmetic in Sections 6 and 7. An [alternate verifier](audit/finite.py) advances the policy one observation at a time, uses direct binomial sums and checks the upper witness using prefix sums at 256 fractional bits. It passed 13 regenerated witnesses from 5 to 1,800, including both ends and the iteration change at 500. The [join tests](audit/joins.py) reject incomplete coverage and one-unit violations at the first, second and last comparisons.

For the [odds example](odds.py), the alternate verifier evaluated the seven-draw prophet by enumerating all 2,187 sequences. It checked the eight-draw lower bound by direct Bernstein multiplication and degree elevation. Both methods give twelve successful intervals, maximum depth six and minimum coefficient $24941021629/48103633715200000$. This check concerns the stated class of three-point laws only.

## Integrated audit

A fourth reader checked the assembled proof and archive. The [adjoint calculation](audit/adjoint.py) uses positive uniformization and interval arithmetic to reproduce the two reported lower bounds on all 45,440 test points. A [direct finite calculation](audit/direct.py) integrates the cutoffs over the actual time cells, propagates masses with 160 fractional bits and checks all quantiles by concavity and binomial tangents at nine individual horizons from 1,800 to 10,139. It also checks all adjacent inequalities in the saved table.

The [ordinary-law check](audit/ordinary.py) replaces a body draw with probability $2^{-128}$ by the height $2^{128}c$, where $c$ is the escape in the certificate. It uses 448 fractional bits with directed rounding. At 5, 6, 507, 508, 1,799 and 1,800 draws, the program verified the lower policy and obtained a valid upper bound at the reported endpoint from this ordinary law alone. These samples include the smallest scaled gap and the final finite pair.

## Build and scope

The [arXiv archive](arxiv.tar.gz) was extracted into a fresh directory. Three pdfLaTeX passes with shell escape disabled produced the [PDF](four.pdf). The final log contained no warnings or overfull or underfull boxes. Every page was inspected as a rendered image. Unchanged pages were compared pixel for pixel with earlier inspected builds. The complete numerical replay used the same ancillary sources and inputs, checked byte for byte after extraction. The additional checks in [audit](audit/) are separate from the primary proof.

The [Lean components](lean/) compile against the pinned Mathlib checkout. Nine axiom reports use standard Lean axioms only. They cover local algebra and inequalities. The theorem as a whole is a computer-assisted mathematical proof. Nazeeh Abdul-Hadi selected ORdős 58, specified the model and directed the search, verification and publication. OpenAI Codex developed the argument, wrote the manuscript, implemented the certificates and Lean components, and conducted the internal checks in separate contexts. No external peer review is claimed.
