# Verification of finite support and uniform lists

The [paper](list.pdf) concerns arbitrary known i.i.d. laws on $[0,\infty)$ of finite strictly positive mean. Decisions use observed prefixes and may depend on the law. For lists, observations are independent samples from the same equiprobable entries. A list of length $L$ encodes probabilities that are multiples of $1/L$. It need not have $L$ distinct values.

## Dependencies and scope

* Theorem 1.1 is finite. It uses an integrated quantile envelope and the slack of each trial law under the calibrated visits. The calibration is at the unrestricted longer infimum. Capping or interpolating a law is used only in the direction proved in the paper.
* Corollary 1.2 uses the earlier [formal upper bound](../uniform-differences/) and the [large-horizon lower bound](../skew-correction/). The shorter infimum and the longer test law are separate. The explicit sufficient sizes for all pairs in Proposition 4.2 use the stronger [computer-assisted estimate](../uniform-lower-bound/).
* Theorem 1.3 uses [convergence of the normalized prophet value](../horizon-expansion/) and [the limiting price and visit equations](../adjacent-differences/). The stability proof includes trial laws whose means can vary without a uniform bound. The last call is controlled by convexity. On a compact interval of regular ranks the interpolation loss for the prophet has local coefficient $1/12$. The loss in the online optimum recovers $1/24$. Treating the latter as zero would give a different leading constant. The one-choice least-length equivalent uses the [scalar adjacent limit](../one-choice-kernel/).
* Theorem 5.1 fixes $k,n$. It uses uniqueness at the unrestricted optimum from the [finite-witness paper](../bounded-witnesses/). The recurrent strict increases are in list length. Proposition 5.2 supplies a finite example, checked in Lean as well as by direct enumeration.
* Theorem 6.1 fixes one slot. It uses the known one-choice horizon comparison only to bound two scalar constants in Lemma 6.5. Its intermediate range uses two independent arithmetic calculations. It makes no assertion of monotonicity in $L$ for restricted numbers of distinct rewards.

## Exact arithmetic

The [three-draw program](anc/example.py) computes each test law's optimal online value by dynamic programming and sums the two largest observations over all ordered triples. Its lower certificate uses rational policy cutoffs and checks every allowable tail probability, including zero and one. The [output](verified/example.txt) includes every slack.

In the one-choice proof the reciprocal of the restricted ratio minus one is a maximum over finite vectors of rejection probabilities. The primary [integer program](anc/small.py) tests the sufficient inequality $W<a_L$ for all 33,946 small pairs by binary search on the unimodal sequences in Lemma 6.6. It carries the recurrence exactly, without computing a floating-point root. Its [second implementation](audit/backwards.mjs) scans all grid points, rounds the test price upwards in units of $10^{-32}$ and works from the terminal inequality backwards. In detail, for the rounded price $w$, start below $A_L-w$ and successively replace $u$ by a lower bound for

$$
\max_{1\le i<L}\left\{\frac iL u-\left(\frac iL\right)^n-w\right\}.
$$

Any maximizing candidate, or even a suboptimal candidate, suffices if the final lower bound is positive. Expanding the recursion gives a feasible value of $N_L(y)-wD(y)$. The [smallest positive integer residual](verified/backwards.txt) is attained at $n=6,L=5$. The [forward count](verified/small.txt) and the backwards count agree.

For $n\ge96$ in the intermediate range, [the first calculation](anc/range.py) uses fractions and directed dyadic bounds for exponentials. [The second](audit/series.mjs) uses directed fixed-point bounds with 22 decimal places. It takes reciprocals of the positive exponential series through degree 80, using a tail bounded by $16/65$ times the last term on $[0,16]$. The [primary](verified/range.txt) and [secondary](verified/series.txt) records give identical integer lower bounds on all seven groups, covering 6,310 rectangles. The smallest lower bound for the difference tested there is $693/10^6$.

A [separate optimization](audit/compare.mjs) reuses the exact policy and law game in the [earlier finite search](../bounded-witnesses/audit/find.mjs). It computes upper and lower certificates before testing the scalar equality at the resulting ratio. The [138 tests](verified/compare.txt) use $2\le n\le7$ and $2\le L\le24$. This cross-check is independent of the two universal tests in Section 6.

The [negative controls](audit/nearby.py) reject a changed list, target ratio or policy cutoff. At tail probability $1/2$ the length-ten certificate has zero slack. The length-nine certificate has slack $-53/46416$ there, outside its grid. The controls also check where the proof methods cease to apply. At $(n,L)=(20,3)$ rounding alone fails its sufficient test. At $(2,97)$ the upper-count inequality fails. The proof uses the other test in each case. The same program exhausts all 1,024 words for $(6,5)$, confirms the smallest group margin and rejects an overextended rectangle. See the [output](verified/nearby.txt).

## Lean 4

The [direct application](anc/Check.lean) spells out the supremum over online policies, the integral of the best sum and, when appropriate, the unrestricted infimum. Different independent seed spaces may be used at the two horizons. The underlying definitions are in the [product-space project](../monotonicity/lean/). The supplementary proofs use [ordered uniform samples](../monotonicity/lean/Prophet58/Empirical.lean). Sorting a finite list does not change its law.

* [Tail](anc/Ticket/Tail.lean) and [Chord](anc/Ticket/Chord.lean) prove the binomial comparison by the recursion in Proposition 4.2. [Mesh](anc/Ticket/Mesh.lean) and [Layers](anc/Ticket/Layers.lean) pass from grid probabilities to the integrated reward. [Sample](anc/Ticket/Sample.lean) constructs the block means, preserves the total mean and bounds the online optimum.
* [Bridge](anc/Ticket/Bridge.lean), [Single](anc/Ticket/Single.lean) and [Ratio](anc/Ticket/Ratio.lean) give the relative prophet bounds and the additive ratio bounds. [Length](anc/Ticket/Length.lean) and the application discharge the adjacent gap in the following ranges. For $k=1$, every $L\ge400n^3$ works. For $k\ge2$ put $m=n-k$. Every $L\ge12n^2$ works when $k\le4$, $m\le17$, $k\ge44m$ or $km\ge1849n$. Every $L\ge60n^2$ works when $n\ge24245$, $m\ge23603$ or $km\ge625n$.
* [Grid](anc/Ticket/Grid.lean) proves that every tail probability has the required denominator and integrates the coverage lower bound. [Knots](anc/Ticket/Knots.lean) bounds the prophet below by a combination of three capped layers and computes the online reward of each concrete list. [Exact](anc/Ticket/Exact.lean) derives both list infima and the strict increase.
* The [verification script](anc/verify.sh) checks the inventory of local sources, builds the imported project and compiles the twelve supplementary modules with a fresh output directory. It checks that every requested theorem occurs once in the specified order and rejects axioms outside the permitted set. A report using fewer permitted axioms passes. The [90 reports](verified/lean.txt) use only `propext`, `Classical.choice` and `Quot.sound` or subsets. The [controls](audit/controls.py) test modified source files, omissions and substitutions in the application, changes of report names and order, and disallowed dependencies. See the [record](verified/controls.txt).
* For this transcript we reused the twelve individually compiled modules and the existing build of the imported library. All 718 imported sources and twelve local sources matched the archive. Lean checked the eight application declarations together. Four short files then imported that compiled application and ran the 90 `#print axioms` commands in order. We checked that the declarations and commands reconstruct the published file byte for byte. The transcript joins the actual Lean output from all four runs and the verifier’s final count.

The lower approximation bounds, joint upper bounds, limiting formulas and universal list-length comparisons in Theorems 5.1 and 6.1 are outside the Lean verification. The all-capacities horizon proof still uses the two external cost computations detailed in the [uniform lower bound](../uniform-lower-bound/review.md).

## Source package

The [archive](arxiv.tar.gz) contains one `amsart` source and 739 ancillary files, including the precise import closure and version pins. Two fresh extractions each compiled with three pdfLaTeX passes, producing identical 28-page PDFs. The final passes had no warnings or line or page box diagnostics. Every page was inspected visually, comparing unchanged page images byte for byte after the final correction. All 22 fonts are embedded. All 88 linked destinations resolve, the 18 external links agree with the source and all eleven references to this project have matching titles in the pinned revision.

| File | SHA-256 |
| --- | --- |
| `list.tex` | `7bd4ba0682f5f528bcef8b0d0bcdbe9d2dfb864006dc1556c403801fd66df0f4` |
| `list.pdf` | `41962a03d6a64d41512bf2afbf27ff4132262c5adae71c47789e443b956a2a9b` |
| `arxiv.tar.gz` | `7606932a420dad47c5d65bbb60570681d8d7358bb39b4afb0795fb2d66ae1fa2` |

## Review and contributions

Separate fresh-context readings checked the finite estimates and oscillations, the limiting constants, and the scalar proof for one choice. They prompted clarification of the unrestricted case, the rescaling of the call function, the least-length argument and the preliminary rounding of an exponential bound. A separate numerical reconstruction checked the scalar criterion with upward rounding on all 33,946 pairs and an alternating Taylor enclosure on all 6,310 rectangles. A fourth reading checked the formal scope and repeated the two grid certificates, including tests off the grid. It prompted a more precise description of the axiom checks and tests on the reports themselves. These internal checks do not constitute peer review.

Nazeeh Abdul-Hadi selected the problem, specified the known-law model and the comparison of separately optimized horizons, directed the two-choice investigation, and required a uniform transfer, decisive exact tests, independent review, formal verification and publication-quality source packages. OpenAI Codex developed the new mathematics and implementations, prepared the text and ran the checks, including the separate internal readings. This is an unrefereed preprint. It has not been submitted to arXiv.
