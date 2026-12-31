# Verification of the Poisson binomial comparison

**Update, 31 December 2026.** For the current formal reduction use [the new case lookup](../horizon-comparison/audit/cases.py). For the external comparison use the [corrected second calculation](../horizon-comparison/correction.md). The formal results here are independent of that program.

[Read the example](README.md#a-four-draw-policy) · [Paper](mesh.pdf) · [LaTeX](mesh.tex) · [Source archive](arxiv.tar.gz)

The [original question](https://ordos-problems.github.io/problems/kunit-prophet-iid-monotonicity-in-T.html) concerns the ratio of two expectations. Both players see draws from a known i.i.d. law on $[0,\infty)$ with finite positive mean. The online player sees the observed prefix, while the prophet can choose the best $k$ after seeing all the draws. The two horizons have their own policy optima and their own infima over laws.

## Which statements have formal proofs?

Write $n$ for the shorter horizon, $N=n+1$, $M=N-k$ and $D=\sqrt{kM/N}$. The [standalone application](anc/Check.lean) states six results.

| Lean name in `Prophet58.Lag.Audit` | Scope |
| --- | --- |
| `tree` | Theorem 1.2, the explicit upper bound on the cost of a tree with selection probabilities at most $1-q$ at interior visits, for $0<q<1$ and $M\ge13$. |
| `original` | Theorem 1.1, the strict gap with coefficient $1/10\,000$ in the original model, for every $n\ge k\ge1500$. |
| `randomized` | The same bound with arbitrary independent private randomness. The two horizons may have different seed spaces. |
| `beyond` | Strict decrease at every $1\le k\le n$ outside the set in Section 8. |
| `counts` | That set has 11,321,285 pairs and lies inside the previous set. The difference has 1,422,253 pairs. |
| `criterion` | The weak comparison at all horizons and capacities is equivalent to the weak comparison on that finite set. |

The general [computer-assisted proof](../uniform-lower-bound/) gives the stronger coefficient $1/400$. Two of its cost estimates use external arithmetic covering [21,118 rectangles and 58 regions](../uniform-lower-bound/review.md). The present proof uses neither calculation to cover the new range. An [earlier check](../skew-correction/review.md) places the entire previous set within the external computation. The 11,321,285 pairs describe the remaining work for a proof entirely in Lean.

## How the proofs connect

* The [law](../monotonicity/lean/Prophet58/Law.lean), [product draws](../monotonicity/lean/Prophet58/IID.lean), [admissible actions](../monotonicity/lean/Prophet58/Adapted.lean), [private seeds](../monotonicity/lean/Prophet58/Seed.lean) and [eligible sums](../monotonicity/lean/Prophet58/Selections.lean) supply the model. The comparison fixes a single calibrated longer tree before introducing any shorter law. The two possible decisions at a history share one incoming state. A terminal cost is paid only on reaching a forced suffix.
* [Mesh](anc/Lag/Mesh.lean) and [Curve](anc/Lag/Curve.lean) construct the interpolated generating polynomials. [Roots](anc/Lag/Roots.lean) excludes nonreal roots by controlling quotients, including when both points are in the same interval. The factorization in [Explicit](anc/Lag/Explicit.lean) uses Mathlib's fundamental theorem of algebra. It produces a sum of independent Bernoulli variables for the **upper bound**. The [exact count](../cutoff-envelope/) need not have that property.
* [Prices](anc/Lag/Prices.lean), [Convex](anc/Lag/Convex.lean) and [Across](anc/Lag/Across.lean) compare expectations of positive parts. [Walk](anc/Lag/Walk.lean) carries the bound over a whole tree, including clipped transitions. [Reserve](anc/Lag/Reserve.lean) and [Variance](anc/Lag/Variance.lean) control the extra variance at an interpolated point. [Cost](anc/Lag/Cost.lean) applies the [earlier deviation inequality](../deletion-polynomials/) at integer mean.
* In the middle range $k\ge1500$, $k\le8M$ and $D\le25$, [Tilt](anc/Lag/Tilt.lean), [Range](anc/Lag/Range.lean) and [Cutoff](anc/Lag/Cutoff.lean) bound the largest selection probability. [Scale](anc/Lag/Scale.lean) compares the variance allowance with the [stopped moment bound](../stopped-moment/). [Apply](anc/Lag/Apply.lean) uses both estimates on the **same** tree. It handles the rest of the parameter range using [the outer cases](../uniform-lower-bound/), [the unrestricted cost](../deletion-polynomials/) and [the signed Gaussian comparison](../skew-correction/).
* [Count](anc/Lag/Count.lean) computes the sum of interval lengths by kernel reduction. [Original](anc/Lag/Original.lean) returns to the infima and proves both directions of the reduction. The extrema in Corollary 8.1 also use earlier bounds on $M,N$ and the explicit pairs $(642,23602)$ and $(1499,1071)$.

## Independent arithmetic checks

[The example](anc/example.py) enumerates ordered outcomes and computes the best policy backwards. Its [record](verified/example.txt) includes ten endpoint differences for the lower bound at four draws. The proof of strictness uses the continuous extension at zero and the value at one. [A second check](audit/nearby.py) enumerates possible decision thresholds and computes the prophet value using binomial tails. It regenerates the three reward pairs and all ten differences. Changing the first cutoff from $1/2$ to $3/5$ breaks the comparison at tail probability $1/4$. Lowering the largest value at five draws from 35 to 20 breaks the upper certificate.

The same [check](verified/nearby.txt) gives the exact slack $143/600000$ in the final scalar estimate. It shows that extending one of the allowances to $k=M=1250$ fails. The sign of the probability restriction matters too. If one substituted $p\le q$ in the one-step argument, one could set $p=q=3/4$, $M=13$ and $w=1/4$. Then $0<z=f(w)<w$ and $y\le1/2$. In the first interval $A_1(w)=A_1(y)=0$, but $(1-p)A_0(z)=z/4>0$. The proved hypothesis $p\le1-q$ excludes this step.

[Two orders of enumeration](anc/intervals.py) give matching [counts, maxima and checksums](verified/intervals.txt). One sums intervals at fixed $k$. The other tracks the enabled capacities at each $M$. To guard against different tables giving the same count, the separate check reads the decision tree from [the formal threshold function](../monotonicity/lean/Prophet58/DilationBudget.lean) in the archive and matches **all 79 ranges** to [the table](anc/bounds.txt). The largest remaining $k,M,N$ are 1,499, 23,602 and 24,244.

A [separate Lean supplement](four-five/) now proves the opposite sides of the 90% comparison in the original model. With the four cutoffs in Section 2 and three adjusted tangents, the four-draw lower bound is 90.1%. The fixed-law reversal remains a separate calculation in the example. The obstruction and asymptotic formula in Section 9 are mathematical proofs outside Lean. The obstruction concerns the particular interpolated bound. When $M\ge600k$ even its exact value can be too large to pay for the deletion. There are 4,900 pairs in the remaining set with this property. At $(k,M)=(5,3000)$ the [rational check](verified/nearby.txt) separates a lower bound for the interpolated cost from an upper bound for the loss. This is a limitation of the proof method. The actual calibrated tree can cost less.

### How the external checks cover the remaining pairs

The [case lookup](audit/cases.py) fixes the number of slots and records the possible numbers of passes as a set of integers. It checks both sets of scalar comparisons in [Sections 6 and 7](../uniform-lower-bound/reach.pdf), assigning each pair to the first applicable row in the stated family. The eight inputs to the arithmetic and coverage check are pinned by a combined SHA-256 digest. A second count in the opposite order, fixing the number of passes, gave exactly the same totals.

| Part of the calculation | Pairs | Rows used |
| --- | ---: | ---: |
| Rectangles | 3,356,480 | 17,973 |
| Fixed ranges of slots | 7,916,298 | 28 |
| Two-parameter region | 48,507 | 1 |
| **Total** | **11,321,285** | **18,002** |

Only rows 12 through 39 and row 41 of [the regional table](../uniform-lower-bound/anc/bands.txt) are needed here. For row 41, $721\le k\le789$ and $3001\le M\le4694$. At fixed $k$, $D^2=kM/(k+M)$ increases in $M$ while $k/(k+M)$ decreases. Checking the two ends therefore verifies the required inequalities $24\le D\le27$ and $1/8\le k/(k+M)\le1/4$ throughout each nonempty range.

[Recorded output](verified/cases.txt) · [How to look up one pair](README.md#find-the-proof-for-a-particular-pair). Row numbers start at one. Omitting rectangle 55, strip 12 or region 41 in separate tests left the pairs $(k,T)=(5,22),(16,3016),(721,3721)$ uncovered, respectively. The lookup checks the recorded bounds and their domains. The [two full calculations](../uniform-lower-bound/anc/replay.sh) establish the local bounds.

## Build and review

The [source inventory](audit/sources.sha256) fixes the 722 imported project modules, the project root and three version or build files, the 18 new modules, the application, the two programs and the threshold table. The [verification script](anc/verify.sh) checks those 748 inputs and the separate application hash. On a fresh extraction it runs Lake before compiling the new modules in a temporary directory. The recorded run used Lean 4.19.0, previously built imports with matching pinned sources, and fresh outputs for the 18 supplementary modules. It checked the [125 ordered dependency reports](verified/lean.txt) against the requested names. They use only `propext`, `Classical.choice` and `Quot.sound` or subsets. The [negative controls](audit/controls.py) test changes to the inventory, application and actual report parser, including reordered names and additional axioms. See the [control results](verified/controls.txt).

The submission contains one `amsart` manuscript and 749 ancillary files. Two clean extractions with three pdfLaTeX passes each produced identical PDFs. The final logs had no warnings or box diagnostics. All 18 pages were inspected visually and the released renderings matched those pages byte for byte. All 20 fonts are embedded. The 61 linked internal destinations resolve, the 15 external links agree with the source and ten earlier project titles match the pinned revision. [Reproduction instructions](README.md#reproduce-the-results) specify Python 3.10 or newer.

| File | SHA-256 |
| --- | --- |
| `mesh.tex` | `ea365c95758fa600a89705176ad5dfa8d3bb379bddf4a69867baca12bef30de2` |
| `mesh.pdf` | `e5f7ef5b995eb314376bcf6bcff41bd4cad98e923954de48eeb97c57458281c2` |
| `arxiv.tar.gz` | `274a7ee77210a99ad3a3a2a203631f48b9679389b45f0b879b66a0977e4f6afe` |

Three internal readers separately checked the finite comparison, the interpolation error and obstruction, and the formal statements. Their findings led to clarification of the horizon range, indices, tie breaking and strictness in the example, and to the pointwise comparison with the formal threshold function. The complete import list, actual dependency reports and negative controls were checked separately. These checks are internal and the paper remains unrefereed.

Nazeeh Abdul-Hadi chose the problem and known-law model, directed the two-choice investigation and requested the shared-history comparison, exact tests, independent checks, formal verification and reproducible preprints. OpenAI Codex developed the mathematical arguments and implementations, prepared the article and carried out the checks, including the separate internal readings. The paper has not been submitted to arXiv.
