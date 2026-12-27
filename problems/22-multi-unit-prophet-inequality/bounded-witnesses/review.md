# Verification of finite laws under a reward cap

## Statement and dependencies

The [original problem](https://ordos-problems.github.io/problems/kunit-prophet-iid-monotonicity-in-T.html) asks for a comparison of separate infima. The decision maker knows the common law of the nonnegative independent draws. Each law has finite positive mean, and the denominator is the expected sum of the largest $k$ of the $n$ draws. [Theorem 1.1](height.pdf) adds a bound $X\le B\mathbb EX$ at the longer horizon. A finite witness has optimal ratio strictly below the shorter unrestricted infimum.

The new finite error estimate holds independently of any horizon comparison. The sufficient cap for every pair uses the [all-pairs comparison](../uniform-lower-bound/) with its two independent arithmetic replays. For the asymptotic order of the critical cap, the [large-horizon estimate](../skew-correction/) and [upper inequality](../uniform-differences/) suffice. The equivalent uses the limiting equations in the [expansion](../horizon-expansion/) and [two-choice difference](../adjacent-differences/) papers. At two choices the latter also provides the limiting adjacent coefficient. None of these estimates is used by the computations in Sections 6 and 7.

## Direct tests in the original experiment

The [trial records](../adjacent-optimizers/anc/input.txt) contain integers, with $10^{50}$ probability tickets per law. No optimum, presumed price ordering or rounded ratio is accepted as input.

* [The first verifier](anc/ordinary.mjs) propagates affine coverage backwards and searches for supporting tangents independently of the supplied knots. In Section 6 the lower bounds apply to every law. An actual finite law supplies the upper bound, using Bellman maxima at each atom and a binomial shortfall computation. The [results](verified/smaller.txt) bracket 44 infima with intervals of width $10^{-40}$ and report 41 additional finite laws with smaller heights. For a `Witness` row the fields are capacity, longer horizon, cap, number of raised tickets, and the floor of $10^{40}$ times the ratio.
* [The second verifier](anc/witness.py) propagates visits forwards, checks tangents at the trial knots, maximizes over quantile prefixes for the online reward and integrates the capped binomial count over levels. The 41 initial rows and 41 further rows for the critical caps agree [byte for byte](verified/witness.txt). Both programs check the scale after the cap is imposed. The trial policy breaks ties independently of the future observations.
* The first verifier rejects an affine bound that agrees only at the endpoints. At each horizon it checks that increasing the lower numerator by one fails at zero for this trial policy, and that decreasing the upper numerator by one fails for the actual trial law. The uniform law on $0,1,2$ gives the increasing ratios $117/125$ and $16/17$ at four and five draws with two slots.

[A further test](audit/nearby.py) verifies the strict cap directly and [repeats the trial at 178](verified/nearby.txt). For two choices and 42 draws, the trial with 82 distinct rewards at cap 179 beats the lower bound for 41 draws. Replacing 179 by 178 in the same recipe gives a ratio strictly above the 41-draw upper bound. Removing just one raised ticket while retaining the target mean violates the cap in all 41 smaller constructions.

The audit compares both endpoints of all 44 intervals with the earlier [backward calculation](../adjacent-optimizers/verified/proof.txt) and all lower numerators with the [forward calculation](../adjacent-optimizers/verified/forward.txt). It checks the [uniform lower](../uniform-lower-bound/) and [upper](../uniform-differences/) estimates directly for each of the 41 differences of infima. The smaller laws are subject to a separate test. If the shorter lower numerator is $u$ and the floor of $10^{40}$ times the longer trial ratio is $s$, the gap from the shorter infimum to that trial lies between $(u-s-1)/10^{40}$ and $(u-s+1)/10^{40}$. To compare a positive numerator $a$ with the lower estimate we compare

$$
(400(n-1)a)^2 n(n-k)\quad\text{and}\quad k\,10^{80}.
$$

In 34 trials the lower endpoint suffices. In the other seven the **upper** endpoint falls short of that estimate, although the lower endpoint is positive. These are the two-choice trials at 20, 23, 30, 32, 33, 35 and 42 draws. Increasing their caps by one and repeating the construction in (6.3) suffices in all seven cases. In particular, the cap-179 law certifies the strict sign at 42, while the cap-180 law certifies the quantitative lower bound. Neither test rules out a different law at a smaller cap.

## Certifying both ends of the critical intervals

The [second set of trials](anc/caps.txt) also consists entirely of integers. In a `Critical` row the five entries are $k,n,J,h$ and the floor of $10^{40}$ times the ratio of the new law. With $T=10^{20}$ the critical cap lies strictly between $J/T$ and $(J+1)/T$. Every row supplies a policy for the lower test and an ordinary law for the upper test. The policy may depend on the known input law through its quantiles.

Let $K(q)$ denote the expected number of observations in the best fraction $q$ that the prophet can take, $C(q)$ the corresponding coverage of the policy, and $\mu$ the mean. A law satisfying $X\le B\mu$ obeys

$$
\int_0^{B\mu}\left(B\Pr(X>x)-1\right)\,dx=0.
$$

The lower test in [Proposition 7.1](height.pdf) uses this identity. For a multiplier $\lambda$ it is enough to show $C(q)+\lambda(1-Bq)\ge sK(q)$ for every $q$. With $B=J/T$ the programs take $s$ equal to the **upper** endpoint for the preceding unrestricted infimum. Both programs check the corrected affine pieces. For $B=(J+1)/T$ they evaluate the Bellman optimum for an explicit law and compare it with the **lower** endpoint for the preceding infimum.

Both programs reject the lower test after increasing $J$ by one with the same policy and multiplier. A [direct test at the first knot](audit/nearby.py) checks the sign of the actual coverage surplus. It is positive before this change and negative afterwards in all 41 cases. The [output](verified/nearby.txt) at two choices and 42 draws gives the two floors in units of $10^{-40}$ as $5718327996449$ and $-1240199999269$.

The new law for 42 draws is already admissible with cap 178. Repeating the new construction with 178 in place of $(J+1)/T$ gives a ratio below $0.843758587$. The earlier recipe at 178 gives a ratio above $0.843760578$. [Theorem 7.2](height.tex) uses the law at $(J+1)/T$.

## Verification with a uniform list

Theorem 8.1 and Proposition 8.4 use the all-pairs margin to prove that two rational linear programs always give a separating list and policy after rounding. A candidate can also be obtained by other means. Checking it does not require the margin or an optimality test for the two programs.

The [integer test](audit/lists.py) uses the example of Remark 8.5 and converts the original 41 pairs of trials into lists and policies. It maximizes over the two actions at each observed atom and computes the longer prophet reward by the binomial shortfall. For the shorter horizon it propagates state masses, sorts the resulting rates, and evaluates the piecewise affine coverage at **every** positive grid point. The corrected minimum bounds the ratio of every shorter law from below. The longer law is an ordinary uniform sample of integer rewards.

Each [row](verified/lists.txt) gives $k,n,L$, the number of distinct rewards, the first minimizing mesh index, the shorter lower bound rounded down and the longer upper bound rounded up. The last two fields are in units of $10^{-12}$. The computation rounds the relative error up separately and checks the strict comparison before rounding by a sign test and squaring. The one-choice error is rational. Across all 42 pairs there are 430,359 grid evaluations and 3,764 reward blocks. The first row also tests a two-draw law that beats the uncorrected grid minimum.

For the 41 multi-unit cases an independent integer calculation used the alternating polynomial for the capped count, cumulative integrals at the changes of slope for the list, maximization over prefixes for the online value and backwards recursion for coverage. It recovered the same minimizing indices and rounded endpoints at all 41 pairs. For one choice, integrating the two maxima and evaluating the two Bellman recursions with rational arithmetic gives the fractions in Remark 8.5.

## A separate search from the budgets

The [generator](audit/find.mjs) uses a finite game at each horizon $s=n-1,n$ with the common length $L$ from (8.1). For one upper quantile of mass $i/L$, a row records the expected number of selections in it. A pure row uses a grid cutoff at each interior cell. A column is a grid point. Let $A$ be this coverage matrix and $K$ the vector of prophet counts, both scaled by $L^s$. The restricted program maximizes $K\cdot d$ subject to $d\ge0$ and $Ad\le1$. Its dual minimizes the sum of policy weights $y\ge0$ subject to $A^\top y\ge K$. Every solution used in the search is tested for both feasibility conditions and equality of the objectives on the current submatrix.

Column weights $d_i$ mean a reward increment $d_i$ on the best $i$ tickets. For such a list the optimal online reward is realized by a grid cutoff at every cell, since an entire block of equal rewards may be accepted or rejected at a tie. A Bellman calculation finds a violated row if one exists. A negative minimum of $A^\top y-K$ supplies a new column. On an interval between rates the first term is affine and $K$ is concave, so discrete binary search suffices. Dividing the selection mass by the visit mass in each cell gives a single policy for the mixed rows and can only raise coverage by concavity of the minimum.

Every violated row or column is new, and there are finitely many grid policies and points. At the full longer optimum, scale the online reward to one and take its true Bellman array. Its envelope dominates the list's integrated quantile at every grid node. Interpolating the envelope at positive nodes with zero at the origin keeps the online value at most one by the Bellman recursion. Since $k<n$, the successive increments of $K_{k,n}$ are positive and strictly decreasing. Summation by parts in the prophet objective of Proposition 8.4 shows that increasing even one node would improve the optimum. Thus every full optimum has the envelope values at the nodes. Its list has at most $2k(n-k)+2$ distinct values as in Theorem 8.1. Rounding can only merge values, so the support restriction cannot discard this final candidate.

On the shorter side, mixing grid policies permits any rate between two consecutive grid points by randomizing the cutoff at a visit. This preserves the coverage contribution at each grid point and the selection probability. The independent randomizations may be sampled before starting, giving a mixture of pure rows. The full game therefore admits at least the guarantee of the unrestricted policy. These observations and Theorem 8.1 justify the stopping test in exact arithmetic. They give no polynomial bound on the number of simplex pivots.

The generator separately tests the stronger corrected-grid inequality (8.3). The checker certifies strict separation even when that sufficient test fails. For example, add $19{,}783$ to each longer reward in Remark 8.5 and keep the shorter rate. The new ratio is $1228995072/1439963137$. It exceeds the corrected grid value $996203964799/1167231467520$. The checker still accepts $1707/2000$ as the separating bound by the direct tangent test.

The search rounds each candidate as in Section 8. It may stop before either restricted optimum is the optimum on the full grid. Only the explicit integer law and policy are used in the final test. The [checker](audit/check_list.py) shares no code or input table with the generator. For the line of a policy piece it searches for a supporting tangent. At $x$ the two endpoint values of that tangent to $K_{k,s}$ are

$$
k\Pr\{\mathrm{Bin}(s,x)>k\},\qquad k+(s-k)\Pr\{\mathrm{Bin}(s,x)<k\}.
$$

These follow from (2.1). The first increases and the second decreases. When the generator proposes $b/q$, it requires the corrected grid guarantee to exceed $(b+1)/q$. Each affine extension dominates the coverage by concavity. It therefore dominates a tangent to $((b+1)/q)K_{k,s}$, by minimizing the line minus the scaled count on $[0,1]$. At the minimizer the endpoint comparisons follow from the appropriate one-sided derivative. Rounding the tangency point down to a multiple of $1/(s^2q)$ preserves the left comparison. The right endpoint changes by at most $1/q$ before scaling by $b/q$, by (8.5). The extra $1/q$ in the guarantee covers this since the right endpoint of every tangent is at least $k$. For $s=k$ the count is linear. The checker requires the actual two endpoint inequalities in integers in all cases.

The [reproduction](audit/test_lists.py) generates all 15 adjacent pairs through six draws. It tests rejection of an ineffective policy, a constant longer law, an incorrect ticket count, a false lower bound, an invalid rate, a changed horizon, a duplicate key and the uncorrected value from Remark 8.5. The corrected example is accepted.

## Lean 4

Eight modules extend the [common project](../monotonicity/lean/).

* [HeightBeta](../monotonicity/lean/Prophet58/HeightBeta.lean) bounds the binomial overflow. [HeightSample](../monotonicity/lean/Prophet58/HeightSample.lean) discretizes the clipped integrated quantile, preserving its mean and checking the height of each atom. [HeightBridge](../monotonicity/lean/Prophet58/HeightBridge.lean) integrates the one-crossing comparison using the beta supply identity.
* [HeightLaw](../monotonicity/lean/Prophet58/HeightLaw.lean) defines the cap almost surely on the input measure and uses the supremum of online rewards and the expectation of the top-$k$ sum on the actual product space. [HeightInf](../monotonicity/lean/Prophet58/HeightInf.lean) proves the multiplicative inequality and non-strict additive estimates. For any target strictly above the additive upper bound, it gives an equal-mass finite sample below that target.
* [HeightComplete](../monotonicity/lean/Prophet58/HeightComplete.lean) supplies sufficient tests for strict witnesses, including randomized rules. [HeightScale](../monotonicity/lean/Prophet58/HeightScale.lean) removes the binomial coefficient. [HeightExplicit](../monotonicity/lean/Prophet58/HeightExplicit.lean) proves the two-choice witness under $7n^2$ at every horizon. It also proves the factorial test with coefficient $400$ for $k\le4$ or $n-k\le17$, and $10\,000$ for $n\ge24\,245$ or $n-k\ge23\,603$.
* [The direct application](anc/Check.lean) imports the result and tests the original interfaces. The [65 dependency reports](verified/lean.txt) cover six applications and 59 new theorems. Only `propext`, `Quot.sound` and `Classical.choice` are allowed. The source archive contains all 718 local modules in the transitive import closure, the root import, project configuration and dependency pins. Its [inventory](audit/lean.sha256) binds these files. The [standalone runner](anc/verify.sh) checks the inventory and the exact consumer. [Application mutations](verified/pin.txt) and [project mutations](verified/sources.txt) were rejected.

A [separate application](audit/Original.lean) tests three further statements. The [three dependency reports](verified/original.txt) were checked separately from the 65 in the archive.

1. A strict drop between two adjacent infima is equivalent to the existence of an equal-weight finite sample with ratio below the preceding infimum. If the drop is $\Delta>0$, one may take $B=1+\binom n{k+1}/(n\Delta)$. Indeed $B^k\ge B$ and the additive error bound is strictly less than $\Delta$.
2. The universal **strict** comparison is therefore equivalent to this sample test on the [finite family](../skew-correction/) of 12,743,538 pairs. This equivalence alone gives no witnesses inside that family. The all-pairs proof uses the external arithmetic discussed above.
3. For two selections a single sample under the quadratic cap beats every shorter law, even with a separate independent seed space at each horizon. The application also excludes a shorter law with ratio less than or equal to the longer infimum.

The [coverage supplement](audit/Coverage.lean) proves sufficiency of the corrected coverage comparison by integration. The function for each decision has the form $\min(p,q)+pC_1(q)+(1-p)C_0(q)$. The proof integrates its actual contribution to the online reward and uses the tail of the constant $B\mu$ to cancel the correction. The policy may use the entire binary history. A separate example gives, for $B>1$ and $w=\sqrt{2-1/B}$,

$$
v_{1,2}(B)=\frac{1+w}{2w}.
$$

The lower proof uses the two pieces of a single-threshold policy. The upper proof uses an ordinary law supported on $0,1,B$. At $B=9/2$ the bound is $7/8$. Dropping the correction fails for the same policy at $q=2/21$. These [16 reports](verified/coverage.txt) are separate from the archive. The converse of Proposition 7.1 and the 41 exact enclosures still use the arguments and computations in the article.

The formal proofs use finite samples with no specified cardinality. They do not cover strict nonattainment, the optimizing law's uniqueness and support bound, the asymptotic formulas or the integer computations in Sections 6 and 7. Section 8, including its explicit list length and polynomial-time construction, is outside the formal proof. The unrestricted all-capacity comparison still depends on the arithmetic described in its [verification record](../uniform-lower-bound/review.md). The [sufficient finite family](../skew-correction/) left by the general Lean reduction is unchanged.

## Independent checks and publication

Separate internal readings considered attainment and tied prices, the limiting adjoint and the integer certificates. The finite-budget check used an explicit two-draw optimizer and a separate example of a perturbed tied envelope. The limit check tested the one-choice formula and a three-choice law near the growth boundary. The arithmetic check independently enumerated the two-choice histories at 41 and 42 draws, evaluated all 85 ordinary laws, and found that removing one raised ticket violates the proposed height in each of the 41 smaller laws. These are checks on the specific trials.

A fresh internal reading checked the two-sided result using slot marginals for the Bellman recursion and the alternating polynomial for the capped binomial expectation. It reconstructed all 2,108 unrestricted pieces and all 1,897 cap-constrained pieces and tested the first-knot change in the prescribed cap. It also checked the two different recipes at 178. The paper now distinguishes the law already admissible at that cap from the additional calculation with a recomputed ticket count.

Two further readings checked the interpolation inequality, the rational programs and the example where the uncorrected grid minimum fails. They included a separate solution of both programs for one selection and three draws. A formal review traced the statements to the original product laws, checked the extra imports used by the coverage supplement and repeated the cardinality calculation for the finite reduction. It found that an altered upper endpoint in an earlier transcript could escape the comparison of lower numerators. The revised test checks the upper endpoints explicitly and rejected each of 44 separate one-unit increases. The actual arithmetic results were unchanged.

The direct Lean application was run against the pinned project after matching every imported source in the extracted archive. The joint project also checks the theorem dependencies. Two clean extractions produced identical 25-page PDFs after three pdfLaTeX passes each. All pages were visually inspected, using byte comparisons where the final rendering was unchanged. The final logs had no warnings or box diagnostics. [Archive generation](audit/package.py) uses fixed metadata and checks the unpacked contents.

| File | SHA-256 |
| --- | --- |
| `height.tex` | `336cc6ab62ee4ef3dd8c048fc9eccba0bec50190e30188c9f90a634a2d7425e1` |
| `height.pdf` | `bc9650fd464d61e65ee05ccf15e8871dd67bb82a29b63e04875be584c226a59a` |
| `arxiv.tar.gz` | `4dbd204f52ca11a0922380f25ff56ba53762435ff365a4238aa11fd0fe9403a3` |

## Contributions

Nazeeh Abdul-Hadi selected the problem, specified the known-law model, directed the two-choice investigation and required a uniform transfer, the shared dual correction, exact tests, independent review, formalization and a reproducible publication package. OpenAI Codex developed the arguments and implementations, wrote the manuscript, carried out the computations and conducted internal reviews in separate contexts. The article has not been submitted to arXiv or externally refereed.
