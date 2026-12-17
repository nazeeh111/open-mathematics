# Verification of the finite-support result

## Model and inputs

The [original question](https://github.com/ordos-problems/ordos-problems.github.io/blob/3725a069dd8646288b92a6d29604a254f77c74fc/api/problems/kunit-prophet-iid-monotonicity-in-T.json) allows different laws at different horizons. The [new paper](profiles.pdf) uses this convention and restricts the number of distinct rewards. All comparisons use the optimal online expectation divided by the expected top-$k$ sum.

* [Arlotto and Gurvich, Lemma 1](https://doi.org/10.1287/stsy.2018.0028) give a varying three-point example due to Kleinberg. Their fixed-law theorem bounds additive regret. The optimization in Section 6 here is over all varying three-value laws at the relative-loss scale.
* The [large-capacity paper](../gaussian-limit/) supplies the Brownian control problem, uniqueness and monotone support, the finite comparison with a virtual policy and the normal approximations. Its [Lean application](../gaussian-limit/anc/Check.lean) proves the finite comparison for binary trees. The limits, reflection argument and numerical enclosures in this paper have mathematical and arithmetic checks outside Lean.
* The [general monotonicity proof](../monotonicity/) concerns unrestricted infima. The individual examples in Section 6 neither prove nor refute adjacent monotonicity for restricted infima.

## Mathematical checks

Four internal Codex readings in separate contexts considered the passage from observations to controls, the regularity of the martingale, the approximation by partitions, and the centered three-value calculation. The three-value reader proposed equalizing the two one-sided losses. After incorporation, two fresh readings considered the resulting proof over all slopes and translations.

1. The simulation samples a Brownian block only after its ranks have been seen. A new action uses completed blocks. The compactness estimates apply to sequences with unbounded rare observations. A positive constant law covers any initial indices at which the realizing construction gives zero.
2. Opposite Brownian increments before the meeting and shared increments thereafter preserve each conditional martingale. The lower comparison process in Section 7 is explicitly identified. Positive volatility permits approximation of reciprocal squared volatility under the quadratic variation measure. The changing pooled laws can then be compared in total variation.
3. The high-resolution lower bound retains the absolutely continuous part of each approximating law. The kernel integral and local variance give the factor $1/24$. Endpoint cells use separate bounds. The upper estimate for finite ratios allows two additional reward values.
4. For three values the balancing location lies between half the translation and the translation. The derivative bound is strict at every positive translation. The directional derivative at the centered control excludes every middle value except $1/2$. The two later readers independently checked the full optimization.
5. One reader identified a necessary hypothesis in the equality criterion. Corollary 6.4 now requires $D\to\infty$. Remark 6.5 uses the reader's example at $k=1$ to show that the criterion fails without it.

## Arithmetic

The [primary certificate](anc/three.py) uses alternating Taylor bounds, Machin's formula, integer Bellman recursion and two capped binomial counts. The [second calculation](audit/recheck.py) uses positive series, an independent arctangent identity, slot deficits and the expected absolute deviation of a binomial count. Both programs use exact arithmetic. The [primary](verified/three.txt) and [second](verified/recheck.txt) outputs agree on eight floors of the scaled loss, including all four printed in Section 6. The root signs give

$$
1.24685867462460<q_*<1.24685867462462,\qquad
\lfloor 10^{24}\kappa_3\rfloor=132447139880686180250663.
$$

At $N=4,k=2$, evaluating the numerator and denominator at opposite endpoints gives an upper bound $141152672/1077612961<0.131$ on $1.24\le q\le1.26$. This is strictly below $26/185$ at $q=1$. The test rules out using the limiting optimizer at every finite horizon.

## Publication files

Two clean extractions of the [package](arxiv.tar.gz) gave byte-identical 25-page PDFs after three pdfLaTeX passes with shell escape disabled. Both final logs were free of warnings and box diagnostics. Every page was visually inspected or matched byte for byte to an inspected rendering. The archive contains the complete LaTeX source with embedded references and the primary certificate. The [packaging script](audit/package.py) checks both members on extraction.

| File | SHA-256 |
| --- | --- |
| `profiles.tex` | `14f656f62d1618fa353d069dce13e0c411923aafd87e3f7a471a6e84ac67960d` |
| `profiles.pdf` | `a448fcc3095764430a834a3cad64c47d399ac94f75b9b11e2d6f7cb9971f4940` |
| `arxiv.tar.gz` | `01f18018904ab28c23052f91038bdad28f83a26660181f69f8381521eb72665c` |

## Contributions

Nazeeh Abdul-Hadi selected the problem, specified the known-law model, directed the two-choice investigation and required a uniform transfer, the shared dual correction, exact tests, independent review, formalization and a reproducible publication package. OpenAI Codex developed the arguments and implementations, wrote the manuscript, carried out the computations and conducted internal reviews in separate contexts. The article has not been submitted to arXiv or externally refereed.
