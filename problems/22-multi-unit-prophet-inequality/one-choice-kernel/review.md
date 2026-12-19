# Verification of the one-choice comparison

## Result and scope

Theorem 1.1 of the [preprint](one.pdf) holds for the original infimum over known, nonnegative i.i.d. laws of finite positive mean. Each stopping reward is maximized before division by the expected maximum. The [formal statement](anc/Check.lean) includes optimization over measurable acceptance sets depending only on the observed prefix. The proof also permits independent private randomness. The comparison includes $n=1$.

Theorem 1.2 gives the second-order expansion and the limit of the scaled adjacent differences. It has a mathematical proof with a rational enclosure for the limiting coefficient. The formal claim is restricted to Theorem 1.1. This manuscript treats a single selection. See the [multi-unit paper](../monotonicity/monotonicity.pdf) for the general comparison and its [verification scope](../monotonicity/lean/).

## Comparison with Li

In [Theorems 1.1 and B.1 of Dongchen Li's preprint](https://arxiv.org/pdf/2612.28096v1#page=50), the integral $D_\star$ equals $J$ and the limit $\Gamma^\star$ equals $\beta$. Substitution gives $C_{\rm iid}=\beta^2/(2J)=d$. The logarithmic correction is $-d(\log n)/(6n^2)$ in both works. Li's equation (113) has an $O(n^{-2})$ remainder. The additional constant and $o(n^{-2})$ remainder here resolve individual differences at that scale. Li's [first arXiv version](https://arxiv.org/abs/2612.28096v1) was posted December 17. The [December 14 version of this paper](https://github.com/nazeeh111/open-mathematics/blob/875966b5a5506d667063f3a5f17315fd211e8a36/problems/22-multi-unit-prophet-inequality/one-choice-kernel/one.tex) already contains the expansion and the adjacent theorem. The December 19 revision adds the comparison and reference. Its proofs and all 102 ancillary files are unchanged.

## Independent readings

Two separate Codex reviewers read a fixed packet in fresh contexts. One examined the original experiment, the finite estimates, certificate directions and formal statements. The other reconstructed the expansion, including the endpoint estimates, and computed the coefficient by independent quadrature. Both found the finite proof sound. These were bounded internal AI reviews. External mathematical review remains outstanding.

The readings identified a mismatch with the Hill–Kertz citation in the catalogue. The [authors' archive](https://digitalcommons.calpoly.edu/rgp_rsr/62/) and [JSTOR](https://www.jstor.org/stable/2243434) agree on the article linked in the paper. The [other identifier](https://www.jstor.org/stable/2243440) concerns large deviations for order statistics. The manuscript keeps the verified identifier.

The endpoint reading supplied the positive series for the corrected endpoint term, now in Section 5.1. Expanding the centered logarithm separately gives $-1/(2(2\ell+1)(2\ell+3))$ as the coefficient at the odd power $2\ell+1$. Adding $1/(6(2\ell+1))$ gives the coefficient printed in the paper. The tail estimate follows by telescoping. The separate [series calculation](audit/endpoint.py) verifies $-0.24875447703378427<\sigma<-0.24875447703378426$.

## Exact comparisons

* [Knot declarations](../monotonicity/lean/Prophet58/MeshData.lean) contain two enclosures per horizon from 2 to 10. The [integer test](../monotonicity/lean/Prophet58/MeshCheck.lean) checks the dimensions, both final endpoints and the 108 inequalities. The trial knots for a lower parameter bound are upper bounds for the forward calculation from zero. The upper parameter bound uses the opposite direction.
* [Direct replay](anc/check.py) verifies the nine pairs of rows and reconstructs nine policies and nine ordinary finite laws. For the policies, the layer inequalities hold by minimizing each supporting-line difference on the whole unit interval. For each law the top atom has probability $10^{-10}$. The program iterates the Bellman update and evaluates the exact distribution of the maximum. [Results](verified/direct.txt)
* [A second implementation](audit/independent.py) starts from the integers in the Lean source. It certifies coverage by subdivision into 116 final intervals and nonnegativity of Bernstein coefficients. It reconstructs the atomic laws using envelope evaluations, and computes the prophet by tail sums. The smallest scaled lower bound from the brackets is $4970000/35771877$. The independent policy and law comparisons give a scaled lower bound above $0.13625009$ throughout. Both minima occur at $2\to3$. [Results](verified/bernstein.txt)
* The adjacent constant lies strictly between $0.243548$ and $0.243549$. The [first calculation](anc/constant.py) uses 16,384 uniform intervals and a logarithm series in $(u-1)/(u+1)$. The [second](audit/endpoint.py) uses 4,096 intervals with endpoints $(i/4096)^2$ and an 80-term series for $-\log(1-z)$. Both enclose the reciprocal powers by convexity, using midpoint sums below and chord integrals above. [First calculation](verified/constant.txt) · [Second calculation](verified/endpoint.txt)

## Comparisons that fail

The factor-one substitution fails for all nine policies. The derivative of coverage at zero is strictly less than the number of draws, whereas the prophet has that number as derivative.

A fixed law can give an increasing ratio. For the uniform distribution on $\{0,1,2\}$ the ratios are $12/13$ at two draws and $14/15$ at three draws. This calculation concerns a single law. The lower bounds for the optimized ratios hold for every law at the shorter horizon, and the upper bounds use separate witnesses at the longer horizon.

The coefficient $d$ in the expansion cannot replace $1/100$ in the limit correction of Theorem 1.1. Already $v_{10}\le1000/1301<1/(1+0.3414891)+0.243548/10<\beta+d/10$ by the exact brackets. Both counterchecks are in the [separate replay](verified/bernstein.txt).

## Lean

The [pinned project](../monotonicity/lean/) passed [184 axiom reports at the one-choice revision](https://github.com/nazeeh111/open-mathematics/blob/875966b5a5506d667063f3a5f17315fd211e8a36/problems/22-multi-unit-prophet-inequality/monotonicity/verified/lean.txt). The formalization uses Lean 4.19.0 and Mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The [one-choice comparison](../monotonicity/lean/Prophet58/MeshComplete.lean) supplies the small cases, the general derivative bound, the original product model and the strict correction against the limit. There are no problem-specific axioms or proof holes. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

The [standalone log](verified/lean.txt) gives the signatures of the principal theorems and checks 33 axiom reports. Development used a shared scratch cache reporting local Mathlib changes. The archive tests rebuilt the 92 project modules in fresh directories with no compiled project files. Each dependency was checked against its pinned revision and for tracked modifications. The early extraction and final extraction used the same proof sources, compared byte for byte with the repository.

## Publication files

The [submission archive](arxiv.tar.gz) contains the [amsart manuscript](one.tex) and 102 ancillary files. Two fresh extractions, each using three pdfLaTeX passes with shell escape disabled, gave the same [13-page PDF](one.pdf). The last logs are free of warnings and box diagnostics. All thirteen rendered pages were inspected, and the two sets of page images agreed byte for byte.

| File | SHA-256 |
| --- | --- |
| `one.tex` | `6adb69ecfb02568e62b3b9e29bc07fb6a0205f8fd570c18ce0bb5f3d30c1b4f4` |
| `one.pdf` | `123ddb80774edeaf99cc7b6cb1492e4b37552533f4329b1d3d69721edd981ba0` |
| `arxiv.tar.gz` | `be379e93bb5149d4f2e562867d2c1bf1851de2bb92d4e0327ffe81726c47ffbb` |

## Contributions

Nazeeh Abdul-Hadi selected ORdős 58 and specified the original law model, the order of investigation, the transfer objective and the need to check both adjacent infima. He directed the proof, independent verification, formalization and publication requirements. OpenAI Codex developed the arguments, wrote the manuscript and the verification programs, formalized the finite inequalities and performed the internal reviews in separate contexts. The publication package has not been submitted to arXiv.
