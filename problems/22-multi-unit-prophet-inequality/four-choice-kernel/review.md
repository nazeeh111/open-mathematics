# Verification of the four-choice comparison

## Model and claims

At each horizon the decision maker knows the law. The draws are independent and identically distributed, nonnegative and of finite positive mean. An online policy makes at most four irrevocable selections. The ratio divides the optimal expected online reward by the expected sum of the four largest draws. Both expectations use the same law, and each horizon has its own infimum $v_T$.

The [paper](four.pdf) proves $T(T-3)(v_T-v_{T+1})>1/50$ for all $T\ge4$, including the stronger coefficient $1/16$ for $4\le T\le118$. It also proves convergence to the infimum with the three-term correction in Theorem 1.1. The [earlier four-choice estimate](../four-choice/) gave $1/(200(T+1)^2)$ and required a separate computation up to the start of its large-horizon range at 1,800 draws.

We compared the statement with [ORdős 58](https://github.com/ordos-problems/ordos-problems.github.io/blob/3725a069dd8646288b92a6d29604a254f77c74fc/api/problems/kunit-prophet-iid-monotonicity-in-T.json), the [horizon question in Jiang, Ma and Zhang](https://arxiv.org/pdf/2205.00588v5#page=6), [Fang’s two-choice result](https://hexagonmath.org/pdf/2612.00548v1#page=2) and the [public proof thread](https://aixiv.online/problems/jiang-ma-zhang-horizon-question-for-k-choice-i-i-d-prophet-inequality). The catalogue still listed the adjacent comparison as open at the recorded revision. The public search did not identify an earlier external proof of this estimate. This search cannot establish priority.

The main new calculation credits the number of remaining slots at entry to the forced suffix. The [three-choice proof](../three-choice-kernel/) used one offset. The new comparison requires both displacement endpoints. The analytic proof uses [calibration and deletion](../monotonicity/monotonicity.pdf) and the [stopped-moment loss estimate](../stopped-moment/moment.pdf). The specialized kernel proof includes these inputs.

## Internal review and independent replay

Three separate Codex contexts read a fixed packet covering the argument over all sufficiently long horizons, the finite calculation and the formal statements. They checked the quantifiers at both infima, the shared deletion state, the forced-line residual, and the boundary at 119 observations. The revisions specify the spatial width for the example, state the shifted ordering, distinguish clipping from the pending row when the feedback equation has a solution and restrict the pooled identity to the continuous tests used in the proof.

* For longer horizons from 5 to 119, [the integer calculation](anc/check.py) uses 26,680 interior and 115 forced intervals. The maximum scaled correction sum is at 112, and the maximum absolute balance residual is at 117. The upper and lower estimates at the two horizons are compared in opposite directions. The four-draw value is one. [Record](verified/check.txt)
* The [second calculation](anc/envelope.py) takes the pointwise minimum of all unshifted lines and uses binomial tail sums. It evaluates 8,297,710 lines at interval endpoints. The first scaled gap lies in $[0.122522765312,0.122522765314]$, and the lower bounds for all subsequent finite steps are larger. A separate reader checked all 115 reciprocal comparisons from the integer data. [Record](verified/envelope.txt)
* For every longer horizon from 120 onwards, [one grid](anc/profile.py) covers the full range of step sizes. The 46,560 time, slot and position triples require 186,240 endpoint tests. The [second implementation](audit/vertices.py) reads the generated Lean data and checks the inequalities with rational arithmetic. Both recover initial value $55984903081/300000000000$. [Grid results](verified/profile.txt) · [Independent results](verified/vertices.txt)
* The [payment calculation](anc/credit.py) checks the polynomial and beta moment, the slack $1/3000$ in the final bound and the increase of a fixed law’s ratio from eight to nine observations. [Record](verified/credit.txt)
* The [modified inputs](audit/challenge.py) test eleven failures, including the removal of an interval, a broken flow equation and an invalid logarithm bound. The valid finite records agree with the 115 earlier enclosures. A further [endpoint test](audit/endpoints.py) shows that the proposed increment 991514534 at position 37 and two slots passes both upper-displacement tests and local convexity but fails at zero displacement. These failures concern numerical proof rules. [Input tests](verified/challenge.txt) · [Endpoint tests](verified/endpoints.txt)

## Formal verification and source package

The [direct application](anc/Check.lean) compares infima over probability laws on real observations, using the supremum over adapted decisions and the expected maximum over four-element subsets. It also checks the formulation with an arbitrary independent private seed. All [80 axiom reports](verified/lean.txt) use only propositional extensionality, classical choice and quotient soundness or a subset of them. The [source test](audit/direct.py) rejects omission and substitution of each of five direct statements and another change preserving every report name. [Test output](verified/pin.txt)

Lean 4.19.0 verifies Theorem 1.1, including the finite bounds and the correction above the limiting infimum. The general sufficient condition in Section 3 is proved in the paper. The formal proof uses its four-choice specialization. The independent unshifted-line calculation, the optional search for integer data and the illustrative fixed-law comparison are separate checks.

The [submission archive](arxiv.tar.gz) contains 217 files including 203 local proof modules. The [builder](audit/package.py) checks the [proof inventory](audit/lean.sha256) and 27 regenerated data modules. Every imported proof file agrees with the one used in the direct check. Two clean extractions with three pdfLaTeX passes each, with shell escape disabled, produced identical 13-page PDFs. The archive regenerated byte for byte. Each rendered page was inspected and no final warnings or box diagnostics remained.

| File | SHA-256 |
| --- | --- |
| `four.tex` | `9291839e62346396bb975a5fd252aa30e1a81e1eb60a4ebb6b67c066a4ee715a` |
| `four.pdf` | `b3c9a7f558795bc6aeafa77ed1b33d4b0e18672f73ad5869885378538c07ab74` |
| `arxiv.tar.gz` | `3330e6fba5d24c140745195dcef421132ca9d5ca9292f0bd9edd537883523a3d` |

## Contributions

Nazeeh Abdul-Hadi selected the problem, specified the known-law model, directed the two-choice investigation and required a uniform transfer, the shared dual correction, exact tests, independent review, formalization and a reproducible publication package. OpenAI Codex developed the arguments and implementations, wrote the manuscript, carried out the computations and conducted internal reviews in separate contexts. The article has not been submitted to arXiv or externally refereed.
