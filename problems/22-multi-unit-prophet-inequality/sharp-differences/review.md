# Verification of the sharp one-step asymptotic

## Statement and novelty

[Problem 58](https://github.com/ordos-problems/ordos-problems.github.io/blob/3725a069dd8646288b92a6d29604a254f77c74fc/api/problems/kunit-prophet-iid-monotonicity-in-T.json) concerns separate infima over nonnegative i.i.d. observations with a known common law of finite positive mean. The [general sign result](../monotonicity/) and [uniform estimates](../uniform-differences/) compare all finite pairs. Here the question is the sharp leading term for a single step when the numbers of selections and rejections both diverge. There is no bound on the ratio between those two numbers.

* [Jiang, Ma and Zhang](https://doi.org/10.1287/moor.2023.0221) characterize worst-case values by simultaneous coverage. [Brustle, Perez-Salazar and Verdugo](https://doi.org/10.1287/moor.2024.0413) give a threshold formulation. We use the [calibrated measure](../threshold-duality/) and the [description of the limiting reward profile](../reward-profiles/).
* The [large-capacity limit](../gaussian-limit/) identifies $\kappa$ and an average of normalized differences. Its remainder can be much larger than one step. The [two-choice adjacent limit](../adjacent-differences/) and [Fang's comparison](https://hexagonmath.org/pdf/2612.00548v1) have fixed capacity. [Kong and Murthy](https://arxiv.org/abs/2602.18756v2) study extreme-value asymptotics for specified distributions. The [public aiXiv entry](https://aixiv.online/problems/jiang-ma-zhang-horizon-question-for-k-choice-i-i-d-prophet-inequality) links the two-choice comparison with the limit.
* The inverse equation in Section 3 is the constant diffusion case of the equation in [Jourdain and Reygner, Lemma 2.2](https://arxiv.org/pdf/1211.4818v2#page=15). The proof compares inverse derivatives after rescaling time. This gives a strict inequality for the crossing speeds that is used in Section 6.
* Searches of papers, problem pages, public threads and GitHub did not identify an earlier proof of the single-step coefficient $\kappa/2$ at growing budgets. This assessment is limited to the [sources checked](../status.md). The catalogue still showed open status at the search.

## Audit of the proof

Four internal Codex readers worked in separate contexts. They checked the continuous control and quantile comparison, local limits for both lattice processes, averaging of the fractional crossing positions, and the two directions of the comparison of infima. These checks included the normalization of the earlier results used by the paper. The revised proof explicitly verifies the compact support bound on the body of every optimizer considered in Proposition 2.2. It applies the two bounds for the omitted weights separately in Lemma 5.2 and specifies the conditional law at each visit in the final suffix of the example.

A fifth reader examined the formal scope and the original infima, and independently reproduced both finite comparisons including an enumeration for the prophet. This reader inspected 36 of the local proof modules and the direct report. The full archive check is separate.

For the Jensen term a source atom of curvature is counted once for every target row that crosses its height. The scaled product of the curvature jump, crossing length and occupation leaves $ke/D=1$, where $e=D/k$. A shift by one time index in the source row changes the interpolated crossing position by the ratio of the two limiting speeds. The proof first fixes the number of shifts, then passes to the limit in the budgets, and finally lets that number grow. Both signs require a lower bound on the same nonnegative term. This permits exhaustion by compact sets with a separate variance estimate for the negative linear term.

## Arithmetic

The [first verification](anc/check.py) checks the two contractions for an optimal table at four draws by rational arithmetic. Its [output](verified/reweight.txt) gives the obstruction to all nonnegative rescalings with equally spaced interpolation in the rejection count. A different interpolation and a direct test of the same reward each prove a strict decrease. The evenly spaced potential test concerns the particular certificate, so its failure gives no evidence of an increase of either infimum.

A [second computation](anc/laws.py) uses neither contraction nor any compact limiting law. Each lower bound comes from a quantile policy checked against a piecewise affine majorant of the prophet coverage. Each upper bound is an ordinary finite law, with exact online recursion and binomial summation. The [two-sided bounds](verified/laws.txt) imply
$$
0.01503060<v_{2,4}-v_{2,5}<0.01503062 .
$$

## Formal scope

[CrossComplete](../monotonicity/lean/Prophet58/CrossComplete.lean) proves the finite interpolation comparisons at the two original values for $1\le k<T$. The [direct applications](anc/Check.lean) expand the separate infima, optimal online rewards and top-$k$ sums. They cover both causal policies and arbitrary independent private randomness. The proof supplies calibrated visits and optimizers, normalized to unit online reward. Every such optimizer is covered. The forward and backward comparisons retain the Jensen gaps, the reverse decomposition and the weighted variance estimate.

The [individual reports](verified/lean.txt) check 50 declarations from seven new modules, six earlier declarations and the two direct applications. They use at most propositional extensionality, quotient soundness and classical choice. [Integrity tests](verified/pin.txt) detect omitted, replaced and changed applications. The direct replay used the built Lean 4.19.0 project after verifying the entire import closure of 80 local source modules, the project configuration and the revisions of all dependencies. A fresh extraction rebuilt all 80 project modules from source, using only the pinned external dependencies and their caches. The Lean version, signatures and 58 reports matched the direct replay byte for byte.

The limiting coefficient and Corollary 1.2 are mathematical results. Their proofs use the beta asymptotic, the limiting control, the lattice estimates and the crossing calculation outside Lean. The two finite numerical comparisons are separate rational tests. This article gives no effective rate or single-step limit at fixed capacity.

## Publication files

Two clean extractions of the 89-file source package were typeset independently, each with three passes of pdfLaTeX and shell escape disabled. They produced the same 23-page PDF. The final logs had no warnings or box diagnostics. Every rendered page was inspected, with byte comparisons to identify pages unchanged since inspection.

| File | SHA-256 |
| --- | --- |
| `point.tex` | `a55ec66ca84d0d97602973939a7b42c9a08e837c6b663d25f212642052ba91ca` |
| `point.pdf` | `eb180782e181c5ee9db927b641747355f27d7822729a9521282321d795d752fe` |
| `arxiv.tar.gz` | `056882c4c1a1e9e56523901348fc736ebd5c4ffc17d0a3c3db6b87786628478a` |

## Contributions

Nazeeh Abdul-Hadi selected the problem, specified the known-law model, directed the two-choice investigation and required a uniform transfer, the shared dual correction, exact tests, independent review, formalization and a reproducible publication package. OpenAI Codex developed the arguments and implementations, wrote the manuscript, carried out the computations and conducted internal reviews in separate contexts. The article has not been submitted to arXiv or externally refereed.
