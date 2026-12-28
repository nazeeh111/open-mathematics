# Verification of the cutoff comparison

[Paper](shorten.pdf) · [Reader’s guide](README.md) · [Reproduction instructions](README.md#reproduce-the-results)

## Which claims do the calculations support?

In the original model each nonnegative distribution has finite positive mean and is known to the selector. The observations are independent with that distribution. A policy can use the observations seen so far and private randomness. Its guarantee is the infimum over distributions of its expected reward divided by the expected sum of the top two offers. The optimum at each horizon uses the best online policy for the given law.

| Quantity | Strict lower bound | Strict upper bound |
| --- | ---: | ---: |
| Optimal guarantee for five offers | 0.8918499087 | 0.8918499088 |
| Original beta split | 0.8993286780 | 0.8993286781 |
| Sort at one slot and one pass | 0.8994013446 | 0.8994013447 |
| Best split on this tree | 0.8997262650 | 0.8997262651 |
| Optimal guarantee for four offers | 0.9068805166 | 0.9068805167 |

The middle three rows hold the longer decision tree and its conditional label distributions fixed. The policy may assign a different distribution of cutoffs to each of the two cases at a given history. They must still meet the joint probabilities in equation (2.7) and the boundary conditions in Section 2. Other four-offer policies have no such constraints. A bound on this class alone cannot settle an inequality between the two unrestricted optima.

The earlier [optimal-flow paper](../adjacent-optimizers/turn.pdf) already gave tighter bounds on the two unrestricted values. The new claims concern the coverage of the randomized rule, the effect of changing an allocation, and the optimum over the stated class for the specified tree. The [independent-multiplier problem](../independent-multipliers/split.pdf) changes the law of the auxiliary variable. Here that law stays fixed.

## Checks of the original infima

1. [The contact equations](anc/check.py) construct the four- and five-offer trees separately. The rational calculation inverts each derivative matrix and bounds the first Newton step. Section 5 proves the uniform derivative estimate, existence of the two roots, validity of the policies and the matching upper bounds by ordinary laws. Strict inequalities follow by enclosing the roots. [Output](verified/check.txt)
2. [A second calculation](anc/brackets.py) requires no solution of the contact equations. On each interval between cutoffs it compares the affine policy coverage to a scaled tangent of the concave prophet curve at both ends. The lower bounds in this check are weak inequalities. For the strict upper bounds it computes the optimal online reward by backward induction and sums the largest two offers over 1,296 and 32,768 ordered samples of two explicit finite laws. [Output](verified/brackets.txt)

## Checks of the split

The [first computation](verified/check.txt) propagates separate lower bounds for each possible next state through all nine interior histories. In particular $s-\eta/3>1/600$ for every allowed allocation. Here $s$ is the chance that the skip is still due and $\eta$ is the pass probability. This inequality is essential for the common upper bound on the expected number of observations while a slot is open. Checking only the proposed optimal allocation would leave a gap.

For the sorted rule, the two slopes of the continuation costs at each history have the order required by Proposition 4.4. This proves global optimality on the given tree. The program checks the strict comparisons and rounding before printing the enclosures. It also verifies the change of sign for conditional means at each of the three histories with one slot and one pass left.

The [second computation](anc/dual.py) integrates in the cutoff variable and uses trial cuts to obtain bounds by lines. It uses the six contact intervals from the first computation and both independently checked value bounds. It checks that the centers and order of the cells agree. The resulting [wider intervals](verified/dual.txt) suffice for the midpoint and 90% comparisons. This is a separate evaluation conditional on those input intervals.

The [negative controls](anc/controls.py) check signed rounding and reject six changes to the data or bounds. [Control output](verified/controls.txt). The [table check](audit/tables.py) compares all three tables, three terminal losses and four breakpoints with the calculation and rejects four altered Lean reports. The [chart generator](audit/chart.py) checks both ends of each displayed interval before plotting its midpoint.

Section 7.1 illustrates the earlier all-capacity proof. The [row check](audit/row.py) verifies the substitution for five slots and 21 versus 22 offers from the two recorded results for rectangle 3,078. To regenerate the local bounds themselves, use the [full replay](../uniform-lower-bound/anc/replay.sh).

## Formal scope

[Support.lean](anc/Support.lean) proves the integral comparison for measurable allocation densities with respect to a finite measure, its equal-mass consequence, and the two-price propagation inequality including clipping. It also checks the pending cutoff comparison and the algebra for the conditional mean loss. A replay on an extracted copy used Lean 4.19.0 and Mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The [eight reports](verified/lean.txt) use only propositional extensionality, classical choice and quotient soundness. The check excludes placeholders. The exact coverage identity, the full dynamic program and the numerical certification in this article are mathematical and computational arguments outside Lean.

## Build and review

Two clean extractions of the source archive underwent three passes of pdfLaTeX each. The resulting PDFs were identical to the inspected 20-page copy. All 27 fonts are embedded. All 121 internal links resolve and the 14 external targets match the manuscript. Eight project references and the row used in Section 7.1 point to a [fixed revision](https://github.com/nazeeh111/open-mathematics/tree/4c7e9c82e60f2c786f9fbaf2fbef029642b306c8/problems/22-multi-unit-prophet-inequality). The final logs show no warnings or box diagnostics.

| File | SHA-256 |
| --- | --- |
| `shorten.tex` | `331eac1c0fd666c37e36d20d798485423a42c998e94d3d711d5e05bda0949cb5` |
| `shorten.pdf` | `349b221d563fdce4ed7d411179c3e93ad9c4d7e8858b6d60456746dcde517699` |
| `shorten-arxiv.tar.gz` | `872f506bcb122a61d8d1ad2a9704fad061167815c3d217235d5b9ee035a9bd17` |

Four separate internal readings checked the probability model, optimization over allocations, original infima and second calculation. They led to the explicit distinction between randomized cutoffs and their conditional means, Proposition 4.2, the plot in Figure 4 and stronger tests of the programs. These checks do not constitute external peer review.

Nazeeh Abdul-Hadi chose the problem and the known-law model, prioritized the two-choice case and directed the search for a uniform comparison, exact tests at both horizons, formal verification and reproducible preprints. OpenAI Codex developed the arguments, computations, formalization and figures, prepared the article and conducted the internal checks. No submission to arXiv or a journal is claimed.
