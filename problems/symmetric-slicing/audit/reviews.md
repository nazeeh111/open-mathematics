# Proof review record

The manuscript is a research draft. The following were bounded independent readings by AI assistants. They used snapshots of the project without the lead conversation. They do not constitute external peer review. Scope varied by reading. An input digest identifies a local review packet and does not imply that every line of the final manuscript has been independently checked.

## Findings that changed the work

| Passage | Discriminating check | Disposition |
| --- | --- | --- |
| Trapping and the meaning of the formal laws | For a disconnected symmetric trap on the line the determinant ratio can be seven while the witness correlation is one. | Restrict the correlation statement to convex traps. The exact tilted ratio for measurable traps stays valid. |
| Level-set conditioning | A nearly uniform density can have very small sets at the lowest heights. Directly averaging an inverse covariance there loses control. | Group those levels into a single log-concave conditional law. Use the retained upper levels for the quantitative conclusion. |
| Spectrum | Nonattainment by an individual law does not by itself separate the numerical infimum in a fixed dimension. | Bound the third derivative and the power remainder. This gives a strict lower bound above the limiting per-coordinate constant at orders above one. |
| Radial endpoints | The cap derivative must include the change of normalizer. In the infinite-cap family the plateau probability must be multiplied by its radius in the mean. | Recompute both derivatives. The plateau function has an interior maximum. Retain the failed derivative as a negative control in the numerical checks. |
| Prescribed moments | At dimension, moment exponent and plateau radius all equal to one, the derivative formula yielded $54/100$ in an earlier draft. Direct differentiation gives $39/100$. | Insert the missing $-(2-\beta)J\eta$ term and strengthen the barrier. Check the corrected barrier and cleared algebra in [Lean](../formal/Profile.lean). The variance case does not see this term. |
| Extension below order one | For the eighth moment and order one half, a truncated Laplace law beats both the uniform law and the untruncated Laplace. | Limit the sharp high-moment claim and give the counterexample and a finite-parameter reduction. |
| Partition functions | The relation between the two dilations of Ball's body has exponent $d/(d+2)$. The active comparison uses only the tangent of the log partition function at one temperature. | State the unconditional inequality before giving a sufficient criterion. For the double cone the two ways of choosing a uniform comparison have opposite signs. |
| Determinant moments | A projection under the tilted measure can inadvertently be treated as an independent original sample. The exact fourth moment in the independent-entry case fixes the sign of the cumulant term. | Identify the law at each replacement and include the sign comparison in the [source audit](sources.md). |
| Random sections | Haar probability and probability weighted by the section integral differ. A scalar error estimate alone does not control a growing log determinant. | Bound the change of measure and the squared Frobenius error separately. Check the directional formula on actual cube sections. |
| Linear images | For $Y=((X_1+tX_3)/\sqrt{1+t^2},X_2)$ with uniform inputs, the column sum in the first estimate is of order $t^2$, but the entropy increase is of order $t$. | Retain the sum of the row lengths after selecting the large columns. Check the stronger statement using two translated cubes. |
| Projected samples at other orders | For that example the order-two overlap after multiplying by the selected determinant is $1-t/3$. The four integrals in the sinc test give $55481/103680$. | Check scaling explicitly. Include the tie at order three and reversal above it. |
| Low-dimensional spherical estimate | A four-by-four rectangle grid in dimension five did not certify the inequality. | Use an eight-by-eight grid and keep the coarser one as a negative control. |
| Gaussian trap | The coefficient must hold both at the contact point and on the two unbounded pieces. | Check the discriminant, rational lower polynomial and four Bernstein lists separately. |
| Zonotopes | Deletion probabilities come from a tiling. Individual signs are dependent. The projection comparison can reverse for an individual segment. | Bound each projected tile center by an operator norm and use all the segment directions. The curvature calculation and final count are checked in [Lean](../formal/Surplus.lean). |
| Fixed extra factor | With an additional polytope, two tiles having the same free indices may have different endpoint signs. | Index the signed sum by the entire tile. Take limits of the joint index and sign probabilities. |
| One extra coordinate | A plateau at the density maximum can give an atom in the original information variable. The conditional right tail must be estimated above the minimum. | Work above height eight, verify the recovery identity on both sides of the cutoff and specify the variance ceiling on each subsequence. |
| Separate temperatures | A smooth bump in the variation of the potential must also be even. A two-coordinate product test challenges the proposed inverse of a sum. | Use a radial bump. Give an explicit finite parameter and a strict rational separation for the counterexample. |
| Moving sections | For a ball section changing radius, its full block accounts for all the volume change. A single coordinate accounts for a fraction $1/n$. | State the multiplicity convention and the contribution from the axial weight. Check the constants at 24 box directions and ball dimension 15. |
| Test using conditional covariance | Rotating a uniform square through 45 degrees changes the axis test. A negative coefficient would not transfer the sign. | Specify the changes of variables preserving the axis and the sign of the coefficient needed for the inference. |
| Finite-power comparison | An arbitrarily small perturbation can have an entropy gap below the fixed scalar difference from the Gaussian output bound. | Use the periodic test with an error proportional to the entropy gap. Check both constraints and the normalization of the attaining input. |
| Near uniform laws | A nonuniform density with rare fluctuations can lose information on truncation. The unsupported lower tail also causes trouble for direct conditioning. | Bound the lost second moment using a fourth moment after clipping, reapply the body comparison separately, and handle each of the remaining bounded dimensions by radial contraction. |
| Comparing scales | The rate parameter must vary while the dimension and the underlying law remain fixed. The product inequality goes in the wrong direction for fixed-dimensional transfer. | Use a common exponential sample and pointwise monotonicity. State exactly where $N=d+2$ is used. |
| Quantiles of the auxiliary height | A translation of every quantile by the same amount survives the oscillation estimate. | Integrate the distribution inequality from a low quantile to the median. Include the dependence on the upper bound for the scaled gap in intermediate estimates. |
| Cost beyond the linear part | The rate and the dimension play different roles. A first-order comparison alone allows the wrong sign at the next order. | Reuse one exponential at every rate, subtract the linear part before truncating, and check the factor $(N/(N+1))^2$. |
| Standalone transfer paper | The cutoff charge bound fails at large negative arguments. A multiplier bounded on a restricted body need not be admissible on the original support. | Require a nonnegative argument and domination under the law actually used. The multiplier $e^s$ works globally by convexity. Skip conditioning on a null upper tail. |
| Finite comparison and rational tests | An axiom report does not describe the assumptions on the quantile derivatives. The chosen polynomial bounds need not be accurate for large gamma shapes. | State all deterministic inputs in the formal audit. Limit the integral certificate to its twelve checked pairs. |
| The dimension of the projection | A continuous gamma family alone would allow shapes strictly between zero and one. | Extract independent directions from the dual norm, then bound the variance of the remainder by its vanishing Lipschitz constant. Show explicitly that every positive integer shape gives a strictly positive gap to the random levels. |
| Covariance in the remaining directions | Convergence on each unit vector need not bound a determinant in growing dimension. | Pass first to a fixed-dimensional joint law with one scalar quadratic test. Its translated-ball quantiles are even convex functions. Bounded variance on all limiting dilates forces their mean to be constant. |
| Sharp comparison with the moment body | A bound by an unspecified multiple of $(p-1)v$ cannot identify $4/3$. | Expand the centered log moment to retain the coefficient $v/2$ and bound the remainder by a constant times $(p-1)^2v$. Substitute on both sides of $4/3$. |
| Stability | A small entropy change does not by itself bound a covariance-matched radial map on rare events. | Distinguish rare fluctuations, use the binary observation estimate there and bound individual radii by the dimension plus the potential. |
| Linear maps in the stability corollary | A projection of a four-cube can be an octagon, which lies outside the planar classes in the compactness proof. | State invertibility and discard loops when testing the tree criterion. |
| Cycle identity | Grounding a Laplacian and taking a quotient by constants have different meanings. | Use row differences for the quotient, then check both matrices and all three determinant normalizations by exact enumeration. An independent bordered-determinant computation also recovered both negative fractions. |
| Channel comparison | A trial value of the convex objective gives a bound in only one direction. | Use a positive derivative at the second trial to certify the other direction. Independent scalar integration agreed with the enclosures. No simultaneous sign claim about derivatives is needed. |
| Statement audit | Conditional results can have only the standard Lean axioms. | Explain inputs independently of axiom lists. The normalization, conditional event, equivalences and multiplication of ratios have separate public statements. |

## What to inspect first

- For the [geometry paper](../cells.pdf), compare the energy in a section subspace with the energy of the section's own cell. In Section 3 the mean moment is varied while determinant one and stability are preserved. The numerical ranks depend on a preprint, as described in the [source audit](sources.md).
- For the [Gaussian channel obstruction](noise.md), check the different directions of relative entropy, then the sign of the tangent-line estimate at the second signal strength.

- For the [transfer paper](../same-dimension.pdf), first check the signed quantile velocity and the lower endpoint estimate in Section 5. Next follow the subtraction in $C_s$ and the factor $N+1$ from weighting the exponential by $e^{-s}$. The finite inequality has a [Lean counterpart](../formal/Quantile.lean).
- To challenge the main geometric reduction, start with the first three formulas in the section on the two extra points, then [FinalCheck.lean](../formal/FinalCheck.lean).
- For the new scalar inequality, check the change of sign of the infinite-cap derivative, the convex penalty argument ruling out other optimizers and the equality case of the rearrangement.
- For projections of cubes, distinguish sampling the projected distribution from sampling uniformly in its support. Check the two matrix inequalities on the respective sides of that distinction.
- The transport estimates depend on analytic identities and exact scalar certificates. Read both. The stability result controls the deficit of a variance inequality. A proof that an entropy optimizer makes this deficit vanish would require a further argument.

## Snapshot index

The short identifiers below are prefixes of content digests. The underlying packets are local working records. The public source, proofs and replay scripts stand on their own.

| Subject | Snapshot identifiers |
| --- | --- |
| Conditioning, transport and covariance price | 028a72006e22, 14527333b701, 71a859ca5618 |
| Spectrum, finite and infinite endpoints | 267b57bb6c45, 0d7358a2faf6, a8e21e6ab8b5, 5cec4f08bcbc, 9b3ce1504c6f |
| Growth hypothesis and revised partition proof | 9de5fca5a94d, 4e404d3d5e4f |
| Random determinants and sections | 3e6a699a0691, 7226a3d0a6d7, 08dd33047ed7 |
| Projected densities and orders | ea3b2e44fba8, 4436e33d07a1 |
| Symmetry and transport stability | b39c3776f91c, 61479a4640c0, f7e20e65e016, 3684b4a2f5f6 |
| Gaussian sampling | eb53745a7615, 2f4a8369219b |
| Fixed surplus, scalar proof and mixed tiles | d59618c86913, 9bdb264a9920, 9d2dd9a03f82 |
| One extra coordinate and second variation | 5a9b2f16db4c, e60c0fbd9f00 |
| Changing temperatures and varying separate potentials | 68be2955976a, 90542d071cc9 |
| Moving sections and the scalar tilt bound | 85cb26225dec, 72ee2059b3d5 |
| Finite power and conditional covariance | 2b7e017f053b, fe97bd11ac72 |
| Same-dimensional neighborhood and positive-rate integral | fb4583a57a8e, 21fe69480c09 |
| Coupled heights and contraction scales | d42612af29c3, d64e9b0a0e18, 7e95bfd27648 |
| Formal statements and their meaning | 85c0c5177c52, 85ccf14ebfd4 |
| Height velocity and subtraction on rays | 4f24a2207a57, ce5f91213d70 |
| Integrated comparison, rational enclosure and standalone argument | 6eff9070ca81, 5dbb1f8d007a, 7dcc71c2a804 |
| Integer shape and covariance on large dilates | 694998ac050f |
| Direct stability, formal and numerical scope | a7677b3cfce8, fc11baac32c2, a64162da513a |
| Nested projections, rank gain and independent cycle checks | ab0ac8acfdb5 |
| Two observation models and scalar certificates | 376643decbc2 |
