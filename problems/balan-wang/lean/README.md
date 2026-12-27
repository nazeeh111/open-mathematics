# Lean proofs for critical real frames

Use Lean 4.19.0 and the pinned Mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. In this directory run

```sh
lake exe cache get
lake build
lake env lean InverseSquare.lean
lake env lean Minimax.lean
lake env lean Exchanges.lean
lake env lean ExchangeTrace.lean
lake env lean Restoration.lean
lake env lean Restrictions.lean
lake env lean PowerMoments.lean
lake env lean Complement.lean
lake env lean MeanExchange.lean
lake env lean OrbitTests.lean
lake env lean PlaneCounts.lean
```

The cache command is optional if dependencies are already built. The default target contains all 38 local modules. The entry points print their axioms. The reported build uses only `propext`, `Classical.choice` and `Quot.sound`. No custom axioms or admissions are needed.

## Statements

For $n+1=2m$, vectors are functions on finite ordinals with real values. Write $s(x)=\sum_j x_j^2$. A row array is a function from row indices to vectors. In `CriticalFrames.Geometry`, the predicate `Bound A a` means

$$
   a\,s(x)\le\sum_{i\in S}\langle A_i,x\rangle^2
   \quad\text{for every }|S|=m\text{ and every }x.
$$

It expresses a **squared** lower bound. For $a\ge0$ this is equivalent in ordinary singular value notation to $a\le\omega(A)^2$. The development works directly with the inequalities and does not require a spectral library.

| Entry point | What it checks |
| --- | --- |
| [CriticalFrames.amplitude_iff](Amplitudes.lean) | The same admissible constants for the square blocks and for the amplitude map with squared distance $\min(s(x-z),s(x+z))$. Real linear functionals, no rank assumption. |
| [CriticalFrames.maximum_amplitude_iff](MeanExchange.lean) | Exact equivalence for the largest absolute sensor error, stated using the existence of a coordinate attaining the lower bound. No rank assumption. |
| [CriticalFrames.Geometry.inverse_square](InverseSquare.lean) | For every $m\ge2$, unit-bounded rows and any such $a$, one has $a m^4\le160000^2$. The same file gives the direct amplitude version. |
| [Stable.exchange_sign, euclidean_sign and cube_corner](Exchanges.lean) | For any row count, the sign factorization at an extremal block follows from inequalities for single row exchanges. These hold at a Euclidean worst block. For the cube, every datum on the block is saturated and the signs agree with the exterior coefficients up to reversal. |
| [CriticalFrames.Geometry.Stable.exchange_trace](ExchangeTrace.lean) | For any positive common squared lower bound $t$ and $0<m<n$, the sum of squared dual lengths on each square block satisfies $t\sum_i\|d_i\|^2\le 2-1/m$. This uses an exterior row and all its replacements, without a row length constraint. |
| [CriticalFrames.Geometry.Stable.distance_deletion](Restoration.lean) | Squared distances to the span of the other rows increase on deleting another row. The product identity for both orders of deletion gives a bound on a pivot that restores another distance. The file also bounds the number of restorations between two separated thresholds. The probability limits and moment representation in the [projection paper](../crowding.pdf) are written proofs. |
| [CriticalFrames.Geometry.Stable.deletion_moments](PowerMoments.lean) | For any positive multiplicative function on positive inputs, the weighted sums over all row deletions equal the two stated multiples of the lower-level mass. Taking the function on squared lengths to be the power $b/2$ gives the two unnormalized moments of a deleted distance under power weighting. The projection trace is proved from tightness. |
| [Complementary.stable_iff and Complementary.dual_mean](Complement.lean) | Two positive-dimensional Parseval arrays whose row Gram matrices sum to the identity have the same positive squared lower bounds on their square blocks, assuming their dimensions sum to the row count. For every test function on row sets the normalized reciprocal-volume averages agree after complementation. |
| [CrossOrthogonal.exchange, CrossOrthogonal.cancel and Complementary.distance_comparison](Complement.lean) | The signed chart identity for complementary blocks, the cancellation of the four squared evaluations, and the resulting lower ratio bound when the four inequalities hold. These comparisons use squared Euclidean row volumes. |
| [Stable.mean_exchange, CrossOrthogonal.mean_cancel and mean_comparison](MeanExchange.lean) | The coefficient identity and cancellation for ratios to the mean absolute maximal minor over all one-row extensions, as used in the [power bound](../gain.pdf). The angular and slab estimates are written proofs. |
| [orbit_tests, orbit_upper and parseval_upper](OrbitTests.lean) | A positive difference of the test forms excludes a proposed squared lower bound. The mixed test permits different blocks and thresholds, including a bound for the whole array. The Parseval test rules out a candidate from its weighted coefficient inequalities. These proofs take the test inequalities as hypotheses. |
| [plane_energy and parallel_loss](PlaneCounts.lean) | The parallel-line incidence identity and the resulting lower bound on rank loss, given the pair incidences, cardinalities, parity and two one-sided count bounds. The Fourier argument supplying those bounds and the character-sum estimates are written proofs. |
| [CriticalFrames.Geometry.Stable.restrictsTo](Restrictions.lean) | A uniform squared lower bound for the original square blocks survives projecting off selected rows and dropping further measurements, when both arrays have orthonormal columns. The proof assumes a lift of each new signal to an old one with the specified evaluations. It does not construct a whitening map or formalize the random model in [the volume paper](../volumes.pdf). |
| [CriticalFrames.Geometry.Extension.one_point](OnePoint.lean) | A one-point Euclidean Lipschitz extension with arbitrary index type, proved from a finite variance argument and compactness. |
| [CriticalFrames.Geometry.Recovery.sharp](SharpRecovery.lean) | A single choice of decoder for every datum under a squared lower inequality into finite-dimensional Euclidean space. The sufficient condition is $3s(e)<a s(x)$. The same file specializes to amplitudes. |
| [CriticalFrames.Geometry.Recovery.sharp_odd](Majority.lean) | The sufficient condition $5s(e)<2a s(x)$ in odd signal dimension, using [the gain on an extra row](ExtraRow.lean). |
| [CriticalFrames.Geometry.Recovery.necessary and minimax](Minimax.lean) | A guarantee at squared noise radius $e>0$, squared signal floor $r$ and squared error $b>0$ forces the block bound $e/b$. Conversely, if a lower certificate $a>0$ satisfies $3e<ar$, or $5e<2ar$ in odd dimension, this block bound is sufficient. |

In the last row, $e,r,b$ already stand for squared quantities. Taking $a=\omega^2$ gives minimax error $\varepsilon/\omega$ at ordinary noise radius $\varepsilon=\sqrt e$. The bound on signal norm is one-sided. The proof does not assume that a decoder is linear or continuous.

## Proof structure and limits

The formal inverse-square proof uses two affine charts for lines in a plane. Projection updates and a recurrence for squared row volumes replace the use of trigonometry and eigenvalues in the article. A maximal inequality bounds the sum of coordinatewise worst slopes. Incidences transfer it to square row sets. The final estimate has the same order as the article with a larger constant. No part of that estimate implies a universal exponential upper bound.

The recovery proof is an existence and optimality theorem. It does not execute or verify the rational solver, prove the sharpness example for the endpoint, establish the least-squares amplification formula, or certify the experiments. The positive and elliptic families, optimality in dimensions three and four, fixed-surplus counterexample and other topics outside the statements above are separate written or computational arguments.
