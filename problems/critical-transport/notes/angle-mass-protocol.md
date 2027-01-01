# How much of a tilted lattice can a polymer see?

Take the self-avoiding walk with the integrable rhombus weights of [Glazman and Manolescu](https://arxiv.org/abs/1708.00395). The rows have unit horizontal sides and angles between 60 and 120 degrees. Use the strip and spectral conventions of [the crossing mass preprint](https://github.com/openai/math/blob/main/preprints/Critical-strip-crossing-mass-on-the-honeycomb-lattice-September-26-2026/main.pdf), equations (2), (4) and (6).

Our proposed rule uses only the total perpendicular height in units of one regular band. If the angles are $\varphi_i$, let

$$
H=\frac{2}{\sqrt3}\sum_{i=1}^N\sin\varphi_i.
$$

Let $m$ be the unnormalized first rightward displacement moment of paths returning to the source side. Let $B$ be the total mass reaching the far side. The prediction is

$$
m\sim A H^{3/4},\qquad B\sim b H^{-1/4},
\qquad b=\frac{4\cos(\pi/8)}{\sqrt3} A .
$$

The [earlier forecast](arch-protocol.md) specified $A=0.45112843079865\ldots$. The new relation gives $b=0.96253140364587\ldots$. There is no parameter fit. Both predicted coefficients are intended to apply to arbitrary row orders in this particular integrable family.

## New tests

Use 16, 32 and 64 rows with the following repeating lists of angles. Compare each moment to its leading term and the difference from 32 to 64 rows to the predicted difference. At 64 rows the primary targets are a relative error under 4% for each raw return moment, under 1% for each return difference and under 1.5% for each crossing mass. Use measured divided by forecast minus one. These are numerical predictions about available widths. The limiting argument gives no such finite threshold.

| Strip | Angles in degrees | Predicted $m$ at 64 | Predicted $B$ at 64 |
| --- | --- | ---: | ---: |
| Square | 90 | 11.3707000823 | 0.3282861586 |
| Mixed | 60, 75, 90, 105 | 10.9369918231 | 0.3325694441 |

A further structural prediction is exact agreement after any permutation and after replacing any of these angles by its supplement. This is a symmetry test and cannot be counted as a statistically independent success.

## Timing and methods

The regular honeycomb arch calculation through 256, the regular crossing masses through 16 and other earlier project results are known. A separate honeycomb-only projection calculation for the level experiment is already running. The regular comparisons of the new formula for $b$ are retrospective. Neither the square nor the mixed-strip moment and crossing calculations on these targets has been run. The new evaluation will use the missing fourth harmonics of the arch polynomial and a derivative after adding a flat row. Check small systems by a separate computation wherever possible. Record unresolved intervals or failed bounds.
