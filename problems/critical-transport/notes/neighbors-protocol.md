# Two neighboring ports

Can the probability that a polymer avoids a returning arch be read from a different experiment with two crossings?

Use the free-end regular honeycomb strip of the [arch test](arch-protocol.md). A port spacing is one. Fix adjacent sources 0 and 1 on the same side. Weight each disjoint pair by the product of the two path weights. Disjointness is at vertices. Write

- $B_N$ for the ordinary one-crossing mass to the opposite side, with no constraint on interior levels.
- $L_N$ for the total mass with **both** paths going to the opposite side.
- $A_N$ for the total mass with the first path returning to a negative port and the second reaching the opposite side.

Write $c=\cos(3\pi/8)$, $d=\cos(\pi/4)$, $r=1-1/\sqrt2$ and $P_N=2c A_N/B_N$. This last quantity is an avoidance probability. Sample a rightward arch in an infinite half-plane with probabilities $2c$ times its weights, require that it fit in the first $N$ rows, and start an independent strip crossing one port beyond its end. Count success only if they share no vertex.

## Proposed identities

Our strip calculation predicts $P_N\to r$. A further guess is an exact identity even before taking limits,

$$P_N=r\left(1-\frac{L_N}{B_N}\right).$$

The empty strip gives zero on both sides. A calculation by hand in a single regular row gives $L_1/B_1=1/2$ and $P_1=r/2$. These two small checks motivated the guess. We have not calculated either of the two-path sums for $N\ge2$.

For a separate, more speculative test, suppose a derivative in the inclination of an extra row has the leading behavior suggested by the physical height rule. This need not follow by differentiation of a real asymptotic. It would give

$$N L_N/B_N\longrightarrow \frac{2d}{3\sqrt3\,c}.$$

If the finite identity holds, the corresponding prediction for $N(r-P_N)$ is $r$ times this constant. Use a tolerance of 5% on the scaled values at 64 rows. Check the finite identity at heights 2 through 8 and at 16, 32 and 64. Report failures and intervals containing zero as such. A narrow interval containing zero cannot prove equality.

## How to challenge it

Independently of a direct transfer on small strips, obtain the two quantities from the flat-row derivatives of the moment and transmission. Their mixed derivative uses two added rows, while the curvature uses just one. Any discrepancy in these two observables matters, even if the leading probability is right. Earlier one-path masses, arch moments and angle tests are known. The 128-row one-path computation for the level forecasts is running separately.
