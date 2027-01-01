# Prospective test of bridge and irreducible displacement moments

The target is a new infinite-length strip calculation. Before freezing this proposal we ran the two walk resolvents, the direct classical spin check and the continuum quadratures. Older experiments included finite polymer counts, boundary probes in triangles, a strip transfer for growth constants and a renewal analysis using the finite estimates of recent preprints. The new target tables have not been evaluated.

## Geometry and measures

The vertex set is $(t,j)$ with $t$ any integer and $0\le j<h$. Join horizontal neighbors. Also join $(t,j)$ to $(t,j+1)$ whenever $t-j$ is odd and $j+1<h$. Bottom port 0 belongs to $(0,0)$. Top port $t$ belongs to $(t,h-1)$ for $t-h$ even. The horizontal unit is half a port pitch and physical height is $h\sqrt3/2$ pitches. Thus the squared slope is $t^2/(3h^2)$. The transverse level between rows is crossed exactly at the corresponding vertical bonds.

Sum $x_0$ per visited vertex, multiplicatively, over every simple path between these ports. At $h=1$ the weight at an admissible offset is $x_0^{|t|+1}$. The sum over offsets is $2x_0^2/(1-x_0^2)=2(\sqrt2-1)$. The main targets are the unrestricted bridge weight $B_h$, the irreducible weight $I_h$ and both second and fourth slope moments under each normalized measure. An irreducible has no intermediate level crossed just once.

## Prediction

Let $G$ be the top-to-bottom matrix element of $(3I-A)^{-1}$, with $A$ the adjacency matrix. It equals the specified bottom exit probability. Let $S$ be $\sqrt3$ times the exit probability with the top reflection of [the forecast](../STRIP.md). Three arrays of endpoint weights are used.

| Rule | Weight before normalization |
| --- | --- |
| Primary blend | $G^{1/4} S^{3/4}$ |
| Walk control | $G^{5/8}$ |
| Spin control | $S^{5/4}$ |

Give each array its own single multiplier, independent of $h,t$, so its row-one total agrees with the geometric series. Use reflection symmetry for both signs of $t$. For any array $B_h(t)$ subtract the convolutions $\sum_{j=1}^{h-1} I_j * B_{h-j}$ to obtain $I_h(t)$. Compute raw moments under this subtraction using the binomial theorem and zero odd moments. The moment tables give signed predictions, without imposing positivity after subtraction.

The forecast uses a shifted Fourier sum with 4,096 points and $|t|\le72h$. Negative roundoff in either input profile is clipped at zero after a sign check. Doubling the grid changed the listed raw predictions by less than $2\cdot10^{-11}$ in relative terms. This is a numerical sensitivity check. Row one is a control. No recalibration is allowed on higher rows.

## Scores

Use heights 2 through 12 and report all six quantities at every height. The primary score is the maximum of the absolute relative errors at height 12 in the two second moments. The proposed target is below 5%. Report the same score for both controls, plus the maximum over the four moment predictions at that height and the absolute relative errors in each total. The direction of the relative error is prediction divided by measured value minus one. Report failures even when a control wins. Heights 13 through 16 are optional computational extensions and are already forecast. The continuum numbers are a separate comparison. No fixed-height convergence to them is being assumed or tested as a theorem.

Verify the transfer on small finite strips by direct path enumeration, include a bound for the unbounded horizontal directions, and report arithmetic errors separately from these prediction errors. If a run fails before height 12 the primary test remains unscored.
