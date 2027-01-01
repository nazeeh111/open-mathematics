# What the strip calculation settles

[Working paper](output/pdf/strip-universality.pdf) · [Experiment](LEVELS.md) · [Last obstruction](POSITION.md) · [Reproduction](verification.md)

**Assessment · 1 January 2027.** The full planar scaling limit remains out of reach. The strongest result is a proposed scaling limit for the *heights* at which a critical honeycomb walk crosses a strip just once. The argument discards the horizontal location of every crossing. Recovering a planar curve requires new information. More precise totals over the same strip exits cannot supply it.

## What survives the audit

**Finite statements.** Write $B_j$ for the critical weight of all paths from one bottom port to anywhere on top of a $j$-row strip. If $0<i_1<\cdots<i_k<N$, put $i_0=0$ and $i_{k+1}=N$. Then

$$
\Pr(\text{each specified level is crossed once})
   =\frac{\prod_{j=0}^{k}B_{i_{j+1}-i_j}}{B_N}.
$$

Cut at the unique crossings. Each piece uses a disjoint band of rows. Its starting port may be translated to the previous endpoint, and the weights multiply. Every compatible tuple reconstructs one path. This explains the calculation behind the forecast. A specified final horizontal position would constrain the sum of the pieces' displacements and destroy this product of totals.

A second exact result uses $q_j=\binom{2j}{j}/4^j$, the probability of a fair walk returning at time $2j$. The numbers $\sqrt{q_j}$ are the probabilities of visiting $j$ by adding independent positive integer gaps. Two independent copies have the walk's zero set as their intersection, in units of two steps, even conditioned to visit $N$. [Proof](paper/edge_root.tex). This finite equality concerns the constructed sets.

**Working proofs using stated inputs.** The [strip mass preprint](https://github.com/openai/math/blob/main/preprints/Critical-strip-crossing-mass-on-the-honeycomb-lattice-September-26-2026/main.pdf) gives two-sided bounds. The [manuscript](STRIP-LIMITS.md) uses its finite polynomial identity and the [rhombic contour equation](https://arxiv.org/abs/1708.00395) to derive a leading constant, $B_N\sim0.9625314036\ldots\,N^{-1/4}$, and an extension to tilted rows. Bounds up to constants alone allow persistent oscillations in ratios. The recent [prescribed-endpoint work](https://github.com/openai/math/blob/main/preprints/Critical-honeycomb-chords-with-prescribed-boundary-endpoints-September-26-2026/main.pdf) obtains a length exponent in a regular hexagon. It does not supply the normalized endpoint law after an obstacle is removed.

The factorization then gives the limiting closed set of heights and its normalized counting measure. The set agrees in law with the limit of the square-root construction. Two independent uniform heights lie in the same uncut piece with limiting probability **1/7**. The comparison to a continuum curve uses [restriction](https://arxiv.org/abs/math/0209343) and [bridge decomposition](https://arxiv.org/abs/0909.0203). The sharper $N^{3/7}$ threshold for predicting many successful levels uses further [transfer identities](https://github.com/openai/math/blob/main/preprints/Uniform-marked-polygon-estimates-and-sharp-finite-bridge-moments-September-26-2026/main.pdf) and a [projection estimate](https://github.com/openai/math/blob/main/preprints/Critical-honeycomb-chords-with-prescribed-boundary-endpoints-September-26-2026/main.pdf). The extensions here have no external peer review. The [existing formalizations](https://github.com/openai/math/blob/main/lean/docs/237.md) have narrower scope.

**Measured evidence.** In [one prospective 128-row distribution](LEVELS.md) over 8,001 pairs the largest error over events was 0.33962 percentage points for the blend and 0.16682 for the walk alone. Earlier small-strip data were known. No polymer values were fitted. All five rules share the same leading power, so this test supplies no evidence that the magnet is essential. The [negative weights](results/side_obstruction.json), [missed bridge target](STRIP.md) and [failed gap and adjacent-source predictions](STRIP-LIMITS.md) limit broader claims.

## How far this gets toward the original conjecture

For a boundary obstacle away from the marks let $Q$ be the ratio of excursion kernels after and before deletion. The [boundary argument](paper/planar.tex) gives $R_w\to Q$ and $R_1\to Q^{1/2}$ for the specified approximations with matching straight neighborhoods at both ends. **The step $R_0\to Q^{5/8}$ is open.** It is needed for $R_0^8$, $R_w^5$ and $R_1^{10}$ all to approach $Q^5$. A [two-stage deletion](paper/defects.tex) has zero second-stage polymer and magnetic cost but retains a fraction $(3-\sqrt3)/6$ of the walk's logarithmic cost. Microscopic agreement cannot be imposed term by term.

One cancellation does follow. In the regular strip use port pitch one, bottom source $a=0$ and triangle centers $v_t$. Write $K_N(j)$ for the return mass at port $j>0$, $m_N=\sum jK_N(j)$ and $M_N=\sum_{t\ne a}|t-a|Z(a,t)$ for the distance-weighted mass over both edges. The [linear winding test](paper/response.tex) at $p(z)=z-v_a$ equals

$$
\frac{i}{M_N}\left[\frac{\sqrt3}{2}(N-2/3)B_N-2\cos(\pi/8)m_N\right]\longrightarrow 0.
$$

Indeed the two return turns are $\mp\pi$, the upper turn is zero and the upper horizontal moment vanishes by reflection. Each center is inset by one third of a row. The distant ends may be sent to infinity first by exponential decay at fixed width. The leading terms cancel by the two [strip amplitudes](paper/edge_statement.tex) and $M_N\ge2m_N$. This checks one test in one geometry. Already a quadratic test involves the unknown lateral second moments.

**A direct test of information loss.** Keep the exact joint law of the cut heights, with successive gaps $h_j$. Assign each gap zero horizontal displacement. Alternatively assign it $\pm h_j$ with independent fair signs. Both constructions preserve every height measurement and left-right symmetry. For total displacement divided by $N$, the first variance is zero. The second is $\mathbb E\sum_j(h_j/N)^2$, exactly the probability that two uniform heights share a gap. It tends to $1/7$ under the height law above. These are abstract extensions of the data. Neither is asserted to obey the honeycomb path rules.

**Last attempt.** We tried retaining the row of a mark in the commuting transfer calculation. The [exact four-site certificate](POSITION.md) gives complex ranks 239 and 240 before and after adjoining the required derivative. The proposed homogeneous local continuation fails even to first order. A weaker equation or a different representation might work.

**Reopen for a spatial estimate.** A sufficient target is vanishing of the [normalized winding sum](paper/response.tex) with phase $e^{11iW/8}$ for every fixed test $(z-v_a)P(z)$, with $P$ polynomial and $W$ the path turn. It must hold along the converging polygons, chambers and restrictions in the [ordered path reduction](paper/paired.tex). With its additional finite inputs this would give ordered $\mathrm{SLE}_{8/3}$ for the supported endpoints treated there. Even a strip endpoint law would need an extension to perturbed domains.

The general dilute loop limit and an automatic classification of critical systems remain beyond this argument. [Macroscopic loops](https://arxiv.org/abs/1707.09335) for $1\le n\le2$ and [proposed continuum correlation formulas](https://arxiv.org/abs/2612.13145) address different questions from convergence of the lattice ensemble. [Boundary response and composition](paper/operators.tex) give exact reductions when the retained state space stays manageable. [Recursive examples and a computability obstruction](output/pdf/critical-laws.pdf) explain both the value and the scope of that approach.
