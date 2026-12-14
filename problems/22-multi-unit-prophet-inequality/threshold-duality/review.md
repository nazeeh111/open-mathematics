# Verification of the finite threshold dual

## Which programs are compared

The reference is [Brustle, Perez-Salazar and Verdugo, arXiv:2406.17767v2](https://arxiv.org/abs/2406.17767v2), using the numbering in that version. In the [minimization problem, (8)–(12)](https://arxiv.org/pdf/2406.17767v2#page=6) reverse chronological time, $i=n-t+1$. The two continuations then have indices $(i-1,j-1)$ and $(i-1,j)$. Nonnegative boundary coordinates may be set to zero. In the [maximization problem, (21)–(25)](https://arxiv.org/pdf/2406.17767v2#page=11) the masses and first moments of the threshold densities give exactly the two outgoing flows. The weighting function is the density of the pooled top ranks, $n\Pr(\mathrm{Bin}(n-1,u)<k)$.

[Section 6](https://arxiv.org/pdf/2406.17767v2#page=28) distinguishes the maximization in densities from a larger dual with a multiplier for monotonicity. The paper proves the equality for the density program itself. Its extension to the larger dual uses either absolute continuity and almost-everywhere inequalities, or continuity and the stated pointwise derivative inequality in the interior. Endpoint jumps would invalidate the integration argument. There is no conclusion here about the nonlinear limiting system.

The interval allocation uses the shadow of a single atom in [Beiglböck and Juillet](https://doi.org/10.1214/14-AOP966). The proof gives the finite removal argument in full. The beta-label assertion has an earlier proof in [the finite reduction](../finite-reduction/transfer.pdf). Separation here gives the exact dual value, disjoint allocation and simultaneous coverage equalities as well.

## Internal checks

Two independent readings of a fixed manuscript tested compactness, both signs in separation, Bellman replacement, density normalization, support at the final boundary, interval counting and the one-rejection recurrence.

* A positive intercept at zero cannot simply be dropped. The approximation on page 6 puts that amount in a triangular term on a shrinking initial interval. Its integral is the intercept. The integrated quantile stays below the separator and converges except possibly at zero, a beta-null point.
* The allocation on the forced region may change the weights of individual successors. The argument preserves the total weight of each future row in that region. The only incoming weight from outside the region is rejection at the adjacent constrained state.
* The recurrence now explicitly uses positive real roots. For $k=1$ it gives the cutoff $2-\sqrt2$ and ratio $(2+\sqrt2)/4$. The final count in the interval proof includes the endpoints from all previous removals.

## Check against the original infimum

The [rational check](audit/three.py) verifies the two polynomial signs at distance $10^{-27}$, including the positive branch conditions. It also verifies the interval independently of the polynomial. With first acceptance probability $a$ and second cutoff $c$ after an acceptance, the exact coverage is

$$
\min(a,q)+a\min(c,q)+(2-a-ac)q .
$$

Each of its three lines dominates the lower endpoint times a tangent of $3q-q^3$. This gives the lower bound simultaneously for every law. On the upper side an ordinary four-atom distribution of mean one is used. The script computes the optimal online reward recursively and enumerates every word for the prophet reward at horizons three and four. It uses rational arithmetic throughout. The [Lean proofs](../monotonicity/lean/Prophet58/ThreeUpper.lean) verify the strict bounds separately using measures, capped counts and the Bellman recurrence.

## Publication record

Three pdfLaTeX passes from a clean extraction of the [source package](arxiv.tar.gz) with shell escape disabled produced the [11-page PDF](duality.pdf) with no final warnings or box diagnostics. Every rendered page was inspected, including the final revision of the recurrence. The source includes its references.

Nazeeh Abdul-Hadi selected the original question, specified the known-law model, directed the work on calibrated duality and required independent checks against the two infima. OpenAI Codex developed the arguments, drafted the manuscript, wrote the code and conducted internal readings in separate contexts. No external peer review or absolute priority is claimed.
