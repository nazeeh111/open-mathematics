# Can a one-dimensional walk predict the widest uncut piece of a polymer?

Draw a critical honeycomb path across a strip from a fixed bottom port to the free upper edge. Put a cut at every level crossed just once. Include the endpoints. An uncut piece is the part between consecutive cuts and its height is the difference of those levels. The longest such height is $L$.

We know the crossing masses at all heights through 128, the law of two successful probes and the probability of two independent heights sharing a piece. We have also measured common marks in the middle half for several copies. **We have not computed the distribution of the largest gap for these tests.** This is a prospective test of a different statistic derived from known masses. The existing finite data inspired the question. No polymer input is used to make these predictions.

[Read the preceding multi-path protocol](replicas-protocol.md) · [Port conventions](strip-protocol.md)

## One walk, two predictions

Use the ordinary symmetric walk on the integers. Its probability of returning at time $2n$ is $q_n=\binom{2n}n/4^n$. Use $w_n=\sqrt{q_n}$ for a single polymer. For **two independent polymers**, cut only at levels crossed just once by both, and use $w_n=q_n$. Each sequence has $w_0=1$. It determines first-return weights $f_n$ by the recursion

$$
w_n=\sum_{j=1}^n f_j w_{n-j}.
$$

These weights are nonnegative because $w_j/w_{j-1}$ is increasing. Give a list of positive gaps of sum $N$ probability proportional to the product of the first-return weights. This model uses a one-dimensional random walk alone. For two paths it is exactly the set of zero times of a random walk bridge in units of two steps. For one path it is the proposed square root under intersection of two independent sets.

## Prospective comparisons

Use heights 16, 32, 64 and 128. Record the entire distribution of $L$ and the following comparisons at each size. The primary statistic at 128 for the single polymer is the **Kolmogorov distance**, the largest difference in the probabilities of $L\le m$ over all integer $0\le m\le128$. The target is below 0.10. For the two-copy test the target is also below 0.10. In each test use an absolute tolerance of 0.06 on the probability that $L>N/2$. The strict inequality matters.

One final no-fit prediction uses only the continuum half-power law. For two polymers the chance that $L>N/2$ should approach $\sqrt2-1$. Score that value directly with absolute tolerance 0.06 at 128. Keep misses and unresolved intervals. No finite threshold is implied by the limit.

Compute the predictions before the measured largest gaps. The reference polymer calculation uses $B_n$ and $B_n^2$ in place of $w_n$, keeping the rest of the procedure the same. Check at $m=N/2$ by counting long pieces with arbitrary prefixes and suffixes, since at most one piece is that long. Use interval bounds throughout. The two statistics within each case are correlated.
