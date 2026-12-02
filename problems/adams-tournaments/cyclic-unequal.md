# A sufficient condition for three unequal cyclic blocks

Take three nonempty tournaments A,B,C and direct the cross-arcs A → B → C → A. Let aₖ, bₖ, cₖ count ordered k-tuples of disjoint nonempty directed paths in the respective blocks. Set each zeroth entry to one and extend by zero past the size of its block. All entries through that size are positive by using distinct singleton paths. Write Wₖ=aₖ bₖ cₖ and L for the sum of Wₖ over k≥1.

The sum of reversal changes over all edges from B to C equals

$$\sum_{k\ge1}a_{k-1}b_kc_k - L - |B||C|.$$

Indeed a path from B to C, with endpoints free, has k runs in B and C and k−1 in A. Remove the direct edges from this count to get all gains. Return paths have k runs in each block and contribute all losses. This is the same distinguished-edge correspondence as in [the three-copy argument](apex_cayley.md).

**Sufficient condition.** If each of the three tuple-count sequences is log-concave, at least one cross-edge reversal decreases the total. Log-concavity here means aₖ² ≥ aₖ₋₁aₖ₊₁ and the same inequalities for b and c. These are hypotheses on the blocks.

**Proof.** First extend each positive sequence beyond its original last positive index by multiplying by ε at each further step. Choose ε positive, below one and below each last ratio of successive entries. Each extended sequence is still log-concave. In this paragraph the symbols refer to the extended sequences. Give k≥1 probability Wₖ/L and put rₐ(k)=aₖ₋₁/aₖ, with identical definitions for the other two sequences. All three ratios are nonnegative and nondecreasing in k. Hence

$$\mathbb E r_a\,\mathbb E r_b\,\mathbb E r_c
 \;\le\;\mathbb E(r_a r_b r_c)=1+1/L.$$

For the inequality, two nondecreasing functions have nonnegative covariance, by taking an independent copy of their argument and averaging the product of their differences. Apply this twice, since the product of two nonnegative nondecreasing functions is also nondecreasing. For the equality the numerator telescopes by shifting W back one index.

As ε decreases to zero the three mean ratios converge to the original finite sums, for example Σ aₖ₋₁ bₖ cₖ / L. This follows termwise up to one past the largest block, with a geometric tail of ratio ε³ thereafter. Thus the product bound survives even when the three original supports differ. If all cross-edge sums were nonnegative then the three factors would respectively be at least 1+|B||C|/L, 1+|C||A|/L and 1+|A||B|/L. Their product exceeds 1+1/L, a contradiction.

No general log-concavity assumption is needed if a single block, say A, satisfies the pointwise inequalities

$$a_{k-1} b_k c_k \;\le\; W_{k-1}^{1/3} W_k^{2/3}\qquad(k\ge1).$$

Weighted arithmetic-geometric mean gives an upper bound of (Wₖ₋₁+2Wₖ)/3 termwise. Summation bounds the total reversal change from B to C by 1/3−|B||C|. This includes three identical blocks, where the pointwise comparison is equality. Neither criterion restricts the orientation of individual edges inside the blocks beyond the stated numerical conditions.
