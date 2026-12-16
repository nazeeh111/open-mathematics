# Independent check of the mixed-depth claim

The [ICML 2026 proceedings](https://proceedings.mlr.press/v306/soltani-moakhar26a.html) link to the [published PDF](https://raw.githubusercontent.com/mlresearch/v306/main/assets/soltani-moakhar26a/soltani-moakhar26a.pdf). The copy fetched on 14 December 2026 has SHA-256 `93d1ce104146dce3f1f660fcd7a97813074f6d5a35f9902b100ed505eb4d3864`. This agrees with the earlier audit. The original mathematical argument is in [Appendix A](../barrier/uniform-learning.pdf). The [new rational calculation](code/mixed_depth.py) independently checks the strict comparisons using alternating binomial sums.

## Which hypotheses apply

* Theorem 1.1 on page 2 quantifies over a decision tree computing the target. Its two depths are measured on that same tree. The displayed statement does not ask for simultaneous minimization of size, maximum depth and mean depth. The example even has optimal maximum depth.
* The uniform cube is a product distribution. Influence on page 2 resamples one bit. A resampling disagreement on a free uniform bit is half the corresponding flip disagreement.
* Page 4 measures size in leaves and completes each leaf by its majority sign. Algorithm 1 splits the leaf maximizing its probability times the largest local influence, using a maximizing coordinate there. Every tie resolution is covered. Theorem 5.1 on page 6 includes this exact execution among the executions allowed by its quarter-score rule.
* The argument for Lemma 4.5 on page 6 bounds the mean depth of each restriction by the original mean depth. A conditional expectation on a rare branch can be much larger. The same issue affects the last step of Lemma 4.4. There is also a factor of two in the one-bit normalization, which is immaterial to the violation below.

## Reconstruction

Use $h=2^{18}$, $w=21$, $u=2^{-w}=1/(8h)$, $p=2^{-23}$ and $\varepsilon=p/4096$. A conjunction of 23 fresh bits selects the inner function. The other branch returns a constant chosen to disagree with the inner function with probability at least one half. The inner function returns the parity of the first active layer, or a fallback if none is active. There are $h$ layers with $h$ fresh parity bits each. A gate is an OR of four width-$w$ conjunctions. The fallback is the OR of $8h$ width-$w$ conjunctions. All variables are disjoint.

The comparator reads the guards first and scans the conjunctions in order. A width-$w$ conjunction costs $2(1-u)$ queries on average. The comparator therefore has

$$
\Delta \le 2(1-p)+p(24h(1-u)+h)<2.782,\qquad D=23+12hw=66{,}060{,}311.
$$

Setting every parity input to zero leaves a Boolean polynomial with a nonzero term containing all $D$ remaining variables. The fallback contributes its full term, multiplied by all the guard variables and all gate failures. Path indicators show that depth cannot be smaller.

Guard influences dominate until the 23rd split. Just afterwards the restriction requires all selected parity bits on every input with some active gate, giving conditional mean depth at least $h(1-(1-u)^{4h})>103{,}145$. At this iteration there are 24 leaves, only one of them live. The arithmetic check gives the following outward bounds.

| Quantity | Bound |
| --- | ---: |
| Best resampling score | at most $1.137\cdot10^{-13}$ |
| Lemma 4.4 lower estimate | at least $8.720\cdot10^{-13}$ |
| Lemma 4.5 lower estimate | at least $1.394\cdot10^{-12}$ |

The majority error exceeds $\varepsilon$ and the cost exceeds $\varepsilon D$, so the score estimates are being tested in their intended regimes.

For the size claim condition on guard success and all gates failing. Consider the first bit queried in an unfinished layer's gate. With $a=1-u$, the ratio of its flip influence to that of a fresh parity bit in the layer is $a^3/(1+a+a^2+a^3)<1/4$. A first fallback test is also below one quarter of a remaining parity score, since $8u a^{8h-1}<1-a^4$. The conditioning here selects paths for analysis. The scores are still evaluated on the actual prefix subcubes.

Both fallback answers have probability at least $1/4$ and the probability that all gates fail is at least $1/2$. Thus on at least $3/4$ of the conditioned mass an accurate tree must test the fallback. It must first read all $h^2$ parity bits. Those bits are independent of the conditioning, so each such path has mass at most $2^{-h^2}$. The base-two logarithm of the required number of leaves exceeds $68{,}719{,}476{,}735$. Even four times the base-two logarithm of the bound in Theorem 1.1 is less than $30{,}916{,}225{,}548$.

The earlier appendix separately treats both phase estimates and the joint error and size guarantee for the specified sampled implementations at a different tolerance. Page 7, equation (1), uses the full sample denominator while Algorithm 2 on page 12 passes a routed share. The earlier argument allows the two specified denominators and fresh unconditional batches with misses discarded. A quota of observations drawn conditionally on each leaf falls outside those conventions.

This refutes the stated greedy size guarantee. The general computational lower bound uses a separate SAT reduction. Run `python3 -B code/mixed_depth.py` from this directory to check the numerical gaps. The program works with fractions and bounds the enormous powers without allocating any such tree.
