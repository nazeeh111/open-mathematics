# Balan–Wang at the minimum measurement count

**Status on 1 January 2027 · Open.** The strongest unrestricted estimate in this investigation is polynomial. No construction here has a rigorously subexponential score in unbounded dimension. The [original question](https://randomstrasse101.math.ethz.ch/posts/StablePhaseRetrieval/) and [current evidence](status.md) distinguish the deterministic and random problems.

## The step worth reopening

Use $2m-1$ real sensor rows with maximum length one. Let $p_B$ be the absolute determinant of a square block. Set $\kappa$ equal to the largest ratio of two volumes differing in one row. For full spark, Cramer's rule gives $\kappa\le 1/\omega$. Conversely, change coordinates to $Q=A(A^\top A)^{-1/2}$. For every $B$,

$$
\|Q_B^{-1}\|^2=1+\|Q_{B^c}Q_B^{-1}\|^2\le1+m(m-1)\kappa^2 .
$$

The norm here is the operator norm. Each entry in the last matrix is a signed ratio. The longest row of $Q$ is at most one, so restoring the normalization can only help. **The exact obstacle is a uniform linear lower bound on $\log\kappa$** for all sufficiently large dimensions.

The [swap theorem](opposite.pdf) allows one sensor to be specified in advance. Exchange it with a sensor unique to the other block, using two blocks with $\lceil(m-1)/2\rceil$ rows in common. Maximize the factor by which the product of volumes increases, calling it $W$. If $\kappa_*$ is the infimum of $\kappa$ over positive gains, then $\sqrt W\le\kappa_*\le W^2$. Thus either of the following would justify reopening the search.

* A proof that $\log W\ge cm$ uniformly for some $c>0$, or a mechanism that forces a comparable one-row ratio after only a bounded number of exchanges.
* A construction along infinitely many increasing dimensions with $\log W=o(m)$, verified over **all** the allowed swaps. The scaling and coordinate change above would then give a counterexample.

A vanishing volume can be spread among many singular values. A path between two blocks can take $m-1$ exchanges. Even an exponential difference in their volumes can therefore yield only a constant factor per step. The [integer theorem](integral.pdf) controls absolute height after division by a common divisor. It cannot reverse the inequality $\kappa\le D$ for that height $D$. The [Gaussian law](https://arxiv.org/abs/2609.28198) and its [universality extension](https://arxiv.org/abs/2611.06736) leave the best deterministic design unrestricted.

## Final attempt using signs of determinants

A different sufficient condition would bound the volume occupied by one complete pattern of determinant signs. Let $p_d$ be the largest fraction of the cube $[-1,1]^{d\times d}$ on which **every** nonempty square minor has a prescribed strict sign. Then

$$
\Omega_{d+1}\le 4d\sqrt{d+1}\ p_d^{1/d^2}.
$$

Indeed, put $m=d+1$ and take an $m$-row block $B$ of largest volume. In $A_{B^c}A_B^{-1}$ all entries have absolute value at most one. Keep any $d$ columns, giving $X$. Every square submatrix of $X$ has least singular value at least $\omega(A)/\sqrt m$. To see this, extend a unit vector on the chosen columns by zeros to $y$. Replace the corresponding rows of $B$ by the selected exterior rows and test $A_B^{-1}y$. Its length is at least $1/\sqrt m$, and the retained rows read zero. Now perturb every entry of $X/2$ by less than $\omega(A)/(4d\sqrt m)$. Each submatrix changes in operator norm by at most $d$ times this radius, so no determinant changes sign. The resulting open box lies in the cube and gives the bound.

It would suffice to show $-\log p_d\ge c d^3$. This is a **sufficient condition only**. A large region of one sign pattern could be very thin.

### Why tests of low order cannot get there

If just entries and two-by-two minors are used, the negative logarithm of the largest fraction is of order $d^2\log d$. For the upper bound on the fraction, choose independent uniform entries. Conditional on the entry signs, two rows give $d$ independent identically distributed ratios of absolute values. The signs of their two-by-two minors, together with the entry signs, prescribe an order within each of the two classes of equal ratio sign. Thus at most $2^d$ of the $d!$ orders can occur. Pair the rows disjointly for independent constraints. For the reverse bound, take entries $(1+ij/d^2)/3$ for $1\le i,j\le d$. Each two-by-two determinant in increasing order is at least $1/(9d^2)$. Changing each entry by less than $1/(100d^2)$ preserves all signs.

More generally, prescribe any $N$ minors. For any one of order $k$, a least singular value at most $t$ forces some row to lie within $\sqrt{k}t$ of the span of the others. Use a largest coordinate of a unit left singular vector. Conditional on those other rows, a unit normal has a coordinate of size at least $1/\sqrt k$. Conditioning on the rest of the remaining row bounds the probability of this distance by $kt$. Taking the union over rows gives $k^2t$. With $t=1/(2Nd^2)$, some matrix therefore has every tested least singular value greater than $t$. Halve it and perturb entries by less than $t/(4d)$ as above. One sign pattern occupies at least $(8Nd^3)^{-d^2}$ of the cube.

Consequently every predetermined list of $\exp(o(d))$ minors falls short of the cubic estimate. This includes all minors of order at most $k=o(d)$, by $\binom{d}{j}\le(ed/j)^j$. What is missing is a bound that exploits simultaneous signs at orders proportional to $d$. This obstruction concerns this volume argument. It places no such limit on an adaptive proof.

## What can be reused

[Certified gain search](opposite/) · [Rounding and reconstruction](quantized/) · [Integer constructions](integral/) · [Verification](verification.md) · [Full technical record](guide.md)
