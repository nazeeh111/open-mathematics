# A single normalized layer can lose under every adaptive deletion

Fix $k\ge2$, a hit probability $0<q<1$ and $N=k+R$, where $R\ge2$. For all sufficiently large $R$ there exists a long word flow whose **full coverage at this layer divided by its own prophet benchmark** strictly exceeds the corresponding short score of every projection obtained by deleting one rejection. The deletion may depend on the flow, the layer, random bits and the entire realized word. The conclusion holds for every path decomposition of the chosen long flow. In particular pointwise dominance of the whole normalized coverage curve is too strong a target even with adaptive deletion. The conjecture compares the minima of these curves after policy optimization.

Write $B_t=B_{t,k}(q)=\mathbb E\min(k,\operatorname{Bin}(t,q))$ and $h=1-q$. The canonical layer policy selects hits until all slots are used, and selects every item once the number of slots equals the number of draws left. Its selection probability is $q$ at every interior state. Coupling to IID hit indicators shows its expected number of selected hits is $B_t$. For any flow let $L$ be the expected position of its last selection. Each live visit contributes at most $q$ to the coverage per unit visiting mass, so coverage is at most $qL$. It equals $qL$ if every live cutoff is at least $q$, including the forced selections. The canonical flow thus has $L=B_t/q$.

Perturb the canonical flow only when the first $k-1$ decisions are selections. At the next decision, where the last slot is available and no rejection has occurred, raise the acceptance probability from $q$ to $q+\varepsilon/q^{k-1}$ for any $0<\varepsilon<q^{k-1}(1-q)$. Use the usual upper quantiles to implement this change. For $1\le b\le R$, the probability that the last selection precedes rejection $b$ increases by
$$
 \Delta_b=\varepsilon h^{b-1}.
$$
Indeed in a common-uniform coupling the two paths first differ with probability $\varepsilon$. The perturbed path then selects immediately, and the original path rejects. The original last selection occurs after at least $b$ rejections exactly when the next $b-1$ trials are also rejections. All races involving an earlier selection rank have their original canonical probabilities.

For a complete word the last selection position equals $k$ plus the number of rejections preceding that selection. Therefore the longer perturbed flow's full layer coverage is exactly
$$
 B_N -q\sum_{b=1}^R\Delta_b=B_N-\varepsilon(1-h^R).
$$
Now delete an arbitrary rejection and set $n=N-1$. For each $b<R$ the shortened $b$th rejection was originally the $b$th or $(b+1)$st rejection. The event that the last selection precedes it can only increase. The canonical probability of the retained race is identical at the two horizons, as the order of the $k$th hit and $b$th miss in an infinite IID Bernoulli stream determines the race at either horizon. Thus the shortened expected last selection position is at most $B_n/q-\sum_{b=1}^{R-1}\Delta_b$. Regardless of the projected flow's cutoffs its coverage is at most
$$
 B_n-\varepsilon(1-h^{R-1}).
$$

This upper bound is sharp. Deleting the last rejection preserves all races involving a retained rejection. Their probabilities coincide with those of the same perturbed canonical policy at the short horizon by the coupling above for the final selection and the canonical races for all earlier selections. The race matrix determines all the selection and rejection edge masses, hence the full layer coverage. The short perturbed canonical policy has all live cutoffs at least $q$, giving equality.

It follows that even the best projected normalized score drops strictly at this layer if and only if
$$
 \frac{B_N}{B_n}>\frac{1-h^R}{1-h^{R-1}}.
$$
The identity $B_N-B_n=q\Pr(\operatorname{Bin}(n,q)<k)$ turns this into
$$
 \Pr(\operatorname{Bin}(n,q)<k)(1-h^{R-1})>B_n h^{R-1}.
$$
Divide by $h^{R-1}$ and retain only the binomial mass at $k-1$. Since $n=k+R-1$, the resulting left-hand lower bound is $\binom n{k-1}q^{k-1}h(1-h^{R-1})$, which diverges for each fixed $k\ge2$ and $q$. The right side is at most $k$. This proves eventual failure of pointwise dominance.

For an exact finite instance take $k=2$, $R=8$, $q=1/2$, $\varepsilon=1/8$. Here $B_{10}=2036/1024$ and $B_9=1013/512$, with $1018/1013>255/254$. The original long coverage at this layer is $B_{10}-(1-2^{-8})/8$ and the optimal projected short coverage is $B_9-(1-2^{-7})/8$. This example places no lower bound on the minimum of the long normalized curve at other layers.

## Loss of order $1/N$ at every fixed positive scaled layer

Fix $k\ge2$ and $z>0$. For all large $N$, set $q=z/N$, $h=1-q$ and $d=\lfloor cN\rfloor$, with $c\in(0,1)$ specified below. Change the selection probability only at the state with $k-1$ selections and $d$ rejections already made. Since this is an interior state, its canonical visitation probability is
$$
 t_N=\binom{d+k-1}{k-1}q^{k-1}h^d
 \longrightarrow t_*=(cz)^{k-1}e^{-cz}/(k-1)!>0.
$$
Use excess selection probability $\varepsilon/t_N$ there, with fixed $\varepsilon=t_*/4$, which is feasible for every sufficiently large $N$. The same race argument gives $\Delta_b=0$ for $b\le d$ and $\Delta_b=\varepsilon h^{b-d-1}$ for $b>d$. The probability $t_N$ of reaching the perturbed state is also the same at the two horizons when both policies use hit probability $q=z/N$. Hence the long normalized coverage minus the best normalized coverage attainable by any deletion is exactly
$$
 \varepsilon q\frac{(1-h^{R-d-1})\Pr(\operatorname{Bin}(n,q)<k)-B_n h^{R-d-1}}{B_n B_N}.
$$
Put $J\sim\operatorname{Pois}(z)$, $H=\Pr(J<k)$ and $P=\mathbb E\min(k,J)>0$. Multiplication by $N$ sends the displayed loss to
$$
 \varepsilon z\frac{(1-e^{-(1-c)z})H-Pe^{-(1-c)z}}{P^2},
$$
by the binomial rare-event limit at both horizons. Choose $c>0$ sufficiently small that the numerator is positive. To justify the choice, at $c=0$ its sign is the sign of
$$
 (e^z-1)H-P
 =\sum_{j=1}^{k-1}\left(\frac{z^j}{j!}-\Pr(J\ge j)\right)>0.
$$
The identity follows by expanding $H$ and $P=\sum_{i=0}^{k-1}\Pr(J>i)$. Each summand is strictly positive because $\mathbb E\binom Jj=z^j/j!$ and $\binom Jj>1$ when $J>j\ge1$. Continuity in $c$ proves the claim. For instance $k=2$, $z=4$, $c=1/8$ gives $(e^{7/2}-1)H-P=5e^{-1/2}-2+e^{-4}>0$.

Thus adaptive deletion can lose order $1/N$ in a single layer even when that layer lies at a fixed interior location on the scale $Nq$. For comparison the [unrestricted adjacent values](../../thinning-variation/README.md) differ by $O_k(N^{-2})$. These rates concern different quantities.

## A class with guaranteed transfer of the worst-layer score

For an arbitrary long flow at horizon $N$, suppose its actual selection probability at every visited live state is at least $k/n$, where $n=N-1$. Then deleting the last rejection preserves or improves the flow's **minimum over all layers** of its full coverage divided by the prophet benchmark.

In fact at a generic horizon $t$ with every live cutoff at least $k/t$, the exact minimum, interpreted as an infimum, is $L/t$. For $0<u\le k/t$, full coverage is $uL$ and $B_{t,k}(u)\le tu$, with $B_{t,k}(u)/u\to t$ as $u\downarrow0$. For $u\ge k/t$ full coverage is nondecreasing and hence at least $kL/t$, while the benchmark is at most $k$. This accounts for every positive layer.

The long flow satisfies the cutoff hypothesis at threshold $k/N$. Deleting the last rejection preserves the short interior edge masses and cutoffs: at any state with fewer than $R-1$ past rejections the deletion cannot yet have occurred, and an outgoing rejection there cannot be the last one. All short live states with $R-1$ past rejections are forced. Therefore the short flow satisfies the hypothesis at threshold $k/n$. The last selection moves forward one position exactly on words whose final draw is selected. Consequently $L'=L-\Pr(\text{final draw selected})\ge (1-1/N)L$, since the last selection occurs at $N$ on that event. Dividing by $n$ proves the comparison.

In the fixed-$q$ construction above the hypothesis holds for all sufficiently large horizons. It also holds in the scaled construction for fixed $z>k$ and all sufficiently large horizons. In these examples the robust comparison succeeds even though the particular layer strictly loses under every deletion.
