# From two forced rejections to three

For every integer $k\ge1$,
$$\mathrm{val}(k,k+3)<\mathrm{val}(k,k+2).$$
Both sides optimize over the original unbounded class of known iid nonnegative laws of finite positive mean.

For $k\ge10000$, normalize $\mathbb E X=1$ and use $Y=(1-X)^+$. An online policy uses its first $k$ draws to select up to two positive savings $Y$, rejecting the corresponding $X$ values. It makes any outstanding rejections among the two reserved final draws, ignoring their values and incurring conditional expected cost one per rejection. The prophet's rejected cost is at least two minus the two largest savings. Uniformly omitting two of the $k+2$ observations removes expected top-two savings at most $4/(k+2)$. The prophet reward is at least $k$. Thus the worst relative regret at the short horizon is at most
$$\frac{b_{k,2}+4/(k+2)}k.$$
The [eight-phase coverage proof](two-savings/README.md) gives $b_{k,2}\le0.188+5/(k-9)$. Hence the last display is less than $0.19/k$ for $k\ge10000$.

At the longer horizon use the [explicit law with three rejections](upper-instance/README.md), for which the relative regret exceeds $0.222/(k+3)$. This exceeds $0.19/k$ for $k\ge10000$, giving the strict comparison. This uses a universal bound on the short side and an upper bound on the optimal online ratio for a single law on the long side. The positive separation is a finite-horizon assertion with an explicit cutoff.

For $70\le k<10000$ the [moderate-capacity verifier](moderate/README.md) checks a direct eight-phase finite policy against the longer-horizon law with outward rounding. For $2\le k\le69$ the [small-capacity certificates](small/README.md) use two marginal rejection-time distributions to cover every short-horizon comparator. At $k=1$ the [single-selection theorem](../../single-unit.md) applies. Together the ranges prove the stated comparison for every capacity.

The bounded additive problem underlying this argument is developed in the [fixed-rejection limit](../fixed-rejections.md).
