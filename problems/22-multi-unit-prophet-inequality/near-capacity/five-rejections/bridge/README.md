# Fifth adjacent comparison at large capacity

For every integer $k\ge1700$,
$$
\operatorname{val}(k,k+5)<\operatorname{val}(k,k+4).
$$
Run `python3 verify.py` here to check the exact arithmetic at the cutoff. The shorter regret bound decreases with $k$, and the longer hard-law regret bound increases.

## Four-selection savings at a finite horizon

Let $\beta_{k,4}$ be the worst additive online regret for four selections among $k$ iid draws in $[0,1]$. The [Poisson policy](../four-savings/README.md) bounds the corresponding Poisson regret by $0.286$. Its optimal online reward at intensity $k$ is at most the optimal finite reward at horizon $k$. To see this, reveal the Poisson count and average the finite online value, which is concave in the horizon.

We bound the change in the prophet benchmark using equal-mean Bernoulli smoothing. Fix a layer probability $q$ and $\lambda=kq$. For each integer $t\ge k$ start with $t$ probabilities equal to $\lambda/t$ and one zero. Vary the probabilities along the line
$$
p_s=\frac{\lambda}{t}\left(1-\frac{s}{t+1}\right)
\quad\text{on the first }t\text{ coordinates},
\qquad
\frac{s\lambda}{t+1}\quad\text{on the last},\quad 0\le s\le1 .
$$
If the count cap is $r=4$, the derivative of the expected capped count is
$$
-\frac{\lambda^2(1-s)}{t(t+1)}
  \Pr\!\bigl(\operatorname{Bin}(t-1,p_s)=r-1\bigr).
$$
Indeed the derivative with respect to one probability is the chance that the other coordinates contain fewer than $r$ hits. The difference between derivatives for a first coordinate and the last then reduces to the probability of exactly $r-1$ hits among their common $t-1$ coordinates, multiplied by the difference of the two excluded probabilities.

Since $p_s\in[\lambda/(t+1),\lambda/t]$, the loss of one smoothing step is at most
$$
\frac{\lambda^{r+1}e^{-\lambda(t-r)/(t+1)}}{2t(t+1)(r-1)!}.
$$
Bound the numerator by maximizing over $\lambda\ge0$, using $\max_{u\ge0}u^j e^{-u}=(j/e)^j$. At $r=4$ and $k\ge1700$ the resulting constant multiplying $1/[t(t+1)]$ is less than $2$, checked using $e>27/10$. The steps telescope to the Poisson limit, and $\sum_{t\ge k}1/[t(t+1)]=1/k$. Integrating over reward heights gives
$$
\beta_{k,4}<0.286+2/k .
$$

## The shorter original-reward regret

At horizon $k+4$, normalize $\mathbb EX=1$ and maximize four selections of the savings $Y=(1-X)_+$ on the first $k$ draws. Reject the original observation only for a positive saving selected by the policy. Complete the four rejections while ignoring values on the four reserved draws. Each reserved rejection has conditional expected cost one. The offline rejection cost is at least four minus its expected top-four savings among all $k+4$ draws.

At any layer, restoring one draw to a sample of $i$ adds $q\Pr(\operatorname{Bin}(i,q)\le3)$ to the expected capped prophet count. With $u=(i-3)q$, it is at most
$$
\frac{u e^{-u}}{i-3}\sum_{j=0}^3
      \left(\frac{i}{i-3}\right)^j\frac{u^j}{j!}
\le \frac{5}{2(i-3)}
\qquad(i\ge1700).
$$
The verifier uses the same peak bounds. The four restored draws therefore increase the prophet savings by at most $10/(k-3)$. Since the original prophet reward is at least $k$, the smaller horizon has ratio at least $1-D_k/k$, where
$$
D_k=0.286+2/k+10/(k-3).
$$

## The longer hard law

At $N=k+5$, use the complement $X=1-Y$ of the [five-selection savings witness](../five-savings/README.md). Its expected total $Y$ equals $W=6165401/10^6>5$. The original prophet reward is at most $N-W<k$, and the original additive regret equals the five-selection savings gap. The hard-law bounds give that gap greater than $0.3114-5W/N$. At $k=1700$ this exceeds $D_k$, and the separation increases thereafter. Thus the ratio at the longer horizon is strictly below the lower bound at the shorter horizon.
