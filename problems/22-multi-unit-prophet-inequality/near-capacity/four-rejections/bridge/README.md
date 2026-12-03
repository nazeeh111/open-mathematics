# The fourth adjacent comparison for every \(k\ge1000\)

The bounds below give
\[
 \operatorname{val}(k,k+4)<\operatorname{val}(k,k+3)
 \qquad(k\ge1000).
\]
The replay checks the inequality at the cutoff, where the short upper bound on regret is largest and the long lower bound is smallest.

## From Poisson to finite three-selection savings

Let \(\beta_{k,3}\) be the worst additive regret for three selections among \(k\) iid draws in \([0,1]\). The [Poisson policy](../three-savings/README.md) bounds the corresponding regret by \(0.239\), and its online optimum is at most the finite horizon-\(k\) online optimum when the Poisson intensity is \(k\). This follows by revealing the Poisson count and using the concavity of the finite online value in the horizon.

At a layer with probability \(q\), put \(u=kq\) and \(f=(1-q)^k\). If \(u\le13<k\), the finite capped-count deficit below three is
\[
 f\left(3+\frac{2u}{1-q}
          +\frac{(1-1/k)u^2}{2(1-q)^2}\right)
 \ge f\left(P(u)-\frac{u^2}{2k}\right),
 \qquad P(u)=3+2u+u^2/2.
\]
The Poisson deficit is \(e^{-u}P(u)\). Because
\[
 0\le -k\log(1-q)-u\le\frac{u^2}{2(k-u)},
\]
the difference between the finite and Poisson prophet counts is at most
\[
 e^{-u}\left(\frac{P(u)u^2}{2(k-u)}+\frac{u^2}{2k}\right)
 \le\frac4{k-13}.
\]
The last bound uses \(\max_{u\ge0}u^j e^{-u}=(j/e)^j\) and \(e\ge8/3\). If \(u>13\), the difference is at most the Poisson deficit at 13, below \(0.0003\). Integrate over the unit reward-height range to obtain
\[
 \beta_{k,3}<0.239+\max\{4/(k-13),0.0003\}.
\]

## Original reward at the shorter horizon

For \(k+3\) draws, normalize \(\mathbb EX=1\). Run a three-selection policy on \(Y=(1-X)_+\) during the first \(k\) draws, rejecting the original draw only when its selected saving is positive. Complete the required three rejections among the three reserved draws. Each reserved rejection has conditional expected cost one. The offline rejection cost is at least three minus the expected top-three savings from all \(k+3\) draws.

At any layer the increase in the top-three savings count from \(i\) to \(i+1\) draws is \(q\Pr(\operatorname{Bin}(i,q)\le2)\). Writing \(u=(i-2)q\) bounds this by
\[
 \frac{u e^{-u}}{i-2}\left(1+u+\frac{i-1}{i-2}\frac{u^2}{2}\right)
 \le\frac2{i-2}\qquad(i\ge1000).
\]
The same peak bounds verify the last inequality. Summing the three increments gives the shorter additive regret upper bound
\[
 D_k=0.239+\max\{4/(k-13),0.0003\}
                 +\sum_{i=k}^{k+2}\frac2{i-2}.
\]
The original prophet reward is at least \(k\), since it can take the first \(k\) draws. Hence the short worst-case ratio is at least \(1-D_k/k\).

## Original reward at the longer horizon

For \(N=k+4\), use \(X=1-Y\) for the [four-selection hard law](../four-savings/README.md). Its expected total \(Y\) sum is \(W=253139/50000>4\). The original prophet reward is at most \(N-W<k\). The complement converts its reward regret exactly to the additive four-selection savings gap. The hard-law common-refinement bound gives a gap above \(0.2708-4W/N\) at every such \(N\).

At \(k=1000\), the replay verifies \(D_k<0.2708-4W/(k+4)\). The left side decreases with \(k\) and the right side increases. Thus the original relative regret on this long law exceeds \(D_k/k\), proving the strict comparison throughout the stated range.

Run the rational replay from this directory with

    python3 verify.py
