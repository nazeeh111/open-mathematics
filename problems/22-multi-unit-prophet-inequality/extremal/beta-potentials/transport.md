# Prophet-preserving beta transport between adjacent horizons

Fix \(n>k\ge1\), put \(m=n-k\), and write \(F_{a,b}\) for the CDF of \(\operatorname{Beta}(a,b)\). A compact law with escaped mean \(c\) and nonnegative upper quantile \(f\) has concave potential
\[
H(p)=c+\int_0^p f(u)\,du .
\]
Its oracle reward is \(n\mathbb E H(U)\) for \(U\sim\operatorname{Beta}(k,m)\). This follows from the uniform order-statistic density, or by differentiating the capped binomial layer count. Define
\[
T(p)=F_{k,m}^{-1}(F_{k,m+1}(p)),\qquad
\widehat H(p)=\frac{n}{n+1}H(T(p)).
\]
Then \((n+1)\mathbb E\widehat H(\widehat U)=n\mathbb E H(U)\) for \(\widehat U\sim\operatorname{Beta}(k,m+1)\). The map preserves the prophet value, and the next section proves that it produces another nonnegative concave potential. At one selection, the online value decreases strictly for every law with a nonzero body. At two selections, an exact compact law gives a strict online increase.

## Concavity of the beta transport

For \(k=1\), the map is \(T(x)=1-(1-x)^{(m+1)/m}\). For \(k>1\), write \(D(x)=F_{k,m+1}(x)-F_{k,m}(\ell(x))\) on an increasing line \(\ell(x)=a x+d\). Its sign tests whether \(T(x)\ge\ell(x)\). Also \(T(x)\ge x\), since the ratio of the \(\operatorname{Beta}(k,m+1)\) and \(\operatorname{Beta}(k,m)\) densities is a decreasing multiple of \(1-x\). The density difference therefore changes sign from nonnegative to nonpositive at most once, and its integral from zero to one is zero.

First take a line \(\ell(x)=a x\), \(a>1\), and \(x_0=1/a\). On \(0<x<x_0\), the sign of \(D'\) is the sign of \(R-1\), where \(R=f_{k,m+1}(x)/(a f_{k,m}(\ell(x)))\) and \(f_{a,b}\) denotes the beta density. The logarithmic derivative of \(R\) is
\[
\frac{m-1}{x_0-x}-\frac{m}{1-x}
=\frac{(m-1)-m x_0+x}{(x_0-x)(1-x)}.
\]
Thus \(R\) can first decrease and then increase, including the cases of monotonicity. The possible consecutive signs of \(D'\) are positive, negative, positive, with phases allowed to be absent. As \(D(0)=0\) and \(D(x_0)<0\), its nonnegative region on the interior can only be a prefix. For \(x\ge x_0\), the line is at least one. It follows that \(T(x)/x\) is nonincreasing.

Now take \(0<d<1\) and \(x_0=(1-d)/a\le1\). Put \(t=x/(x_0-x)\) and \(b=1-x_0\). The density quotient becomes
\[
 R(x)=C\left(\frac{t}{d+t}\right)^{k-1}\frac{(1+bt)^m}{1+t},
 \qquad C>0 .
\]
For lines through \((1,1)\) one has \(b=0\). Then \(R\) is unimodal in \(t\): its logarithmic derivative is \((k-1)d/[t(t+d)]-1/(1+t)\), whose numerator has exactly one positive root. The possible signs of \(D'\) are negative, positive, negative. Since \(D(0)<0\) and \(D(1)=0\), its nonnegative region is a suffix. Consequently \((1-T(x))/(1-x)\) is nonincreasing as well.

For general \(b\ge0\), the logarithmic derivative of \(R\) is
\[
 \frac{(k-1)d}{t(t+d)}+\frac{mb}{1+bt}-\frac{1}{1+t}.
\]
After multiplying by the positive denominator, its numerator is a polynomial of degree at most three with positive constant term and cubic coefficient \((m-1)b\ge0\). It has at most two positive roots by Descartes' rule if the cubic coefficient is positive, and by degree otherwise. Hence \(R-1\) has at most three distinct positive roots, by Rolle's theorem. Since \(R\) starts below one, the possible successive signs of \(D'\) are negative, positive, negative, positive. The first decreasing phase and the last increasing phase cannot be positive because \(D(0)<0\) and \(D(x_0)\le0\). The middle two phases form a single hump. Thus the nonnegative region of \(D\) is connected, including the case of a tangency.

For the line through two interior points of \(T\), the monotonicity of \(T(x)/x\) gives \(d\ge0\). The monotonicity of \((1-T(x))/(1-x)\) puts the line's intersection with height one at \(x_0\le1\). The sign arguments show that the secant lies below \(T\) between its two contact points. By continuity the same holds for secants with an endpoint at zero or one. This proves concavity. In particular \(H\circ T\) is concave and nondecreasing, and its almost-everywhere derivative defines the transported upper quantile.

## One selection

For \(k=1\) the argument works for any horizons \(N>n\ge2\). Use \(T(p)=1-(1-p)^{(N-1)/(n-1)}\) and \(\widehat H=(n/N)H\circ T\), which preserve the prophet by the same beta change of variables.

A one-slot policy is specified by thresholds along its no-selection path. At threshold \(p_i\) it accepts with probability \(p_i\) and contributes expected reward \(H(p_i)\) conditional on reaching that stage, including the escaped bonus. These policies attain the Bellman optimum. Let \(p_1,\ldots,p_N\) be optimal for \(\widehat H\), and put \(q_i=T(p_i)\) and \(t_i=1-q_i\). Then \(1-p_i=t_i^{(n-1)/(N-1)}\).

To build a short policy, retain a uniform \(n\)-element subset of the thresholds and run the retained \(q_i\)'s in order. Conditional on retaining index \(i\), each earlier factor \(t_j\) appears in a fraction \((n-1)/(N-1)\) of the preceding survival products. AM--GM bounds their arithmetic mean from below by \(\prod_{j<i}t_j^{(n-1)/(N-1)}\), including zero factors. Multiplying by the retention probability and summing yields
\[
 V_n(H)\ge \frac nN
 \sum_{i=1}^N H(q_i)\prod_{j<i}t_j^{(n-1)/(N-1)}
 =V_N(\widehat H).
\]

For strictness when the body is nonzero, choose \(p_N=1\). Every earlier threshold is less than one. The continuation \(d\) there is positive, while \(\widehat H(1)-\widehat H(p)=o(1-p)\) because the old quantile is bounded near rank one and \((1-T(p))/(1-p)\to0\). Thus \(\widehat H(p)+(1-p)d\) is larger for \(p<1\) sufficiently close to one than at \(p=1\). All the preceding survival factors are therefore positive. If they differ, the final term has different products of \(n-1\) factors, so its AM--GM is strict. If they all equal \(t\in(0,1)\), the second term is strict since its preceding factor is retained with probability strictly between zero and one, and \(H(q_2)>0\). If they are all one, the long policy takes only its final body draw, for reward \(nc+(n/N)\mathbb EY\). The analogous short policy gets \(nc+\mathbb EY\).

The ratio therefore improves strictly for every nonzero body. A compact short optimum has a nonzero body, so this also proves strict decrease of the optimized single-selection ratios. Horizon one starts at ratio one, and the two-draw optimum is strictly smaller.

## An exact two-selection obstruction

Take \(n=3,k=2\) and the compact potential \(H(p)=3/4+\min(p,1/4)\). The body has mass \(1/4\) at one and the other mass at zero. The escaped mean is \(3/4\). Its exact online reward is \(47/16\), by the Bellman update with call \(3/4+(1/4)(1-d)_+\).

Here \(T(p)=p\sqrt{3-2p}\). Let \(p_0=97/625\), so \(\sqrt{3-2p_0}=41/25\) and \(T(p_0)=3977/15625>1/4\). In the long problem \(\widehat H(0)=9/16\) and \(\widehat H(p_0)=\widehat H(1)=3/4\). Apply the following thresholds, indexed by remaining draws \(t\) and available slots. They are a feasible policy.

| \(t\) | One slot | Two slots |
| ---: | ---: | ---: |
| 1 | \(1\) | \(1\) |
| 2 | \(p_0\) | \(1\) |
| 3 | \(0\) | \(p_0\) |
| 4 | \(0\) | \(p_0\) |

For threshold \(p\), the policy update is \(\widehat H(p)+(1-p)V_{t-1,j}+pV_{t-1,j-1}\), with zero value on the exhausted and no-draw boundaries. Evaluating the table gives online reward
\[
 \frac{11474895201}{3906250000}
 =\frac{47}{16}+\frac{142913}{1953125000}.
\]
The optimal long reward is at least this value, and the two prophet rewards agree exactly.

There is also an ordinary three-point example with explicit rational parameters. Put
\[
 p_*=\frac{1119}{800000000},\qquad
 \varepsilon=T(p_*)=\frac{38763279}{16000000000000}.
\]
Indeed, \(\sqrt{3-2p_*}=34641/20000\). Give the old law mass \(\varepsilon\) at \(3/(4\varepsilon)\), mass \(1/4\) at one, and the remaining mass at zero. Its potential is
\[
 H_\varepsilon(p)=\frac{3}{4\varepsilon}\min(p,\varepsilon)
       +\min((p-\varepsilon)_+,1/4)\le H(p).
\]
The old online reward is therefore at most \(47/16\). After beta transport, replace the zeros in the same long threshold table by \(p_*\). The three threshold values in the potential are unchanged from the compact table: \(H_\varepsilon(T(p_*))=3/4\), and \(H_\varepsilon(T(p_0))=H_\varepsilon(1)=1\) since \(T(p_0)\ge1/4+\varepsilon\). The long table now gives \(3671966088869763/1250000000000000>47/16\). The two ordinary prophet rewards still agree exactly.

The counterexample is to monotonicity of this prescribed transport for all individual laws. The old law is not the short extremizer, so the example leaves the optimizer-specific transfer and the general adjacent comparison open.

## The unique three-draw optimizer

At the unique mean-one compact optimizer for two choices among three draws, the same transport **lowers** the optimal online reward by more than \(0.03\). The [one-rejection transfer verifier](../../one-rejection/transfer/verify.py) encloses the optimizer's layer probabilities \(p,q\) and widths \(a,1-a\) using the exact one-rejection decision recurrence. Its short online value is \(3-pa\). For the long problem, [optimizer-transport.py](optimizer-transport.py) divides the threshold interval into 256 equal cells. It bounds \(\widehat H\) on each cell by its value at the right endpoint, using an upward rational square-root enclosure and the optimizer's layer and width enclosures. In the Bellman update the remaining term is an affine combination of the two previous upper values, so its maximum on the cell is the larger of its endpoint values. Four rounds give an upper bound below \(2.46\), while the short online value exceeds \(2.491\). The prophet values are equal. This establishes the optimizer-specific comparison at this pair.

Run the exact optimizer check and the rational ordinary-law counterexample from this directory with

    python3 optimizer-transport.py
