# Finite certificates for the second interior diagonal

The rational verifier checks $\operatorname{val}(k,k+3)<\operatorname{val}(k,k+2)$ for every integer $2\le k\le69$, using the data in `marginals.jsonl`. The verifier checks that the certificate supplies every capacity in this range. The proof for capacity one is the [single-unit comparison](../../../single-unit.md).

## A compressed two-rejection certificate

Let $n=k+2$. Write a decision word by its two zero-based rejection times $(u,v)$ and a comparator by its rejection times $(s,t)$. A selection with zero-based rank $j$ has zero, one, or two preceding rejections according as $j<u$, $u\le j<v-1$, or $j\ge v-1$. It precedes the comparator's selection of the same rank precisely when it has fewer preceding rejections. Summing over the ranges $s\le j<t-1$ and $j\ge t-1$ gives
$$
H=\bigl(\min(u,t-1)-s\bigr)_++(v-t)_+,\qquad
J=\mathbf 1_{\{u<s\}}+\mathbf 1_{\{v<t\}}.
$$
Each of $H,J$ decomposes into a function of $u$ and a function of $v$. Consequently every cut depends only on the two marginal cumulative distributions $A_i=\Pr(u\le i)$ and $C_i=\Pr(v\le i)$. These marginals admit a coupling with $u<v$ provided $C_0=0$ and $C_i\le A_{i-1}$ for $1\le i<n$. Indeed, take both inverse cumulative distributions at the same uniform quantile. Whenever the second inverse is at time $i$, the first is at most $i-1$. This constructs a valid distribution on words.

Each certificate row stores $k$, a trial ratio scaled by $10^7$, and the two cumulative arrays scaled by $10^8$. For every comparator, the replay computes
$$
h=\sum_{i=s}^{t-2}(1-A_i)+\sum_{i=t}^{n-1}(1-C_i),\qquad
j=A_{s-1}+C_{t-1},
$$
where $A_{-1}=0$. By the [ordered-cut characterization](../../../ordered-cuts/README.md), it suffices to check nonnegativity of
$$
g(q)=h+(k-h+j)q-rB_n(q),\qquad
B_n(q)=nq-nq^{n-1}+(n-2)q^n
$$
for every $q\in[0,1]$. Here $r$ is the trial ratio. This slack is convex because $B_n$ is concave. If the derivative at zero is nonnegative, the minimum is $g(0)$. Otherwise the verifier brackets a zero of the derivative on a dyadic grid, with the right endpoint permitted to be $1$. The tangent at the right bracket is a lower bound on $g$ throughout the bracket, and its minimum there is at the left bracket. The exact rational replay checks that this tangent lower bound is nonnegative.

## Three-rejection witness

For the longer horizon $N=k+3$ use rewards $X=1-Y$ for a specified law of $Y$ in $[0,1]$. The online and prophet reject exactly three draws and maximize their respective savings from those rejections. Their original-reward ratio is
$$
\frac{N-3-N\mathbb E Y+V_{N,3}(Y)}
     {N-3-N\mathbb E Y+P_{N,3}(Y)}.
$$
Here $V$ is the optimal online value and $P$ is the expected sum of the three largest values. The verifier evaluates both by exact fractions, using Bellman recursion for $V$ and capped binomial tails for $P$. At capacities two through five the verifier gives separate three-atom positive parts. At all higher capacities it uses positive rewards and rate numerators $(321,2503),(475,1938),(582,1015),(1000,1696)$, with rewards divided by $1000$ and rates divided by $1000N$ to get probabilities. The remaining probability is at zero in each law.

Run `python3 verify.py` from this directory. The replay uses only the Python standard library. The stored marginals were discovered with a floating-point linear program that separated the most violated comparator cuts. The proof relies only on the subsequent exact checks.
