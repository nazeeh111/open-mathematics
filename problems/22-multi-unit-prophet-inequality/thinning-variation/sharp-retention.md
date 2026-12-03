# Sharp retention for a normalized prophet comparison

Let $N>n>k\ge1$ and $B_t(q)=\mathbb E\min(k,\operatorname{Bin}(t,q))$. The largest retention probability $s>0$ for which
$$
 \frac{B_N(sq)}{Ns}\ge\frac{B_n(q)}n \qquad(0\le q\le1)
$$
is
$$
 s_* = \left[\binom{n-1}{k}/\binom{N-1}{k}\right]^{1/k}.
$$
All smaller positive retentions work. Equivalently the prophet on $N$ draws independently replaced by zero with probability $1-s$ retains at least $Ns/n$ times the original $n$-draw prophet reward, for every admissible law. This equivalence follows by layer integration in one direction and testing Bernoulli laws in the other.

**Proof.** Differentiating the two normalized counts gives the probabilities of fewer than $k$ hits in $N-1$ and $n-1$ trials at parameters $sq$ and $q$, respectively. Write $U_t(q)=\Pr(\operatorname{Bin}(t,q)\ge k)$. Near zero $U_t(q)=\binom tk q^k+O(q^{k+1})$. If $s>s_*$, the desired difference starts at zero and has strictly negative derivative on a right neighborhood of zero.

For $0<s\le s_*$ consider $U_{N-1}(sq)-U_{n-1}(q)$. The ratio of the derivatives of its two terms on $(0,1)$ equals
$$
 L(q)= (s/s_*)^k(1-sq)^{N-1-k}/(1-q)^{n-1-k}.
$$
The sign of its logarithmic derivative is that of $n-1-k-s(N-1-k)+s(N-n)q$, an increasing affine function. Thus $L$ starts at most one and can cross one at most once upwards after initially staying below it. In the equality case $s=s_*$ it cannot start by increasing: otherwise it would remain above one and the tail difference could not end strictly negative. The tail difference is zero at zero and strictly negative at one since $n-1\ge k$ and $s<1$. Its derivative has the sign of $L-1$, so the tail difference is nonpositive throughout. Integrating the resulting comparison of count derivatives proves sufficiency.

**Finite online consequence.** For a fixed short law write $D_t,P_t$ for its online and prophet rewards, and $g=D_{n+1}-D_n$. Take $s=s_*$ and $\tau=Ns/n$. Each factor $(n-i)/(N-i)$ for $1\le i\le k$ is below $n/N$, hence $0<\tau<1$. On revealing the whole retention mask the online policy faces a known $L\sim\operatorname{Bin}(N,s)$ draws. Discrete horizon concavity gives $D_L\le D_n+(L-n)g$ on both sides of $n$. Consequently
$$
 \operatorname{val}(k,N)
 \le \frac{D_n}{P_n}+
 (\tau^{-1}-1)\frac{D_n-ng}{P_n}.
$$
This holds also in the limit along ordinary-law approximants to a compact short optimizer, replacing the first ratio by $\operatorname{val}(k,n)$. The correction measures the difference between the average and next-draw online rewards. Nonnegativity follows from horizon concavity; controlling its sign by this bound alone does not establish monotonicity. [Concavity and mask argument](../thinning.md)
