# One reflected swap forces a periodic sign partition

Let a length-$2p$ binary Golay pair have agreement support obtained by moving one position $j=p-r-1$ of the initial interval $[0,p-1]$ to its reflection $p+r$, where $0\le r<p$. Let $d=2r+1$ be the distance moved. On the unchanged prefix $[0,j-1]$, the partition into the two signed sparse rows **repeats every $4d$ positions**. In particular, when $p$ grows with $r$ fixed, the prefix is determined by at most $4d$ bits. The two signed sparse rows are the half-sum and half-difference of the signed rows on the common agreement support. The statement concerns their supports; their signs can vary inside each period.

Let $S$ be the indicator of the agreement support and $H$ the indicator of one of its two parts. Work over $\mathbb F_2$. Write $L=p+r$, use star reversal in width $L+1$, and put $w=d+1$. From the sparse norm identity,
$$
 S H^*+(H+S)S^*=(p\bmod2)z^L .
$$
Indeed the left side is $HH^*+(H+S)(H+S)^*$. Define the reciprocal polynomial
$$
 F=z^{r+1}+(1+z)(1+z^d).
$$
It has degree $w$ and $F(1)=1$. Directly from $S=J_p+z^j+z^{p+r}$ and $L=j+w-1$ we get
$$
 (1+z)S=1+z^jF,\qquad (1+z)S^*=F+z^{j+w}.
$$
Multiplying the norm identity by $1+z$ and taking terms of degree less than $j$ therefore gives $H^*\equiv F(H+J_j)\pmod{z^j}$, where $J_j=1+\cdots+z^{j-1}$. If $j\le4d$ the assertion is vacuous, so assume $j>4d$.

Write $h_i=[z^i]H$ and $f_a=[z^a]F$. For $w\le k<j$, the coefficient relation is
$$
 h_{L-k}=1+\sum_{a=0}^{w} f_a h_{k-a}.
$$
Take $w\le i\le j-w-1$, put $k=L-i$, and apply the relation again at each index $i+a$. All these indices and $k$ lie in $[w,j-1]$. Since $F(1)=1$, the two constants cancel and
$$
 h_i=\sum_{a,b=0}^{w} f_a f_b h_{i+a-b}.
$$
Reciprocity of $F$ identifies this as vanishing of the coefficient of $z^{i+w}$ in $(F^2+z^w)H$. Thus every coefficient of degrees $2w$ through $j-1$ in that product vanishes. Now
$$
 F^2+z^w=(1+z)^2(1+z^d)^2\quad\text{divides}\quad 1+z^{4d}=(1+z^d)^4.
$$
Multiplication by the quotient, of degree $4d-2w$, gives $[z^k](1+z^{4d})H=0$ for $4d\le k<j$, which proves the claim.

For $d=1$ there is a [full classification including the signs](near-interval.md). For the next displacement $d=3$, the theorem forces a prefix of period 12 and leaves its sign equations to be solved.
