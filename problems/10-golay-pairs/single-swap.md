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
Multiplication by the quotient, of degree $4d-2w$, gives $[z^k]\big((1+z^{4d})H\big)=0$ for $4d\le k<j$, which proves the claim.

For $d=1$ there is a [full classification including the signs](near-interval.md). For the next displacement $d=3$, the theorem forces a prefix of period 12 and leaves its sign equations to be solved.

## A finite computation for all half-lengths at fixed distance

At every fixed $r$, existence of a partition satisfying the norm identity over $\mathbb F_2$ is eventually periodic in $p$, with period $P=4d$. An explicit cutoff is $p\ge4P+r+1$.

To prove this, write $j=kP+s$ with $0\le s<P$, and put $\ell=s+w-1$. Each of $U=H,V=S+H$ has a prefix of $k$ repeated blocks $X_0$ of width $P$ followed by a tail $X_1$ of width $\ell+1$. The support allowed in this tail depends only on $s,r$. For either $X=U,V$,
$$
 (1+z^P)X=X_0+z^{kP}W,\qquad W=X_0+(1+z^P)X_1.
$$
The Laurent norm condition is $UU^\dagger+VV^\dagger=p\bmod2$. Multiply it by $(1+z^P)(1+z^{-P})$ and bring all terms to the left. The result is $A+z^{kP}B+z^{-kP}B^\dagger=0$. Here $A$ is the sum of the norms of the four block polynomials $X_0,W$ plus the scaled target, and $B$ is the sum of the two $W X_0^\dagger$. Both are independent of $k$ because $P$ is even. The support of $A$ lies in $[-M,M]$, $M=P+\ell$, while the lowest possible exponent of $z^{kP}B$ is $kP-P+1$. Since $w\le P/2$, for $k\ge4$ the three supports are disjoint. Hence $A=B=0$. This is the same condition for every $k\ge4$. Repeating or deleting a prefix block preserves the two disjoint parts of $S$, and the Laurent multiplier is nonzero, so the implication works both ways.

The [exact parity classifier](swap_classes.py) tests every half-length below the cutoff and one complete period above it. If $h_i$ is the indicator of one part, each lag gives the linear equation $\sum_{(i,j)}(h_i+h_j)=\#\{(i,j)\}\pmod2$ over pairs in $S$ at that lag. These equations are equivalent to the norm identity, since the zero-lag coefficient is already $p\bmod2$. The resulting table gives **all** parity-feasible $p>r$ at the indicated distances; the finite exceptions below the cutoff were checked individually and agree with the same residue rule.

| Swap distance $d$ | Period | Allowed $p$ modulo the period |
| ---: | ---: | --- |
| 1 | 4 | 1, 2 |
| 3 | 12 | 2, 5, 6, 10 |
| 5 | 20 | 10 |
| 7 | 28 | 14 |
| 9 | 36 | 18 |
| 11 | 44 | 22, 25 |
| 13 | 52 | 26 |
| 15 | 60 | 30 |

For example, at every odd half-length the swaps of distances 5, 7, 9, 13 and 15 are impossible. At distance 3 only the odd residue 5 modulo 12 survives. Passing the table leaves the integer sign conditions. Reproduce it with `python3 swap_classes.py 0 1 2 3 4 5 6 7`.
