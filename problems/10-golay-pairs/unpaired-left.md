# Necessary prefix identities for two taps before the midpoint at five

Take a positive finite binary word satisfying $AW^*=\lambda BW$ over $\mathbb F_5$, normalized to $A_0=B_0=1$. Suppose
$$
W=1+2hz^r+2\ell z^t+\lambda z^d,\qquad
0<r<t<d/2,\quad h,\sigma\in\{-1,1\},\quad
\lambda=2\sigma,\quad \ell\in\{-2,-1,1,2\}.
$$
These are the [unpaired-left lifts](sparse-filters.md). Put $m=t-r$, $q=d-2t$, $U=(A+B)/2$, $V=(A-B)/2$ in the integers. Concatenating copies gives arbitrarily long words for the same equation, so take length greater than $2d$. Outside the word set each row entry to zero.

For $|\ell|=2$, necessarily $q\le r$. If $q=r$, necessarily $h=\sigma$. Thus the entire region $d>2t+r$ is excluded, irrespective of the intermediate spacing and both coefficient signs. Further necessary relations constrain the initial signs throughout the feasible wedge.

Indeed, half the lifted coefficient residual is $E_j+iF_j$, where
$$
 E_j=U_{j-d}+hA_{j-d+r}+\ell A_{j-d+t},\qquad
 F_j=V_j-hB_{j-r}-\ell B_{j-t}.
$$
For $j<t+q=d-t$, $E_j=0$. Since $|F_j|\le4$, the field equation forces $F_j=0$ over the integers. Thus the first $r$ positions have $V_j=0$, and for $r\le j<t$ one has $V_j=hB_{j-r}\ne0$, giving $B_j=-hB_{j-r}$. For $\ell=2\epsilon$ and $t\le j<t+q$, only cancellation of the two unequal input magnitudes can leave the allowed sign or zero. Their sum is odd, so it is a sign. Consequently
$$ B_j=hB_{j-r}=-\epsilon B_{j-t},\qquad A_j=-B_j.$$
If $q>r$, apply both expressions at $j=r+t$. They give $B_{r+t}=hB_t=-h\epsilon B_0$ and $B_{r+t}=-\epsilon B_r=+h\epsilon B_0$, a contradiction.

In the next interval $j=t+q+k$, $0\le k<m$, we have $E_j=\ell A_k$, giving
$$ V_j\equiv hB_{m+q+k}+\ell B_{q+k}+\lambda\ell A_k\pmod5.$$
For $\ell=2\epsilon$, the factor $\lambda\ell=-\sigma\epsilon$ is a sign in the field. If the two unit contributions cancelled, $V_j$ would equal $\pm2$ in the field, impossible. They must coincide, giving the exact sign identity
$$ B_{m+q+k}=-\epsilon\sigma h A_k,\qquad 0\le k<m.$$
At $q=r$ take $k=0$. Since $B_t=-\epsilon B_0$ and $A_0=B_0$, this forces $h=\sigma$.

For $|\ell|=1$, on the interval $t\le j<t+q$ we have $V_j=hB_{j-r}+\ell B_{j-t}$ as an integer. The sum of the two signs is even; hence $V_j=0$ and those signs cancel. In the next interval the new term $\lambda\ell A_k$ is twice a sign; cancellation of the two previous sign contributions would give an impossible $V_j$. Thus the single signed recurrence changes coefficient at exactly $q$:
$$
 B_{m+k}=-\ell h B_k\quad(0\le k<q),\qquad
 B_{m+k}=\ell h B_k\quad(q\le k<q+m).
$$
These are necessary conditions throughout this family. They do not decide the remaining ratios. The [small finite checker](unpaired_left.py) verifies the local implications over all choices of the underlying signs, both roots and all lifted coefficients.

## Excluding the whole boundary $d=2t+r$

An exact finite-prefix calculation excludes $q=r$ for **both** values of $|\ell|$, every ratio $0<r/t<1$ and both roots. Together with the commutation obstruction above this forces the strict inequality $2t<d<2t+r$ when $|\ell|=2$.

On the boundary the six increasing delays are $0,r,t,r+t,2t,r+2t$. At these delays the coefficients of $W$ are $(1,2h,2\ell,0,0,\lambda)$ and those of $W^*$ are their reverse. Impose the exact corresponding coefficient equation at all nonnegative indices $ir+jt$ in the box $-m\le i,j\le m$. Concatenating any positive word makes all nonnegative sampled variables actual letters. A negative index carries the zero letter, zero carries $(1,1)$ and all positive indices carry signs.

All variable index labels have coefficients in $[-m-1,m]\times[-m-2,m]$, relative to $(r,t)$. The weak order of these labels, including zero, determines the entire system. Since their coefficient differences have absolute values at most $2m+2$, every possible change is a reduced rational slope of denominator at most $2m+2$. Test each such critical point and the mediant of every complementary open interval inside $(0,1)$. At each slope the verifier enumerates the allowed six-letter tuples on a single equation. It projects the compatible tuples onto each input domain, propagates to closure, and branches exhaustively on any remaining ambiguous domain. Each step preserves an existing solution in at least one child; a compatible singleton assignment solves the finite system.

A radius-five box rules out all $|\ell|=2$ cases directly. With $|\ell|=1$, the surviving coarse cells all fail when refined to radius seven, testing every finer cell they contain. The same script prints the survivor and replay counts separately for all 16 coefficient cases. This boundary calculation uses exact Python arithmetic outside Lean.

## Signed periodicity in the large-gap branch

For $|\ell|=1$ and $q\ge r$, write $g=\gcd(r,t)$, $R=r/g$, $M=(t-r)/g$. A further necessary sign constraint is
$$ (-h)^M=(-\ell h)^R. $$
Indeed put $\alpha=-\ell h$, $\beta=-h$. Extend the first $m$ signs to a two-sided sequence $C$ by $C_{i+m}=\alpha C_i$. The first recurrence in $B_{k+m}$ above implies $B_j=C_j$ for $0\le j<q+m$. For every $0\le i<m$ the initial relation $B_{i+r}=\beta B_i$ therefore gives $C_{i+r}=\beta C_i$, since $q\ge r$. Extending by the signed $m$-shift gives that relation for all integer $i$. Shifting by $Mr=Rm$ yields $\beta^M=\alpha^R$, as stated. In fact if $uR+vM=1$ over the integers then $C_{i+g}=\beta^u\alpha^v C_i$, giving the full initial $B$-sign pattern on $[0,q+m)$ from the first $g$ signs.

In this regime any normalized word must satisfy $\ell=1$ when $R,M$ are both odd, $h=-1$ when $R$ is even, and $\ell=-h$ when $M$ is even. Coprimality of $R,M$ makes the three cases exhaustive.

The same boundary data force $t\le3r$ throughout this large-gap branch. Moreover when $2r<t$ the entire auxiliary sequence satisfies $C_{k+q}=-\sigma C_k$ for all $k$. To see this, the switch from $\alpha$ to $-\alpha$ at $k=q$ gives $B_j=-C_j$ on $q+m\le j<q+2m$. At $j=t+q+k$ with $0\le k<m-r$ (an empty interval unless $t>2r$), both $B_j=-C_j$ and $B_{m+q+k}=-C_{m+q+k}$ hold. The two unit contributions to $V_j$ coincide by the preceding argument; hence
$$ V_j\equiv -2h C_{m+q+k}+\lambda\ell A_k=2C_j+2\sigma\ell A_k\pmod5.$$
If $\sigma\ell A_k=C_j$, this is $-C_j=B_j$, impossible since a nonzero $V_j$ equals $-B_j$. Thus $C_{t+q+k}=-\sigma\ell A_k$ for all these $k$.

If $m-r>r$, use $k=0$ and $k=r$. Since $C_{i+r}=\beta C_i$, the ratio $C_{t+q+k}/C_k$ is identical at those indices, whereas $A_0/C_0=1$ and $A_r/C_r=-1$. This proves $t\le3r$. If $m-r>0$, then $m-r\ge g$ and the first $g$ indices have $A_k=C_k$. Signed $g$-periodicity extends the identity $C_{t+q+k}=-\sigma\ell C_k$ to every integer $k$. As $C_{i+t}=\alpha\beta C_i=\ell C_i$, this gives the claimed signed $q$-shift. A Bézout identity now gives signed periodicity with step $\gcd(g,q)=\gcd(r,t,d)$. In particular after common exponent compression the initial auxiliary word is either constant or alternating.

In fact the whole region $t>2r$ is impossible for $|\ell|=1$ and $q\ge r$. First split the equation into residue classes modulo $\gcd(r,t,d)$, retaining the channel containing the first letter; repeating the original word beforehand provides as many letters in the channel as required. The common divisor is now one. With $t>2r$, the three signed shifts above show $C_i=\delta^i$ for $\delta=\pm1$. Modulate both words by $\delta^i$ at index $i$, and replace $W(z)$ by $W(\delta z)$ and $\lambda$ by $\delta^d\lambda$. This preserves the equation and sets $C_i=1$, $h=-1$, $\ell=1$, $\sigma=-1$ by the shift laws at $r,t,q$. We have $r<m\le2r$ by $t\le3r$.

Write $z_0=2r-m$. The known prefix has $B_i=1$ for $i<q+m$ and $B_i=-1$ for $q+m\le i<q+2m$. On the first $t$ positions the agreement row gives $A_i=1$ before $r$ and $A_i=-1$ from $r$ through $t-1$. For any $0\le k<m$ the new coefficient at $j=t+q+k$ satisfies $V_j=2-2A_k\pmod5$ by the same substitution of $B_{m+q+k}=-1$ in the displayed formula above. In particular $B_{t+q+k}=1$ for $r\le k<m$, where $V_{t+q+k}=-1$. Hence $B_i=1$ on $[q+m+2r,q+2m+r)$.

Choose $z_0\le u<r$, possible because $m>r$. At $j=d-r+u=q+2m+r+u<d$, both delayed real terms are active and $E_j=hA_u+\ell A_{m+u}=-2$. Moreover $j-r=q+2m+u$ lies in the interval just proved to have $B=1$, and $j-t=q+m+u$ lies in the interval with $B=-1$. The field coefficient now requires
$$ V_j=hB_{j-r}+\ell B_{j-t}+\lambda E_j=-1-1+3(-2)=2\pmod5,$$
which is impossible for $V_j\in\{-1,0,1\}$. This proves $t\le2r$ throughout the large-gap branch.

### Forced signs in the surviving large-gap range

Still assume $|\ell|=1$, $q\ge r$ and now $m\le r$. Put $K=q+t$. The previous signed recurrence extends $B=-C$ from $[q+m,q+2m)$ all the way through $[q+m,K)$. Moreover for $0\le u<m$,
$$ A_{K+u}=-\ell C_{q+u},\qquad B_{K+u}=\sigma\ell C_u,\qquad
 V_{d-m+u}=h\ell C_{q+u}. $$
These formulas determine both rows throughout $[0,d)$ except for $r-m$ common signs in $[d-r,d-m)$ once the $g$ signs defining $C$ are supplied.

In detail, set $j=d-r+k$ with $0\le k<r$. Then $E_j=hA_k+\ell A_{m+k}$. We have $k<r$ and $m+k<t$, and $q+m\ge t$. The initial signs give $E_j=0$ if $k<r-m$ and $E_j=2hC_k$ otherwise. In the former case $V_j$ is an even sum of two signs, hence zero, and $B_{q+2m+k}=\alpha B_{q+m+k}$. Induction in $k$ extends $B=-C$ to $K-1$.

For $k=r-m+u$, $0\le u<m$, use $C_{i+r}=\beta C_i$, $C_{i+m}=\alpha C_i$, $\alpha\beta=\ell$ and the field equation to get
$$
 V_{d-m+u}\equiv h\big(B_{K+u}+\ell(C_{q+u}-\sigma C_u)\big)\pmod5.
$$
At the earlier index $K+u$, one likewise has
$$ V_{K+u}\equiv2\ell(C_{q+u}+\sigma C_u)\pmod5. $$
If $C_{q+u}=\sigma C_u$, the earlier value is $-\ell C_{q+u}\ne0$, so $B_{K+u}=\ell C_{q+u}$. Otherwise the earlier value is zero, and the later equation forces $B_{K+u}=-\ell C_{q+u}$: the other choice would yield $\pm3$. Both alternatives give the three formulas. The as-yet-undetermined $r-m$ positions have $V=0$ by the former case above.
