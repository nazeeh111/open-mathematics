# Compressing an agreement selector with one position per antipodal pair

Let $A,B$ be a binary aperiodic Golay pair of length $2m$, and suppose their agreement selector $S$ contains exactly one of $i,i+m$ for each $0\le i<m$. Write $b_i=0$ if it contains $i$ and $b_i=1$ if it contains $i+m$. Put $r(i)=m-1-i$. The usual mirror rule $S_j+S_{2m-1-j}=1$ gives $b_{r(i)}=b_i$. Thus invariance of $S$ under the cyclic reflection $j\mapsto m-1-j$ follows already from the antipodal condition. For odd $m>1$ this selector is impossible by the [signed translation theorem](odd-affine-symmetry.md).

Set $H_i=A_iA_{i+m}$. **A binary Golay pair of length $m$ exists if**
$$H_i=\epsilon\,\eta^i\theta^{b_i}\qquad(\epsilon,\eta,\theta\in\{1,-1\}).$$
The same result holds using $B$ in this condition because $B_iB_{i+m}=-H_i$. For $2m=164$ this excludes all these phase patterns by the published classification of length 82. [Borwein and Ferguson, §7](https://www.norbertwiener.umd.edu/crowds/documents/borwein_ferguson.pdf)

## Proof and exact lag conditions

The ternary rows $P=(A+B)/2$ and $Q=((A-B)/2)^*$ have common support $S$. Here the star reverses the full length. Their combined aperiodic autocorrelation vanishes at every nonzero lag, since reversing one row preserves its autocorrelation and the split halves the combined correlation of $A,B$. Write $l(i)=i+mb_i$ and form full binary rows $F_i=P_{l(i)}$, $G_i=Q_{l(i)}$. Let $w_i=(F_i,G_i)$.

For each projected lag $1\le k<m$, form three sums of $\langle w_i,w_{i+k}\rangle$ over $0\le i<m-k$. Call them $E_k,L_k,R_k$ according as the two $b$ values are equal, are $(0,1)$, or are $(1,0)$. The lifted absolute distances are respectively $k,m+k,m-k$. Consequently the exact aperiodic equations on the lifted supports are
$$L_k=0,\qquad E_k+R_{m-k}=0.$$
There is no edge at distance $m$. The ordinary combined correlation of $F,G$ at lag $k$ is therefore $R_k-R_{m-k}$. In particular $F,G$ are always a periodic Golay pair: the two opposite positive lags sum to zero.

The mirror rule shows $2m-1-l(i)$ is the other antipodal representative of $r(i)$. Hence
$$w_{r(i)}=(H_{r(i)}G_i,H_iF_i).$$
Under the phase hypothesis, $H_{r(i)}=\eta^{m-1}H_i$. Reflection therefore multiplies each crossing dot product by $H_iH_{i+k}=\theta\eta^k$. It bijects the $(0,1)$ crossings at lag $k$ with the $(1,0)$ crossings at that same lag, so $R_k=\theta\eta^k L_k=0$. The ordinary correlations of $F,G$ vanish, proving the result. The argument also works whenever $H_{r(i)}/H_i$ is constant and $H_iH_{i+k}$ is constant on the crossings at each fixed lag $k$.

One special case is a mate obtained by a negacyclic shift through half the length, optionally with an alternating sign within the halves. If $B_i=\epsilon\eta^iA_{i+m}$ and $B_{i+m}=-\epsilon\eta^i A_i$ for all $i<m$, then the antipodal selector condition holds and $H_i=\epsilon\eta^i(-1)^{b_i}$. The descent applies for every $m$.

## A primitive length-20 control

The primitive pair with binary masks $A=\mathtt{95c10}_{16}$ and $B=\mathtt{b996}_{16}$ has agreement selector $\mathtt{61a79}_{16}$. Bit $i$ indicates a negative coefficient at position $i$ in each row mask. The support mask has exactly one point in each antipodal pair. The compressed rows are $F=\mathtt{016}_{16}$ and $G=\mathtt{229}_{16}$, with combined ordinary lag-one correlation $-2$. Even multiplying both compressed rows by $(-1)^{b_i}$ gives a noncomplementary pair. This example shows that the unmodified compression alone cannot prove ordinary descent for all antipodal selectors. The length-20 input is independently reproduced by [the primitive seed search](search4p.py).

Run in the problem folder to check the input, both compressions and every periodic lag.

~~~python
from deflate import complementary, reverse, signature

x, y, n, m = 0x95c10, 0xb996, 20, 10
assert complementary(x, y, n)
s = ((1 << n) - 1) ^ x ^ y
mask = (1 << m) - 1
assert s == 0x61a79 and ((s ^ (s >> m)) & mask) == mask
def compress(row):
    selected = row & s
    return (selected ^ (selected >> m)) & mask
f, g = compress(x), compress(reverse(x, n))
assert (f, g) == (0x016, 0x229)
c = [a + b for a, b in zip(signature(f, m), signature(g, m))]
assert c[0] == -2 and all(c[k-1] + c[m-k-1] == 0 for k in range(1, m))
assert not complementary(f ^ (s >> m), g ^ (s >> m), m)
~~~
