# Switching disjoint pairs of window labels

Start from the absolute trace word $M_i=\operatorname{Tr}(\alpha^i)$ on $K^*$,
where $K=\mathbb F_{2^n}$ and $\alpha$ is primitive. Change the bit at each
field element in $E\subset K^*$. The construction below guarantees the entire
punctured window condition before testing a correlation.

Let $b_j$ be the trace-dual basis to $1,\alpha,\ldots,\alpha^{n-1}$, and set
$v_j=\alpha^j b_j$. Require (i) the $n$ sets $\alpha^{-j}E$, $0\le j<n$,
to be disjoint, and (ii) $E+v_j=E$ for every $j$. The original window label
of $x$ is the vector $W(x)=(\operatorname{Tr}(\alpha^j x))_j$, a binary
linear isomorphism. At a point of $\alpha^{-j}E$ just coordinate $j$ changes.
The new label is $W(x+b_j)$, and $x+b_j$ belongs to the same set by (ii).
Thus the new window map permutes every such set in pairs and fixes the remaining
labels. Zero is fixed. This gives every nonzero word exactly once, including
across the cyclic boundary.

**Explicit order-eleven result.** Take $\alpha=X\bmod (X^{11}+X^2+1)$. The
required directions are $1$ and $1367$ in polynomial-basis bit encoding.
[check.py](check.py) finds a translate $E=184+H$ of a five-dimensional additive
subspace, prints the whole subspace, and checks all 2047 cyclic windows. The
result changes 32 bits of the starting word. The only possible linear next-bit
rule, determined on the eleven unit states, disagrees on 96 states. The first
failed correlation is $C(12)=3$. All earlier nonzero lags give $-1$.
[Exact output](example.txt).

## Why this construction cannot succeed at order eleven

For $n\ge4$, disjointness implies $|E|\le(2^n-1)/n<2^{n-2}$. If the switched
word were ideal, the multiplier theorem would give $s_{2i}=s_{i+t}$ for some
$t$. Both the decimation and the shift preserve distance. Since $M_{2i}=M_i$,
this would place $M$ within $2|E|<2^{n-1}$ of its own shift by $t$.
Every nonidentity shift of $M$ differs in exactly $2^{n-1}$ positions by trace
balance. Thus $t=0$, and $E$ itself must be invariant under squaring. This
argument fixes the normalization in the same phase as the construction.

The additive period space $H_E=\{h:E+h=E\}$ therefore contains the
Frobenius closure of the span of all $v_j$. If that closure is $K$, $E$ is
empty, since $E$ omits zero. Two facts about the directions make this
criterion decisive in the following orders. Each $v_j$ has absolute trace
one by duality, and $\sum_j v_j=1$. To see the latter and compute their span,
write $p(T)=\sum_i p_iT^i$ for the minimal polynomial of $\alpha$. Then
$$
v_j=\frac{\sum_{i=j+1}^n p_i\alpha^{i-1}}{p'(\alpha)}.
$$
Indeed Lagrange interpolation at the conjugates of $\alpha$ gives
$\operatorname{Tr}(g(\alpha)/p'(\alpha))=[T^{n-1}]g$ for $\deg g<n$.
For $g(T)=T^k\sum_{i>j}p_i T^{i-j-1}$, that coefficient is zero for $k<j$
and one for $k=j$. For $k>j$ reduce modulo $p$: the remainder is
$T^{k-j-1}\sum_{i\le j}p_iT^i$ of degree at most $k-1<n-1$.
This proves the dual-basis formula. Summing gives $p'(\alpha)/p'(\alpha)=1$.
Taking successive differences shows the span has dimension exactly
$\operatorname{wt}(p)-1$, since the positive-degree terms have distinct
powers $\alpha^{i-1}$ in a basis. It has dimension at least two for $n>1$.

- If $n=2^v$, write $\sigma x=x^2$. The operator $D=\sigma+1$ has $D^n=0$
  and $D^{n-1}=1+\sigma+\cdots+\sigma^{n-1}=\operatorname{Tr}$. Thus
  a trace-one direction generates an $n$-dimensional cyclic module: its
  successive images under $D$ are independent by applying the appropriate
  power of $D$ to the first nonzero term of any relation.
- If $n$ is an odd prime and 2 has multiplicative order $n-1$ modulo $n$,
  the trace-zero space is an irreducible Frobenius module. Indeed the
  cyclotomic factor $1+T+\cdots+T^{n-1}$ is irreducible over $\mathbb F_2$
  by the Frobenius orbit of a primitive $n$th root. It annihilates the
  trace-zero space of dimension $n-1$. The direction span contains $1$ and
  a different trace-one vector $v_j$, so it contains the nonzero trace-zero
  vector $v_j+1$. Its closure contains both the entire trace-zero space and
  $1$ of trace one. This includes order eleven.

For both classes, subject to $n\ge4$, the only ideal word produced by these
switches is the starting word. The nonempty order-eleven example illustrates
why satisfying all windows and many autocorrelations can still miss the
remaining condition. For other orders [directions.py](directions.py)
tests the closure, using every primitive polynomial through order twelve.
Its tabulated pairs are (dimension, number of polynomials).
[Closure counts](ranks.txt). For instance some order-seven polynomials yield
closure dimension four, so full closure cannot simply be assumed in all orders.

These exclusions apply to disjoint, translation-preserving window swaps.
An arbitrary bijection of window labels can have overlapping corrections
and longer cycles. The hypotheses of Golomb's conjecture do not currently
give this switching representation. For multiplier normalization and prior
results see [the order-eleven reduction](../../sparse11/).
