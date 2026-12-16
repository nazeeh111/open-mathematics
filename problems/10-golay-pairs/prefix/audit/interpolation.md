# A second reciprocal-filter search

The programs use standard Python 3.10+ and C++17. The Python
checks consume the numerical files directly. The C++ search works from
just a degree and a prime. See the usage examples at the top of each source file.

## Rational interpolation

Let $p$ be an odd prime, $\lambda^2=-1$ in $\mathbb F_p$, and
$A_0=B_0=W_0=1$. Use $W^\#=z^d W(z^{-1})$ and $W_d=\lambda$.
Write $d=2k+s$, $s=0$ or $1$, with $k\ge 1$. Put
$h=2-s$, $x=z/(1+z^2)$, and
$$
 U=\frac{W+W^\#}{1+\lambda},
 \qquad
 V=\frac{W-W^\#}{1+\lambda}.
$$
There are unique polynomials $P,Q$ with
$$
 \begin{aligned}
 U&=(1+z)^s(1+z^2)^k P(x), & \deg P&\le k,\quad P(0)=1,\\
 V&=(1-z^h)(1+z^2)^{k-1+s}Q(x), & \deg Q&\le k-1+s,\quad Q(0)=-\lambda.
 \end{aligned}
$$
Indeed the displayed basis elements coming from $x^i$ have distinct lowest
powers $z^i$. For $U$ they form $k+1$ reciprocal polynomials of width $d+1$,
and for $V$ they form $k+s$ anti-reciprocal polynomials of that width.
Those are the respective dimensions. The constant terms follow from
$(1-\lambda)/(1+\lambda)=-\lambda$. Conversely these data give
$W=(1+\lambda)(U+V)/2$ with both endpoints correct.

The equation $A W^\#=\lambda B W$ says
$(A-\lambda B)U=(A+\lambda B)V$. Since all denominators below have
invertible constant terms and $x=z+O(z^3)$, agreement through degree
$d-1$ is equivalent to
$$
 P(x)R(x)\equiv Q(x)\pmod {x^d},
 \qquad
 R(x(z))=\frac{A-\lambda B}{A+\lambda B}
           \frac{1+z^h}{1-z^h}.
$$
Writing $R=\sum r_j x^j$, the first $k+s$ coefficients of $PR$ give $Q$.
The remaining $k$ equations specify the recurrence
$$
   u_{i+k}+\sum_{j=1}^k P_j u_{i+k-j}=0
   \quad (0\le i<k),\qquad u_i=r_{i+s}.
$$
The coefficient matrix, in reverse order of the unknowns, is
$H=(u_{i+j})_{0\le i,j<k}$. This is an invertible linear change of the
prefix interpolation problem. A singular matrix cannot yield a primitive
filter. In fact two normalized solutions $W,Z$ force
$W^\# Z-Z^\# W$ to vanish modulo $z^d$. It is anti-reciprocal
in width $2d+1$, hence vanishes identically in odd characteristic.
Primitivity then forces $W\mid Z$ and $Z=W$.

## Testing the order before the last letter

For a finite list, an order $L$ recurrence means a polynomial $C$ of
degree at most $L$ with $C_0=1$, such that coefficients of $C\sum u_i x^i$
at indices $L$ through the end of the list vanish. The degree of $C$
may be strictly less than $L$.

The matrix $H$ is invertible exactly when the shortest recurrence on
$u_0,\ldots,u_{2k-2}$ has order $k$. If $H$ is invertible, append any
last sample and solve the square system. A shorter recurrence gives
a nonzero kernel vector of $H$. Conversely, if there is an order $k$
recurrence and a nonzero kernel vector $c$ with last nonzero coordinate
$j<k$, then
$$
    \sum_{t=0}^j c_t u_{i+t}=0\qquad(0\le i<k).
$$
At each later $i$ with $i+j\le 2k-2$, the same sum vanishes by applying
the order $k$ recurrence termwise. Dividing by $c_j$ gives a recurrence
of order $j$, contradicting minimality. Thus the search tests the order
before choosing $A_{d-1},B_{d-1}$ and updates the recurrence once more
to obtain $P$ for each such choice.

The code computes the shortest order by the Berlekamp–Massey update.
For a minimal recurrence $C$ of order $L$ on the first $n$ samples, let
$\delta$ be the coefficient of $x^n$ in $C\sum u_i x^i$. When
$\delta=0$ it still works. Otherwise any recurrence $D$ of order $J$
on the first $n+1$ samples satisfies $J\ge L$ and $J+L-1\ge n$.
Indeed the two truncated products have respective remainders of degree
less than $L$ and $J$ below the first failed index. Cross-multiplying
and subtracting these remainders gives a polynomial with nonzero
coefficient at $n$ and degree at most $L+J-1$.

For the upper bound, store the recurrence $B_*$ of order $M$ at the
last increase, its failed index $b$ and its nonzero discrepancy $v$.
Then $L=b+1-M$. Subtract $(\delta/v)x^{n-b} B_*$ from $C$.
It cancels the discrepancy and gives order at most
$\max(L,n-b+M)=\max(L,n+1-L)$, attaining the lower bound.
At the first nonzero sample all previous entries are zero and order
$n+1$ is immediate. The order never decreases, so a branch above $k$
can be dropped.

## Coefficient updates and the extension test

Let $T_j=[z^j]R(x(z))$ and
$S_i=\sum_{r\ge 0}(A_{i-rh}-\lambda B_{i-rh})$, using zeros at negative
indices. Since $T_0=-\lambda$,
$$
 T_j=A_j-B_j+
 \frac{2S_{j-h}-\sum_{i=1}^{j-1}(A_i+\lambda B_i)T_{j-i}}{1+\lambda}
 \quad(j>0).
$$
The triangular change back to $x$ subtracts earlier terms
$r_i[z^j]x^i$ from $T_j$. For $i>0$ and $j=i+2a$ the multiplier is
$(-1)^a\binom{i+a-1}{a}$. Thus $r_j$ is a known offset plus
$A_j-B_j$. At $j=d$ the recurrence predicts $r_d$. Its difference
from this offset must be one of $0,2,-2$. This counts exactly the
extendible prefixes, including possible nonprimitive candidates.
Only after recording that count does the program reject common roots
at $1$ or $-1$, recover the coefficients and test continuations.
The full polynomial gcd is checked before retaining a success.

## An automaton on the quotient

For primitive $W$, coprimality implies $A=W C$ and
$B=\lambda^{-1}W^\# C$ for a polynomial $C$. Conversely those
two products suffice. The state consists of the last $d$ coefficients
of $C$ with missing entries set to zero. A choice $a$ for $A_i$
forces
$$
 c_i=a-\sum_{j=1}^d W_j c_{i-j},
 \qquad
 B_i=\lambda^{-1}\sum_{j=0}^d W_{d-j}c_{i-j}.
$$
Keep the edge only if $B_i$ is a sign. A word of length $m$ terminates
exactly when the state is zero. In one direction, stop $C$ there and both
products have degree less than $m$. In the other direction,
$\deg C=m-1-d$ for any accepted word. A repeated state has the same
continuations, so breadth-first search gives the shortest length.

This state space has the same reachable and live counts as the vector
of pending contributions. For fixed current history, the tails of
$WC$ and $W^\# C$ depend only on that history, so the pending vector
is determined. The linear map from the history to this vector is
injective. A history in its kernel would give a polynomial $C$ on
$d$ input positions whose two products truncated to width $d$ satisfy
the full equation. Coprimality forces the first truncated product to be
divisible by $W$, hence zero. Since $W_0=1$, the history must itself
be zero. Both vector spaces have dimension $d$.

The direct mode of the C++ program scans both leading signs and every
interior coefficient, using this graph from zero. It has no prefix
interpolation step. The Padé mode enters the graph after the chosen
prefix. The Python language verifier builds the entire quotient graph
from zero, marks all vertices that can reach zero, deletes zero and
removes sinks successively. Any surviving interior cycle causes failure.
Dynamic enumeration of suffixes in this order recovers every first
return. Each complete return is checked by convolution. For the two
chosen representatives $a,b$ the verifier checks
$a^\dagger b=0$ and $a^\dagger a=b^\dagger b=2f$ directly. These
identities are equivalent to the stated identities for the sum and
difference halves.
