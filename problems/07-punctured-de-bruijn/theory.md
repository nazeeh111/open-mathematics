# Linear-complexity exclusions

Let $n\ge 2$, $Q=2^n$, $N=Q-1$, and let $s$ be a binary sequence of least period $N$. Write $L$ for its binary linear complexity. The span condition says that its cyclic length-$n$ windows are the $N$ distinct nonzero binary vectors. Balance means weight $Q/2$ per period. Ideal autocorrelation means $\sum_{t=0}^{N-1}(-1)^{s_t+s_{t+k}}=-1$ for $k\not\equiv0\pmod N$.

- **Span alone.** Either $s$ is an m-sequence or $L>n+\lfloor n/2\rfloor$. When $n$ is a prime power, either $s$ is an m-sequence or $L\ge 2n$.
- **Balance and ideal autocorrelation alone.** Either $s$ is an m-sequence or $L>n+\lfloor n/4\rfloor$.

Golomb's conjecture also requires excluding the higher-complexity range under the joint hypotheses.

## Common decomposition

The shift on binary $N$-periodic sequences has square-free annihilator $X^N-1$, since $N$ is odd. The irreducible factors of the minimal annihilator of $s$ over $\mathbb F_2$ give a unique decomposition of $s$ into nonzero components, one for each factor. A component for an irreducible of degree $e$ has period equal to the multiplicative order of a root, and $e\mid n$ because all roots of $X^N-1$ lie in $\mathbb F_Q$. The period of the sum is the least common multiple of the component periods, by uniqueness of the decomposition.

There is a factor of degree $n$. For $n\ne6$, a primitive prime divisor of $2^n-1$ given by the Bang–Zsigmondy theorem must divide one component period. Its order for base 2 is $n$, so the corresponding factor has degree $n$. At $n=6$, some component period must be divisible by $9$. The multiplicative order of $2$ modulo $9$ is $6$. This argument uses only least period $N$. The presence of a degree-$n$ factor for modified de Bruijn sequences was also established by Tan, Xu and Qi. [Bang–Zsigmondy theorem](https://doi.org/10.1017/S1446788715000269) · [Tan, Xu and Qi, 2018](https://doi.org/10.1016/j.ffa.2017.12.007)

Choose such a factor and write
$$
s_t=\operatorname{Tr}_{\mathbb F_Q/\mathbb F_2}(c\alpha^t)+g_t,\qquad c\ne0.
$$
Here $\alpha$ is a root of degree $n$, and $g$ has linear complexity $r=L-n$. Sequences of the displayed trace form satisfy the chosen degree-$n$ recurrence. They exhaust its solution space because the pairing by the trace is nondegenerate and $1,\alpha,\ldots,\alpha^{n-1}$ is a basis. Let $d$ be the least period of $g$, taking $d=1$ if $g=0$. If $r>0$, then $d\le 2^r-1$, since $g$ cycles through distinct nonzero $r$-bit recurrence states. Set $M=\operatorname{ord}(\alpha)$. The decomposition gives $\operatorname{lcm}(M,d)=N$.

## Span exclusion by translated coset polynomials

Assume the span condition. Use the linear isomorphism
$$
x\longmapsto(\operatorname{Tr}(x),\operatorname{Tr}(\alpha x),\ldots,\operatorname{Tr}(\alpha^{n-1}x))
$$
to identify windows with field elements. The window at $t$ corresponds to $c\alpha^t+b_{t\bmod d}$, where $b_j$ corresponds to the window of $g$ at phase $j$.

Set $h=N/d=M/\gcd(M,d)$. In phase $j$ the field elements of the windows are a translate by $b_j$ of the coset $c\alpha^j\langle\alpha^d\rangle$ of size $h$. Its monic root polynomial is $(X+b_j)^h+c_j$ with $c_j=(c\alpha^j)^h$. Every nonzero field element occurs exactly once across these phases, so
$$
X^N+1=\prod_{j=0}^{d-1}\big((X+b_j)^h+c_j\big).
$$
Let $P(X)=\prod_{j=0}^{d-1}(X+b_j)$. The right side differs from $P(X)^h$ by a polynomial of degree at most $N-h$, because each term of the difference uses at least one constant $c_j$. If $P$ has a first nonleading term $aX^{d-\sigma}$, the coefficient of $X^{N-\sigma}$ in $P(X)^h$ is $ha=a$, since $h$ is odd. If $d<h$, then $0<\sigma\le d<h$ and $N-\sigma>0$, so the same coefficient must vanish in $X^N+1$. Therefore $P=X^d$, all $b_j=0$, and $g=0$. Then $M=N$, as required for an m-sequence.

The exclusion applies whenever $d^2<N$. If $r\le\lfloor n/2\rfloor$, the period bound for $g$ gives this inequality, including $d=1$ when $g=0$. A published bound for a degree-$n$ factor times a degree-$r$ factor uses $n\ge4r$. The argument here uses the complementary factor's order directly. [The minimal polynomials of modified de Bruijn sequences revisited, 2020](https://doi.org/10.1016/j.ffa.2020.101735)

There is a further restriction when $n<L<2n$. If $m$ is the least common multiple of the degrees occurring in the complementary factor, then $d\mid 2^m-1$ and $m\mid n$. If $m<n$, then $m\le n/2$ and $d^2<N$. Thus a candidate in this range requires $m=n$. For $n$ a prime power, the least common multiple of its proper divisors is proper. Every complementary degree is proper when $r<n$, proving the prime-power bound.

## Ideal-autocorrelation exclusion by Gauss periods

Assume balance and ideal autocorrelation. Every nonzero shift difference $s_t+s_{t+k}$ has weight $Q/2$ per $N$ positions. A proper period would divide $N$ and give an odd repetition factor greater than one in that weight, whereas $Q/2$ is a power of two. Consequently $M=N$ whenever $r<n$. In that range, $d<N$, and if $M<N$, shifting by $M$ would cancel the trace component and give a shift difference of period dividing $d$.

Continue with $r\le \lfloor n/4\rfloor$. If $d=1$, balance forces $g=0$ because the complement of the trace sequence has weight $Q/2-1$. Suppose $d>1$. It is odd, and $Q\ge d^4$. Put $H=\langle\alpha^d\rangle$ and let $\chi(x)=(-1)^{\operatorname{Tr}(cx)}$. For $j$ modulo $d$, define $\eta_j=\sum_{x\in \alpha^j H}\chi(x)$ and $u_j=(-1)^{g_j+g_{j+1}}$. For any shift $k\equiv1\pmod d$ with $1+\alpha^k\in\alpha^b H$, partitioning the correlation sum by $t\bmod d$ gives
$$
\sum_{j=0}^{d-1} u_j\eta_{j+b}=-1.
$$

Every $b$ occurs. In fact, for any two cosets $A,B$ of $H$ the number of $x$ with $x\in A$ and $1+x\in B$ is at least
$$
\frac{Q-2-3(d-1)-(d-1)(d-2)\sqrt Q}{d^2}.
$$
To see this, expand both coset indicators in the $d$ multiplicative characters of $\mathbb F_Q^\times/H$, and extend the characters by zero at zero, including the trivial character. The term for two trivial characters is $Q-2$. There are $2(d-1)$ terms with exactly one trivial character and $d-1$ terms with two nontrivial inverse characters. Each of these Jacobi sums has magnitude 1. The remaining $(d-1)(d-2)$ terms have magnitude $\sqrt Q$. The bound is positive for $\sqrt Q\ge d^2$, since $d^2-(d-1)(d-2)=3d-2$ and $(3d-2)d^2>3d-1$ for $d\ge3$. Take $A=\alpha H$ and $B=\alpha^bH$.

For completeness, the Jacobi-sum magnitudes follow from character orthogonality. For nontrivial multiplicative $\psi$, define $G(\psi)=\sum_{x\ne0}\psi(x)\chi(x)$. Expanding its squared magnitude and setting $x=zy$ shows $|G(\psi)|^2=Q$: the inner sum over $y\ne0$ is $Q-1$ at $z=1$ and $-1$ otherwise. Grouping pairs in $G(\psi)G(\rho)$ by their sum gives $G(\psi)G(\rho)=J(\psi,\rho)G(\psi\rho)$ when $\psi,\rho,\psi\rho$ are nontrivial, since the pairs with sum zero contribute zero. This gives the magnitude $\sqrt Q$. Exactly one trivial character leaves a sum of a nontrivial character over all nonzero elements except $1$, giving $-1$. For inverse nontrivial characters, the map $x\mapsto x/(1+x)$ bijects the field with $0,1$ removed with itself, giving $-1$ again.

The Fourier transform of $(\eta_j)$ on the cyclic group of order $d$ is nonzero at every frequency: at zero it is $-1$, and otherwise it is a Gauss sum for a nontrivial multiplicative character. Therefore the cyclic system $\sum_j u_j\eta_{j+b}=-1$ has a unique solution. The constant vector $u_j=1$ is a solution because $\sum_j\eta_j=-1$. It follows that $g_j=g_{j+1}$ for all $j$, so $g$ is constant and balance gives $g=0$.
