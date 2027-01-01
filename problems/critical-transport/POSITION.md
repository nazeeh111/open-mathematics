# Why the commuting strip calculation loses position

[Research assessment](HANDOFF.md) · [Exact certificate](src/position_obstruction.py) · [Working paper](output/pdf/strip-universality.pdf)

A strip calculation can add up all exits through an edge. Could we retain **which row** carried a boundary mark by attaching a factor $w$ to every subsequent row? Evaluation at $w=1$ forgets position. A derivative there would retain a first moment. Rotation interchanges the transfer direction and the direction along the boundary.

There is a specific obstruction. **At width four, the usual marked double row admits no differentiable commuting continuation of the kind below**, already to first order at $w=1$ for generic spectral parameter. The calculation allows arbitrary changes to the fused local tensor, including a new internal source. It makes no assertion about larger auxiliary spaces, position-dependent columns, other observables or approximate identities in the scaling limit.

## The finite question

Use the three spins $+1,0,-1$, with charge equal to their sum. Take four sites. Their charge-zero and charge-one spaces have dimensions 19 and 16. Work on their direct sum. Set $\lambda=\pi/8$, $z=e^{i\lambda}$, $s=z^2$ and $q=e^{i\delta}$. The spectral variable $q$ is independent of the position variable $w$.

Here are the local data explicitly, following [the marked double-row construction, sections 2.1–2.2](https://github.com/openai/math/blob/main/preprints/Uniform-marked-polygon-estimates-and-sharp-finite-bridge-moments-September-26-2026/main.pdf) at site rapidities $-\lambda/2$. We clear scalar denominators. Put $S_{jk}=2\sin(j\lambda+k\delta)=-z^4(z^jq^k-z^{-j}q^{-k})$. For $k=\pm1$ form a matrix $R_k$ with coefficients

$$
(a,h,v,c,d,e)=(S_{20}S_{2,-k},S_{20}S_{1k},S_{2,-k}S_{1k},
 S_{2,-k}S_{1,-k},S_{1k}S_{0k},S_{3k}S_{4k}).
$$

Use $c$ on $++$ and $--$, the two by two block with diagonal $v$ and off-diagonal $a$ on each pair $(\pm 0,0\pm)$, and the following block on $(+- ,00,-+)$.

$$
\begin{pmatrix}d&h/s&c+d/s^2\\ hs&e&h/s\\ c+ds^2&hs&d\end{pmatrix}.
$$

At each site apply $R_{-1}$ on the second auxiliary spin and site, then $R_1$ on the first auxiliary spin and site. This gives a single tensor $C$ with auxiliary dimension nine. Sweep the sites from right to left. On auxiliary pairs set

$$
K_k(0,0)=S_{3k},\qquad K_k(j,-j)=-s^jS_{0k}\quad(j=\pm1).
$$

Use the right column $r=K_1$, left row $l=K_{-1}^{\mathsf T}$ and right marker $m$ with $m(+,0)=m(0,+)=S_{32}$. Unspecified entries vanish. Transpose does not conjugate. Insert the marker using a formal scalar $\epsilon^2=0$. Take the unmarked contraction on each diagonal block and the coefficient of $\epsilon$ from charge zero to one.

$$
l C_1 C_2 C_3 C_4(r+\epsilon m)
\quad\longrightarrow\quad
T(q)=\begin{pmatrix}F&0\\W&V\end{pmatrix}.
$$

At $q=1$ denote the diagonal blocks by $E,U$. Split the lower-left block into $Y_A,Y_B$ by retaining only $(+,0)$ or $(0,+)$ in the marker. The second auxiliary row acts first. Its mark has one more row to traverse. Each subsequent double row in charge one contributes two. Hence the position-generating matrix and its value at one are

$$
P(w)=\begin{pmatrix}E&0\\Y_A+wY_B&w^2U\end{pmatrix},
\qquad P=P(1)=T(1).
$$

For instance the lower-left block of $P(w)^n$ is the sum of $w^{2j}U^j(Y_A+wY_B)E^{n-1-j}$ for $0\le j<n$. This equation defines precisely the position statistic being tested.

**Allowed continuation.** Require the auxiliary transfer at $w=1$ to have the above local data at $q$. Use the same tensor at all four sites. With $t=w-1$, allow the first variations

$$
 C+t(H_0+\epsilon H_1),\qquad r+\epsilon m+t(\dot r+\epsilon\dot m),
 \qquad l+t(\dot l+\epsilon\dot n).
$$

Here $H_0$ preserves charge, $H_1$ raises it by one. The four cap variations have support on pair charges $0,1,0,-1$ respectively. This includes changes that need not split into two single rows. There are $141+126+3+2+3+2=277$ independent coordinates $x$. They may depend freely on $q$. A scalar choice of normalization of the tensors has no effect when nonzero, since it just changes coordinates and multiplies the commutator by a scalar.

## Proof by two rank bounds

Let $Jx$ be the resulting transfer derivative. An explicit control is to multiply both physical markers by the same factor $w$, without changing $U$. Multiplying the auxiliary marker by $w$ then preserves commutation exactly, since only the lower-left block of the commutator changes, by an overall factor $w$. Position dependence asks for more. Differentiating commutation gives the necessary system

$$
 Mx=[P,Jx]=[T(q),P'(1)]=b,\qquad [A,B]=AB-BA.
$$

The diagonal and lower-left blocks give $19^2+16^2+16\cdot19=921$ scalar equations. Work first at $q_*=(24+7i)/25$.

1. **Upper bound over the complex numbers.** The unweighted identity $[P,T(q)]=0$ is checked exactly below. Change the auxiliary basis by $I+t(X_0+\epsilon X_1)$ and its inverse on the opposite legs, including the caps. This gives 19 charge-preserving and 16 charge-raising directions with $Jx=0$. Two more directions rescale $C$ or $l$, giving multiples of $T(q)$. The last direction differentiates the local data in $q$. Its commutator vanishes by differentiating the unweighted identity. All 38 directions are independent by the minor test below. Thus $\operatorname{rank} M\le239$.
2. **Lower bounds by reduction.** Entries lie in the cyclotomic field $\mathbb Q(z)$. Reduce at the given roots of $z^8+1$. All denominators are units there. Each nonzero minor after reduction witnesses a nonzero minor before reduction. For the spectral derivative use $(f(q+p)-f(q))/p\bmod p$ with both values evaluated modulo $p^2$ and the lift of $z$ held fixed. This is exact for Laurent polynomials at units.

| Prime $p$ | $z$ | $q_*$ | Kernel directions | $M$ | $[M\mid b]$ |
|---:|---:|---:|---:|---:|---:|
| 193 | 3 | 124 | 38 | 239 | 240 |
| 241 | 44 | 96 | 38 | 239 | 240 |

The last three columns are ranks. Together the bounds force complex ranks 239 and 240. **The upper bound is essential.** Inconsistency modulo a prime alone would not prove inconsistency over the complex numbers. The two witnessing minors for independence and augmented rank are nonzero Laurent polynomials in $q$. Off their finite zero sets in $\mathbb C^\times$ the same contradiction holds. The statement is generic and does not include every exceptional parameter.

## Checking the unweighted identity without a commutation theorem

Each entry of $[P,T(q)]$ lies in $\mathbb Z[z]/(z^8+1)$ with Laurent powers of $q$ between $-19$ and $19$. The eight single-site gates contribute at most 16 to the degree and the caps at most three. In the sum of absolute coefficients, each row of a gate has norm at most 16, the left cap at most six and the largest right entry at most two. The two right supports are disjoint. Even including both input sectors, a transfer row has norm at most $6\cdot16^8\cdot2$ by submultiplicativity. Each reduced coefficient in the commutator is therefore bounded by $2(6\cdot16^8\cdot2)^2$.

Put $D=2^{80}$. Substitute $z=D$ modulo $D^8+1$. Multiply conceptually by $q^{19}$ to obtain degree at most 38. At $q=1,\ldots,39$ the program checks zero. These values and all nonzero differences are units modulo $D^8+1$, as verified with integer gcd. The Vandermonde matrix is therefore invertible over this ring. Each coefficient in $q$ vanishes modulo $D^8+1$. Its representative $\sum_{j=0}^7 a_jD^j$ has $|a_j|<D/2$ by the bound above, so its absolute value is less than the modulus. It must be zero as an integer. Reduction successively modulo $D$ gives $a_j=0$ for every $j$. This proves the required identity, including its derivative.

Run `python3 -B src/position_obstruction.py` from the project root. The program contracts prefixes and suffixes for every pair of spin words, inserts each legal derivative at each site and adds the cap derivatives. It checks the unweighted identity, kernel vectors and both ranks using only Python integers. No statistical sampling or floating-point tolerance enters.
