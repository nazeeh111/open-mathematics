# Distance from a trace sequence

Let $q=2^n$, let $K=\mathbb F_q$, and fix any primitive element $\alpha$. Identify
position $i$ with $x=\alpha^i$. Any order-$n$ m-sequence in its own primitive
coordinate has sign $A(x)=\psi(x)$, where $\psi(x)=(-1)^{\mathrm{Tr}(a x)}$
for some $a\ne0$. This is the usual trace representation of an LFSR. For the
linear-functional formulation take the state space $K$ with advance
$m_\alpha$, and use nondegeneracy of the trace pairing to represent the
output functional. Changing $a$ accounts for cyclic phase.

**Proposition.** Suppose $B$ has the same weight as $A$ and all its nonzero-lag
periodic autocorrelations are $-1$. Its Hamming distance $d$ from $A$ is zero or
at least $(\sqrt3-1)\sqrt q/2$. This applies to every punctured candidate with ideal autocorrelation since
exactly $q/2$ nonzero $n$-words start with one.

**Proof.** Put $E=\{x\in K^*:A(x)\ne B(x)\}$. Equal weight gives
$\sum_{x\in E}A(x)=0$. Write
$$F(c)=\sum_{x\in E}A(x)\psi(cx),\qquad
H(c)=\sum_{x\in E,\,cx\in E}A(x)A(cx).$$
For $c\ne1$, $\sum_{x\ne0}A(x)A(cx)=-1$ by additive character
orthogonality. At $c=1$ both autocorrelations are $q-1$. Substitute
$B(x)=A(x)(1-2\mathbf1_E(x))$ in this equality for every $c\ne0$ to get
$$F(c)+F(c^{-1})=2H(c).$$
Orthogonality on $K$ gives $\sum_{c\in K}F(c)^2=q d$ and $F(0)=0$.
In the mixed inner product each ordered $x,y\in E$ contributes
$A(x)A(y)\sum_{c\ne0}\psi(cx+y/c)$, whose absolute value is at most
$2\sqrt q$ by the Weil bound on Kloosterman sums. Both coefficients are nonzero. The substitution $u=axc$ puts this in the standard form with trace argument $u+a^2xy/u$. Thus the squared norm of the left side, summed over $K^*$, is at
least $2qd-4\sqrt q\,d^2$. For the right side put $r_c=|E\cap c^{-1}E|$.
We have $|H(c)|\le r_c\le d$ and $\sum_c r_c=d^2$, counting each ordered
pair once. The squared norm is at most $4d^3$. For $d>0$ the resulting quadratic
inequality gives the stated bound. $\square$

The estimate excludes sparse edits of *every* phase and primitive recurrence.
The missing global step would have to constrain a candidate at larger distance.
The window condition enters the estimate only through the weight.

References: [Goresky and Klapper, Chapter 10, §10.1](https://www.math.ias.edu/~goresky/pdf/algebraic0.pdf);
[K. Conrad, Theorems 1 and 2, including the even characteristic case](https://kconrad.math.uconn.edu/articles/kloosterman.pdf).
