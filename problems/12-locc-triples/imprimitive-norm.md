# A feasible imprimitive graph effect gives a one-way protocol

For simple $W$ in the [imprimitive normal form](imprimitive-graph.md), allowing mixed qubit densities in a first effect on an isotropic graph succeeds exactly when a pure density succeeds. This closes the previously undecided strict-contraction case. Other first measurements can still use feedback.

Write $z,w,\xi\in\mathbb C$ and consider the real-linear map
$$
F(z,w)=(A z+B\bar w,\ C z+D w),\qquad
|A|^2+|B|^2=|C|^2+|D|^2=1.
$$
For any real $k$, put $L_\pm z=z\pm2ik\operatorname{Re}z$. If $F$ is invertible as a real map, define
$$
\mathcal T\xi=F^{-1}(L_-C\xi,\ L_+A\xi).
$$

**Claim.** $\|\mathcal T\|_{\mathbb R^2\to\mathbb R^4}\ge1$. In the graph problem this is $\lambda_{\max}(T_E^{\mathsf T}T_E)\ge1$, with $k=\cot\theta$.

## Passage from the four quaternion rows

Write quaternions as $z+w\mathbf j$, with $z,w$ complex in the $1,\mathbf i$ plane. Let the first and second rows of $M_0$ be the unit quaternions $a_0+b_0\mathbf j$ and $c_0+d_0\mathbf j$. The third row is the first multiplied on the right by $e^{\mathbf i\theta}$, and the fourth is the second multiplied on the left by $e^{-\mathbf i\theta}$. For $A=\bar a_0,B=b_0,C=\bar c_0,D=\bar d_0$, set $(f_1,f_2)=F(z,w)$. The four real row products are $\Re f_1,\Re f_2,\Re(e^{-i\theta}f_1),\Re(e^{i\theta}f_2)$. Invertibility of $M_0$ requires $\sin\theta\ne0$. Apply the signed swap of the [graph equations](imprimitive-graph.md) to the rows at $(\xi,0)$ and recover real and imaginary parts from the two measurements of each $f_j$. The resulting pair is $(L_- C\xi,L_+ A\xi)$ with $k=\cot\theta$. Thus the operator here has precisely the singular values of $T_E$.

## Gauges and the contraction test

Apply a common unit-modulus change of coordinates to $z$ and the input $\xi$ so that the coefficient $A$ becomes a real nonnegative $a$. Concretely, write $z=\zeta z'$, $\xi=\zeta \xi'$, with $A\zeta=|A|$ if $A\ne0$, and $\zeta=1$ if $A=0$. The coefficient $C$ changes to $C\zeta$, so the arguments to $L_\pm$ are unchanged by this coordinate substitution. Independently write $w=\eta w'$ with $D\eta=|D|$ if $D\ne0$, and $\eta=1$ if $D=0$. This replaces $B$ by $B\bar\eta$. The changes are isometric and preserve the row norm constraints and invertibility. Drop primes and write
$$
A=a,\qquad C=c+ie,\qquad B=b+if,\qquad D=d,\qquad
g^2=c^2+e^2,\qquad \beta^2=b^2+f^2.
$$
Thus $a,d\ge0$, $a^2+\beta^2=d^2+g^2=1$. No restriction is put on $c$ or $e$; $C=0$ is allowed. The argument below applies to every real $k$.

Let $G$ be the map $\xi\mapsto (L_-C\xi,L_+a\xi)$, with real matrices used for both $F$ and $G$. Strict contraction of $F^{-1}G$ is equivalent to positive definiteness of
$$
Q=FF^{\mathsf T}-GG^{\mathsf T},
$$
by congruence with $F^{-1}$. Use output row order (real part of first and second complex coordinates, imaginary part of first and second). In this order write $Q=\begin{pmatrix}P&N\\N^{\mathsf T}&J_1\end{pmatrix}$. With
$$
s=2a(e-kc),\qquad t=df,\qquad u=2kg^2,\qquad v=2ka^2,
$$
direct expansion gives
$$
P=\begin{pmatrix}d^2&bd\\bd&\beta^2\end{pmatrix},\quad
N=\begin{pmatrix}u&t+s\\t-s&-v\end{pmatrix},\quad
J_1=\begin{pmatrix}d^2-4k^2g^2&-bd-2ks\\-bd-2ks&\beta^2-4k^2a^2\end{pmatrix}.
$$
For clarity, on a dual output vector $(x_1+iy_1,x_2+iy_2)$, the two complex coordinates of $F^{\mathsf T}$ are
$$
\bigl(a x_1+c x_2+e y_2+i(a y_1+c y_2-e x_2),\
b x_1+d x_2+f y_1+i(f x_1-b y_1+d y_2)\bigr),
$$
whereas the complex coordinate of $G^{\mathsf T}$ is
$$
c x_1+a x_2+(e-2kc)y_1+2ka y_2+i(-e x_1+(c+2ke)y_1+a y_2).
$$
These formulas give the blocks above using the two row norm constraints. Since $\det P=d^2f^2=t^2$, when $t=0$ the principal block is singular and $Q$ cannot be positive definite. This handles $d=0$, $B=0$, and all remaining cases with $f=0$.

## A two-dimensional test subspace

Assume $t\ne0$, so $d,\beta>0$. Put $J=\operatorname{diag}(1,-1)$ and $N_0=\begin{pmatrix}0&t\\t&0\end{pmatrix}$. One has
$$
P^{-1}N_0=\frac1t\begin{pmatrix}-bd&\beta^2\\d^2&-bd\end{pmatrix},
\qquad N_0^{\mathsf T}P^{-1}N_0=JPJ.
$$
Test $Q$ on the vectors $(-P^{-1}N_0 w,w)$, where now $w\in\mathbb R^2$ is just a parameter for the test subspace. The restriction is
$$
R=J_1-JPJ-(P^{-1}N_0)^{\mathsf T}(N-N_0)-(N-N_0)^{\mathsf T}P^{-1}N_0.
$$
Rescale by congruence with $\operatorname{diag}(1/d,1/\beta)$ and denote the resulting two-by-two matrix by $\widetilde R$. Define the finite real scalars
$$
\alpha=u/d^2,\quad \gamma=v/\beta^2,\quad
X_0=\alpha+\gamma,\quad Y_0=\alpha-\gamma,\quad
\sigma=s/t,\quad h=b/f,\quad \chi=f/\beta .
$$
In particular $kX_0=2k^2(g^2/d^2+a^2/\beta^2)\ge0$ and $\chi^2(1+h^2)=1$. Write $\widetilde R=\begin{pmatrix}m+\ell&r\\r&m-\ell\end{pmatrix}$. Multiplication gives
$$
m=-kX_0+hY_0,\qquad
\ell=-kY_0+hX_0+2\sigma,\qquad
r=-2k\chi\sigma-Y_0/\chi.
$$
If $m\le0$, $\widetilde R$ is already not positive definite. If $m>0$, then $hY_0>kX_0\ge0$, so $Y_0\ne0$. Set
$$
H=|h|,\qquad q=kX_0/|Y_0|\in[0,H),\qquad
S=\sqrt{1+k^2\chi^2}.
$$
The $\sigma$-terms cancel in $r+k\chi\ell$. Since $h$ and $Y_0$ have the same sign,
$$
|r+k\chi\ell|
=\frac{|Y_0|}{|\chi|}\bigl(S^2-\chi^2 Hq\bigr).
$$
The expression in parentheses is positive, because $S\ge1>|\chi|H$ and $0\le q<H$. By Cauchy–Schwarz,
$$
\sqrt{\ell^2+r^2}\ \ge\ \frac{|r+k\chi\ell|}{S}
\ >\ |Y_0|(H-q)=m .
$$
The strict inequality follows from the factorization
$$
S^2-\chi^2Hq-|\chi|S(H-q)
=(S-|\chi|H)(S+|\chi|q)>0.
$$
Thus the smaller eigenvalue of $\widetilde R$ is negative in this case. In all cases $Q$ is not positive definite, so $\mathcal T$ cannot be a strict contraction.

The symbols $X_0,Y_0$ denote scalar sums and differences of $\alpha,\gamma$. They are unrelated to the input $\xi$ or the four real coordinates $x_1,x_2,y_1,y_2$ used to derive the blocks.

## Consequence for the graph criterion

For invertible $M_0$, graph feasibility is the lower eigenvalue condition $\lambda_{\min}(T_E^{\mathsf T}T_E)\le1$. The proved upper eigenvalue inequality then forces a unit input with output norm exactly one. For simple $W$, the pure-state and endpoint recovery in the graph criterion gives a hollow ray. Thus feasibility of the specified graph instrument is equivalent to one-way feasibility under those hypotheses. The norm inequality itself uses only the two unit row constraints and invertibility. It does not use simple spectrum, and it allows $k=0$.

The [exact polynomial checker](check_imprimitive_norm.py) verifies the block and restriction identities using rational coefficients and the two row norm constraints. Run `python3 check_imprimitive_norm.py` from this directory. The [Lean certificate](lean/GraphNorm.lean) verifies the final factorization and strict scalar inequality, including its squared form. The matrix reduction and operational implications are proved above.
