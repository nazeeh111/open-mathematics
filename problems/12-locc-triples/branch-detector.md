# The first detector index for a qubit–ququart branch

Suppose the three normalized branch states have coefficient matrices $T_i/\sqrt2$, where $T_i:\mathbb C^2\to\mathbb C^4$ are Hilbert–Schmidt orthogonal isometries. This is the ensemble obtained when a rank-two projective outcome on a ququart maximally entangled triple preserves all three orthogonalities.

## Exact formula

For detector matrices $G_i$, put $L=\frac1{\sqrt2}\sum_iT_i\otimes G_i$. Write $\beta$ for the supremum of $\|L\|_{\rm op}^2/\sum_i\|G_i\|_{\rm op}^2$, with arbitrary common rectangular auxiliary shape and nonzero denominator. Then
$$
\beta=\frac12\max_{\substack{R\succeq0,\,\operatorname{tr}R=1\\
                           S\succeq0,\,\operatorname{tr}S=1}}
                   \sum_i\|\sqrt R\,T_i\sqrt S\|_1^2 ,
\qquad R\in M_4,\quad S\in M_2 .
$$
Indeed, test the operator norm of $L$ on a pair of unit vectors in $\mathbb C^4\otimes\mathbb C^{n_{\mathrm L}}$ and $\mathbb C^2\otimes\mathbb C^{n_{\mathrm R}}$. Reshape these vectors as matrices $X:\mathbb C^4\to\mathbb C^{n_{\mathrm L}}$ and $Y:\mathbb C^2\to\mathbb C^{n_{\mathrm R}}$. The resulting scalar pairing with $G_i$ has Frobenius dual matrix $X\bar T_iY^*/\sqrt2$. Maximizing over the squared sum of the operator norms of the $G_i$ gives the squared sum of the nuclear norms of these dual matrices. In the polar decompositions of $X,Y$, the outer partial isometries preserve the nonzero singular values. Complex conjugation then permits $R=\overline{X^*X}$ and $S=\overline{Y^*Y}$. Conversely every such density pair occurs by taking $n_{\mathrm L}=4$ and $n_{\mathrm R}=2$. The supremum is therefore a maximum over compact density spaces. This is the first-index specialization of the [dual detector formulation](detector-test.md).

For a fixed $R$, put
$$
A_i=T_i^*RT_i,\qquad K=\sum_i A_i,\qquad D=\sum_i\sqrt{\det A_i}.
$$
The two singular values of $\sqrt R\,T_i\sqrt S$ give
$$
\|\sqrt R\,T_i\sqrt S\|_1^2
  =\operatorname{tr}(SA_i)+2\sqrt{\det S}\sqrt{\det A_i}.
$$
Write $S=(I+s\cdot\sigma)/2$ and $K=k_0I+k\cdot\sigma$, with $\sigma$ the three Pauli matrices. The maximization over $s$ is that of $k_0+k\cdot s+D\sqrt{1-\|s\|^2}$. Since $D\ge0$, its value is $k_0+\sqrt{\|k\|^2+D^2}$. Thus
$$
\boxed{\displaystyle
\beta=\max_{R\succeq0,\,\operatorname{tr}R=1}
 \left[\frac{\operatorname{tr}K}{4}
   +\frac12\sqrt{\frac{(\lambda_{\max}K-\lambda_{\min}K)^2}{4}+D^2}\right].}
$$
Equivalently, the first-index obstruction is absent exactly when every density $R$ satisfies both $K\preceq2I$ and $D\le\sqrt{\det(2I-K)}$. A violation of $K\preceq2I$ already gives a score above one by taking $S$ pure. With $K\preceq2I$, rearranging and squaring the boxed inequality gives the determinant comparison.

## A first-index violation also excludes PPT discrimination

This implication holds for any orthogonal pure target hypotheses $\psi_i$ with normalized coefficient matrices $B_i$. Suppose rectangular $G_i$ of common shape $n_{\rm L}$-by-$n_{\rm R}$ give
$$
\left\|\sum_iB_i\otimes G_i\right\|_{\rm op}^2
   >\sum_i\|G_i\|_{\rm op}^2 .
$$
Set $r_i=\|G_i\|_{\rm op}$ and $k=n_{\rm L}+n_{\rm R}$. For $r_i>0$, the contraction $C_i=G_i/r_i$ is the upper-left rectangular block of the unitary
$$
V_i=\begin{pmatrix}
 C_i & (I_{n_{\rm L}}-C_iC_i^*)^{1/2}\\
 (I_{n_{\rm R}}-C_i^*C_i)^{1/2} & -C_i^*
\end{pmatrix}.
$$
The block identity follows by singular value decomposition. Use any unitary when $r_i=0$. Replacing each $G_i$ by $r_iV_i$ preserves its norm, and the original sum is a compression of the enlarged sum to a common set of rows and columns. Thus the strict violation persists. Choose maximally entangled detectors $D_i$ with normalized coefficients $V_i/\sqrt{k}$ and priors $p_i=r_i^2/\sum_jr_j^2$. The normalized coherent input $\Psi=\sum_i\sqrt{p_i}\,\psi_i\otimes D_i$ has largest squared Schmidt coefficient $\lambda_1(\Psi)>1/k$.

If a perfect PPT POVM $(M_i)$ existed, put $Z=\sum_i M_i\otimes|D_i\rangle\langle D_i|$, grouping the target and auxiliary factors by laboratory. Positivity and perfect discrimination give $Z\Psi=\Psi$, hence $Z\succeq|\Psi\rangle\langle\Psi|$. Under partial transpose on the second laboratory, the detector projectors satisfy $(|D_i\rangle\langle D_i|)^\Gamma\preceq I/k$. Since $M_i^\Gamma\succeq0$ and $\sum_iM_i^\Gamma=I$, it follows that $Z^\Gamma\preceq I/k$. Take a pair of Schmidt vectors $a,b$ for the largest coefficient of $\Psi$. Partial transpose on their product expectation gives
$$
\lambda_1(\Psi)\le\langle a,b|Z|a,b\rangle
               =\langle a,\bar b|Z^\Gamma|a,\bar b\rangle
               \le 1/k ,
$$
a contradiction. Thus a strict first-index violation excludes a perfect PPT measurement. The argument concerns the first Schmidt index.

There is also a quantitative form. For an arbitrary PPT POVM with $m\ge2$ guesses, retain $Z$ as above and let $\epsilon_p$ be its target discrimination error with priors $p_i$. Since
$$
I-Z=\sum_i M_i\otimes(I-|D_i\rangle\langle D_i|),
$$
the $i$th contribution to $\langle\Psi|(I-Z)|\Psi\rangle$ is the squared norm of a sum of at most $m-1$ wrong-label vectors, obtained by applying $\sqrt{M_i}\otimes(I-|D_i\rangle\langle D_i|)$. Cauchy–Schwarz gives $\langle\Psi|(I-Z)|\Psi\rangle\le(m-1)\epsilon_p$. Also $0\preceq Z\preceq I$ and the top Schmidt product vector $u=a\otimes b$ obeys $\langle u|Z|u\rangle\le1/k$ as before. Applying Cauchy–Schwarz separately to $\langle u|Z|\Psi\rangle$ and $\langle u|(I-Z)|\Psi\rangle$ gives
$$
\sqrt{\lambda_1(\Psi)}\le\frac1{\sqrt k}+\sqrt{(m-1)\epsilon_p}.
$$
For $\lambda_1(\Psi)>1/k$ this yields $\epsilon_p\ge(\sqrt{\lambda_1(\Psi)}-1/\sqrt k)^2/(m-1)$.

## Saturating the marginal bound

Put $P_i=T_iT_i^*$ and $\alpha=\|\sum_iP_i\|_{\rm op}/2$. For $A_i\ne0$, the fidelity expression obeys $\|\sqrt{A_i}\sqrt S\|_1^2\le\operatorname{tr}A_i$, with equality exactly when $S=A_i/\operatorname{tr}A_i$. To see this, use the unitary variational formula for the nuclear norm and Frobenius Cauchy–Schwarz. Equality makes the two Frobenius factors proportional and, on taking their squared moduli, gives $A_i=\operatorname{tr}(A_i)S$. A zero $A_i$ contributes zero for every $S$.

It follows that $\beta\le\alpha$, with equality exactly when some $R$ supported on the top eigenspace of $\sum_iP_i$ makes its nonzero $A_i$ proportional to a common density. If that eigenspace is a line with unit vector $b$, this means that the nonzero $T_i^*b$ are collinear.

For a [quaternionic branch](spin-branch.md), any top quaternionic eigenline $Q$ of $\sum_iP_i$ gives such an $R=P_Q/2$. Each $T_i^*P_QT_i$ is a scalar $t_i I_2$ because it is Hermitian and quaternionic on a single line. Hence $\beta=\alpha=(3+\|\sum_i n_i\|)/4$, where $n_i$ are the five-dimensional Bloch vectors of the supports. The first index excludes perfect PPT discrimination if $\alpha>1$. If $\alpha\le1$, the [all-rank bound](detector-bound.md) excludes any pure-detector violation on that branch.

## Quantitative bound with Bell detectors

Let $D_i$ be normalized two-qubit Bell detector coefficient matrices, so $\|D_i\|_{\rm op}=1/\sqrt2$. For priors $p_i$ form the normalized coherent input with coefficient matrix
$$
\Omega=\frac1{\sqrt2}\sum_i\sqrt{p_i}\,T_i\otimes D_i
$$
and let $\lambda_1(\Omega)=\|\Omega\|_{\rm op}^2$. Refine an arbitrary three-label separable POVM on the target states into rank-one product bras $k$, retaining their guesses $g(k)$. Absorb the effect weights into the bras and set $c_{ki}$ to be the amplitude of the $i$th target at row $k$, multiplied by $\sqrt{p_i}$. Thus the prior-weighted discrimination error is $\epsilon_p=\sum_k\sum_{i\ne g(k)}|c_{ki}|^2$, while $\sum_k|c_{k,g(k)}|^2=1-\epsilon_p$. The $k$th unnormalized detector output has coefficient matrix $\sum_i c_{ki}D_i$. Because a separable operation obeys pure-to-ensemble majorization, even when its outcomes are imperfect,
$$
\begin{aligned}
\sqrt{2\lambda_1(\Omega)}
 &\le \left(\sum_k\left(\sum_i|c_{ki}|\right)^2\right)^{1/2}\\
 &\le \left(\sum_k\left(|c_{k,g(k)}|
       +\sqrt{2\sum_{i\ne g(k)}|c_{ki}|^2}\right)^2\right)^{1/2}\\
 &\le \sqrt{1-\epsilon_p}+\sqrt{2\epsilon_p}.
\end{aligned}
$$
The first inequality uses the triangle inequality for the output operator norms. The second uses Cauchy–Schwarz on the two wrong labels, and the last is Minkowski's inequality over rows. The product bras act trivially on the auxiliary systems, so the corresponding refined operation is separable across the enlarged laboratories. [Gheorghiu and Griffiths](https://arxiv.org/abs/0807.2360)

For a quaternionic branch choose the top line $Q$ as above. The saturating Bell detectors of the [quaternionic construction](spin-branch.md#the-detector-and-the-error-gap) use $p_i=t_i/\sum_j t_j=t_i/(2\alpha)$, so $p_i\le1/(2\alpha)$ and $2\lambda_1(\Omega)=\alpha$. For $1<\alpha\le3/2$, the inequality implies
$$
\epsilon_p\ge
\left(\frac{\sqrt{2\alpha}-\sqrt{3-\alpha}}{3}\right)^2.
$$
This is the square of the second coordinate at the first intersection of the unit quarter-circle $(\sqrt{1-\epsilon_p},\sqrt{\epsilon_p})$ with the line $x+\sqrt2\,y=\sqrt\alpha$. The bound holds also past the point where the left-to-right payoff on that circle begins to decrease. In particular the simpler estimate $\epsilon_p\ge(\sqrt\alpha-1)^2/2$ follows by dropping $\sqrt{1-\epsilon_p}$ to its upper bound one.

For the equal-prior error $\epsilon_{\rm eq}$ of the same measurement, $\epsilon_p\le3(\max_i p_i)\epsilon_{\rm eq}$. Hence
$$
\epsilon_{\rm eq}\ge \frac{2\alpha}{3}
\left(\frac{\sqrt{2\alpha}-\sqrt{3-\alpha}}{3}\right)^2
\ge \frac{\alpha}{3}(\sqrt\alpha-1)^2 .
$$
The [rational quaternionic fixture](spin-branch.md#an-exact-obstruction-for-all-effects-supported-on-a-quaternionic-line) verifies $\alpha>(3+\sqrt{5/4})/4>1.02925>(1+29/2000)^2$ for every orthogonality-preserving quaternionic first projector in either initiating direction. The simpler error estimate therefore gives the uniform explicit gap
$$
\epsilon_{\rm eq}>\frac{1}{3}\left(\frac{29}{2000}\right)^2
=\frac{841}{12\,000\,000}>\frac{7}{100\,000}.
$$
The quantitative PPT bound above, applied to the same $m=3$, $k=2$ Bell detectors with $2\lambda_1(\Psi)=\alpha$, gives $\epsilon_p\ge(\sqrt\alpha-1)^2/4$. Using the same prior comparison and exact fixture inequality yields $\epsilon_{\rm eq}>7/200\,000$ even under PPT continuation.

These explicit constants are for the normalized branches of orthogonality-preserving quaternionic projectors. The first-outcome probabilities of such projectors are independent of the original label. The bounds therefore also apply to the overall equal-prior error of a first projective measurement in this class followed by the corresponding type of continuation. Non-orthogonality-preserving effects and general first measurements are outside this explicit estimate.
