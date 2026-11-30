# The Breuer–Hall relaxation for ququart triples

Let $P_i$ project onto the three orthogonal maximally entangled states on $\mathbb C^4\otimes\mathbb C^4$. Their canonical perfect PPT measurement is
$$
M_i=\frac{I+2P_i-P_j-P_k}{3},\qquad \{i,j,k\}=\{0,1,2\}.
$$
The effects are positive and sum to the identity, and their restrictions to the span of the hypotheses give the three orthogonal projectors. To see PPT directly, each $4P_l^{\Gamma_B}$ is a Hermitian involution. Thus $3M_i^{\Gamma_B}\succeq (1-2/4-1/4-1/4)I=0$. [Nathanson](https://arxiv.org/abs/1310.4220)

**Proposition.** The same effects satisfy the Breuer–Hall positive-map constraints for every skew-symmetric contraction on either local factor. Consequently, adding this entire family of constraints to the PPT discrimination problem cannot certify any ququart triple as indistinguishable by separable measurements.

For a skew-symmetric contraction $J$, the map is $\Phi_J(X)=\operatorname{tr}(X)I-X-JX^TJ^*$. For a unit vector $x$, the vectors $x$ and $J\bar x$ are orthogonal and $\|J\bar x\|\le1$, so $\Phi_J(xx^*)$ is positive. This proves positivity of the map, which makes the constraints necessary for separable effects. [Breuer](https://arxiv.org/abs/quant-ph/0605036)

First take $J$ unitary. Write $\lvert X\rangle=\sum_a\lvert a\rangle\otimes X\lvert a\rangle$. For the unitary $U_l$ specifying the $l$th hypothesis, $\psi_l=\lvert U_l\rangle/2$. Let $F$ be the swap and set
$$
R_l=4(I\otimes J)P_l^{\Gamma_B}(I\otimes J^*)
   =(I\otimes T_l)F(I\otimes T_l^*),\qquad T_l=J\bar U_l.
$$
In this vectorization convention $F\lvert X\rangle=\lvert X^T\rangle$, and consequently
$$
(I\otimes T_l)F(I\otimes T_l^*)\lvert X\rangle
   =\lvert T_l X^T\bar T_l\rangle.
$$
Taking $X=U_l$ gives $T_l U_l^T\bar T_l=J\bar J U_l=-U_l$, where unitarity and skew symmetry imply $J\bar J=-I$. Thus the $-1$ eigenspace of the Hermitian involution $R_l$ contains $\psi_l$. It follows that
$$
-\tfrac14 I\preceq B_l:=P_l+\tfrac14R_l\preceq\tfrac34 I.
$$
Indeed $B_l$ acts as $3/4$ on $\psi_l$, and on its orthogonal complement it acts as $R_l/4$.

Each $P_l$ has Alice marginal $I_4/4$. In the following expression the identity is on the full bipartite space:
$$
3(\operatorname{id}\otimes\Phi_J)(M_i)
  =2I-2B_i+B_j+B_k
  \succeq \bigl(2-2(3/4)-1/4-1/4\bigr)I
  =0.
$$
Swapping the two local factors replaces each $U_l$ by $U_l^T$, which is still unitary, and turns the same calculation into $3(\Phi_J\otimes\operatorname{id})(M_i)\succeq0$. This proves the assertion for skew unitaries.

To extend it to a skew contraction $J$, write $J$ as a convex combination of skew unitaries in a common orthonormal basis. For completeness, the antilinear operator $L(v)=J\bar v$ satisfies $L^2=-JJ^*$. If $v$ is a unit eigenvector of $JJ^*$ with positive eigenvalue $s^2$, then $w=Lv/s$ is a unit vector orthogonal to $v$ and $Lw=-sv$. For the norm claim, $J^*J=\overline{JJ^*}$ by skew symmetry. The orthogonal complement of the pair is $L$-invariant because $\langle a,Lb\rangle=-\langle b,La\rangle$. Repeating the construction splits $L$ into orthogonal two-dimensional blocks with parameters $s\in[0,1]$, pairing any remaining zero directions. Replace each parameter independently by a sign of mean $s$ to obtain skew unitaries $J_\omega$ whose expectation is $J$. Then
$$
\Phi_J(X)=\mathbb E\,\Phi_{J_\omega}(X)
  +\mathbb E\,(J_\omega-J)X^T(J_\omega-J)^* .
$$
On a PPT effect, the last term acts by positive conjugations of its partial transpose. The preceding skew-unitary result handles the first term, which completes the proof.

The argument uses the unfiltered Breuer–Hall maps. It gives feasibility of this positive-map relaxation and leaves the separability of the displayed effects and unrestricted LOCC discrimination open.

## Strict positivity for simple relative spectra

For a skew unitary $J$, a vector in the kernel of the displayed positive lower bound must saturate all three operator inequalities. The upper eigenspace of $B_i$ is the line of $\psi_i$. Since $\psi_i$ is orthogonal to $\psi_j$ and $\psi_k$, kernel membership requires $R_j\psi_i=R_k\psi_i=-\psi_i$.

To interpret one of these equalities, normalize $U_i=I$ by a local unitary on Alice. This replaces every $U_l$ by $U_lU_i^*$ and leaves the map on Bob unchanged. With $U_i=I$, the equality $R_j\psi_i=-\psi_i$ means
$$
(J\bar U_j)(\bar J U_j)=-I
\quad\Longleftrightarrow\quad
J\bar U_jJ^*=U_j^*.
$$
Write $\Theta v=J\bar v$. If $U_jv=\lambda v$, then $U_j^*\Theta v=\bar\lambda\,\Theta v$, so $\Theta$ preserves the $\lambda$ eigenspace of $U_j$. Because $\Theta^2=-I$, every invariant eigenspace has even complex dimension. In particular, a simple relative spectrum for either excluded hypothesis makes $(\operatorname{id}\otimes\Phi_J)(M_i)$ positive definite for every skew unitary $J$. The same criterion holds on Alice by the factor swap.

The smallest eigenvalue has a uniform positive lower bound over the compact set of skew unitaries in this case. The convex decomposition above extends that bound to skew contractions. Continuity and compactness then also preserve positivity for all skew contractions when an input filter on the tested factor is sufficiently close to the identity.
