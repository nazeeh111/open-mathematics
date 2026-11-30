# A common flag and a simultaneous local reduction

**Theorem.** For any three orthogonal maximally entangled states in local dimension four, both parties can perform binary local measurements such that every joint outcome has the same positive probability for all three labels, preserves their mutual orthogonality, and leaves local ranks at most three on both sides. The measurements can be performed simultaneously. This is a first reduction, not a discrimination protocol for the remaining three states.

Write the states as $|\psi_i\rangle=(I\otimes U_i)|\Phi_4\rangle$, where $\operatorname{tr}(U_i^*U_j)=0$ for $i\ne j$. The argument starts with a statement that does not require unitarity or orthogonality.

## A flag for three invertible matrices

**Lemma.** For any $T_0,T_1,T_2\in\mathrm{GL}(4,\mathbb C)$, there are a line $L$, a hyperplane $H$, and a plane $S$ such that
$$
L\subset H,\qquad T_iL\subset S\subset T_iH\quad(i=0,1,2).
$$

Consider the incidence set in
$$
\mathrm{GL}(4,\mathbb C)^3\times\operatorname{Flag}(1,3;4)\times\operatorname{Gr}(2,4)
$$
defined by these inclusions. The inclusions are algebraic closed conditions. The flag variety and Grassmannian are projective, so projection onto the matrix triples is proper and has Zariski closed image. It therefore suffices to exhibit a point where that projection is locally surjective: its image then contains a complex analytic open set, hence is Zariski dense in the irreducible variety $\mathrm{GL}(4,\mathbb C)^3$.

Use $L=\langle e_0\rangle$, $H=\ker e_3^\top$, $S=\langle e_0,e_1\rangle$ and
$$
T_0=\begin{pmatrix}1&1&0&-2\\1&-1&-1&-1\\0&2&-1&1\\0&0&0&-2\end{pmatrix},\quad
T_1=\begin{pmatrix}1&2&2&1\\0&-1&1&0\\0&2&1&-2\\0&-2&-1&-2\end{pmatrix},\quad
T_2=\begin{pmatrix}1&0&1&2\\0&-2&1&0\\0&2&-2&1\\0&2&-2&-1\end{pmatrix}.
$$
Their determinants are $-8,12,-4$. The first column of each matrix belongs to $S$, and the last row of each inverse annihilates $S$, verifying the incidence conditions.

Here are local coordinates and the derivative, so the transversality claim is reproducible. Put
$$
x=(1,x_1,x_2,x_3)^\top,\qquad
h=(-x_3-h_1x_1-h_2x_2,h_1,h_2,1),\qquad
S_Y=\operatorname{ran}\begin{pmatrix}I_2\\Y\end{pmatrix}.
$$
Thus $hx=0$ identically. For each $i$, impose the two equations
$$
(T_ix)_{\rm bottom}-Y(T_ix)_{\rm top}=0
$$
and the single equation
$$
hT_i^{-1}(e_1+Y_{01}e_2+Y_{11}e_3)=0.
$$
These are equivalent to the inclusions in a neighborhood of the displayed point. Indeed the first top coordinate of every $T_ix$ is nonzero there; its image and the second graph basis vector span $S_Y$, and $hT_i^{-1}T_ix=hx=0$.

Order the nine variables as $(x_1,x_2,x_3,h_1,h_2,Y_{00},Y_{01},Y_{10},Y_{11})$. The nine-equation Jacobian has determinant $9/2$. The [exact checker](check_common_flag.py) constructs it directly with rational arithmetic. The complex implicit function theorem now makes the incidence projection locally surjective. Properness and irreducibility prove the lemma for every invertible triple, including nongeneric ones.

For unitary $T_i=U_i$, choose unit vectors $x\in L$ and $y\in H^\perp$. Then $x\perp y$, and the lemma gives
$$
U_ix\in S,\qquad U_iy\in S^\perp,\qquad
\langle U_ix,U_jy\rangle=0\quad\text{for every }i,j.
$$
There is no passage to real algebraic geometry here: a complex hyperplane covector $h$ is $y^*$ for a complex vector $y$.

## Binary measurements on both sides

Let $K=|x\rangle\langle y|+|y\rangle\langle x|$ and set
$$
E_\pm=\tfrac12(I\pm K).
$$
Alice uses effects $E_\pm^\top$. Each has eigenvalues $1,0,1/2,1/2$, hence rank three and trace two.

Choose a nonzero traceless Hermitian matrix $B$ that is block diagonal on $S\oplus S^\perp$ and satisfies
$$
\operatorname{tr}(BU_iU_j^*)=0\quad(i\ne j).
$$
Such a matrix exists: block diagonal Hermitians form a real vector space of dimension eight; trace zero and the three complex overlap conditions impose at most seven real homogeneous equations. Its least and greatest eigenvalues satisfy $\lambda_{\min}<0<\lambda_{\max}$. Define
$$
t_+=-1/\lambda_{\min},\quad t_-=-1/\lambda_{\max},\qquad
w_+=\frac{-t_-}{t_+-t_-},\quad w_-=\frac{t_+}{t_+-t_-},
$$
and Bob's effects
$$
F_\pm=w_\pm(I+t_\pm B).
$$
They are nonzero positive singular matrices, have ranks at most three, and sum to $I$. They remain block diagonal on $S\oplus S^\perp$. For $i\ne j$,
$$
\operatorname{tr}(F_bU_jU_i^*)=0.
$$
Also $\langle U_ix,F_bU_jy\rangle=\langle U_iy,F_bU_jx\rangle=0$ for all labels, because $F_b$ preserves the two planes.

Take the positive square roots as local Kraus operators. The inner product between the unnormalized postmeasurement states in a joint branch $(a,b)$ is
$$
\langle\psi_i|E_a^\top\otimes F_b|\psi_j\rangle
=\tfrac14\operatorname{tr}(E_aU_i^*F_bU_j).
$$
For distinct labels, the identity part of $E_a$ vanishes by Bob's overlap equations; its two cross terms vanish by the plane decomposition. Thus every branch preserves orthogonality. For the same label those cross terms still vanish, giving
$$
\Pr(a,b\mid i)=\frac{\operatorname{tr}F_b}{8}=\frac{w_b}{2}>0.
$$
This probability is independent of $i$ and of Alice's sign $a$. Each conditional state has Alice support contained in the rank-three range of $E_a^\top$ and Bob support contained in the rank-at-most-three range of $F_b$. No label is eliminated at this stage; the three remaining orthogonal states need not be maximally entangled. No further LOCC conclusion follows from this reduction alone.

## Verification

Run `python3 check_common_flag.py` from this directory or invoke the checker by its path. It verifies the integer incidence point, the rational derivative determinant, and an exact unitary example of the simultaneous measurement identities. The proof above supplies the universal geometric and dimension arguments; the example check is an additional algebraic check, not a substitute for them.
