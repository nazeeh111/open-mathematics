# An exact test for isotropic graph effects

Consider the imprimitive triple
$$
U_0=I,\qquad W=\begin{pmatrix}B&0\\0&-B\end{pmatrix},\qquad
V=\begin{pmatrix}0&C\\D&0\end{pmatrix},\qquad B,C,D\in SU(2),
$$
with $B$ diagonal. A simultaneous block basis change diagonalizes any initial $B\in SU(2)$. More generally, nonzero opposite traces of two unitary two-by-two blocks force their spectra to be opposite, so this normal form covers the nontraceless-block case. Indeed $\det A=\operatorname{tr}A/\overline{\operatorname{tr}A}$ when the trace is nonzero. Block scalar gauges and individual label phases make the three blocks special unitary.

We test a proposed first effect supported on the isometric graph frame
$$
F_H=\frac1{\sqrt2}\begin{pmatrix}I\\H\end{pmatrix},\qquad
H=e^{i\delta}h,\qquad h=e^{i\gamma Z},\qquad [H,B]=0.
$$
Let $\rho$ be a trace-one positive qubit density matrix. The first effect in transposed Alice coordinates is $E=F_H\rho F_H^*$. Its $I/W$ overlap vanishes as an operator since $F_H^*WF_H=0$. The other two scalar orthogonality conditions are
$$
\operatorname{tr}\rho(CH+H^*D)=0,\qquad
\operatorname{tr}\rho B^*(CH-H^*D)=0. \tag{1}
$$

**A single solution gives an entire two-message protocol.** Changing $H$ to $-H$ preserves (1). The two graph effects sum to $\operatorname{diag}(\rho,H\rho H^*)$. The common Kramers antiunitary sends $\rho$ to $I-\rho$ and $H$ to $H'=e^{-2i\delta}H$, which has the same conjugation action. Applying it to the two effects gives two more valid effects, and all four sum to $I_4$. Each branch has orthogonal Bob supports for labels 0 and 1. Bob can project onto orthogonal complementary planes containing these supports, eliminating one of these labels without destroying the orthogonality of the surviving pair. This includes rank-one density matrices, whose supports can be extended to such planes. He can refine his result into rank-one effects preserving that pair's orthogonality, send the combined result as one reply, and Alice finishes locally. This is the same finite qubit pair refinement used in the [common-plane protocol](common-plane.md).

The issue is therefore whether (1) has even one solution. The answer is not always yes. The following test eliminates both phase variables exactly.

## Four real linear equations and a two-dimensional spectral test

Use quaternion coordinates with complex representation
$$
q=q_0+q_1\mathbf i+q_2\mathbf j+q_3\mathbf k
\longmapsto
\begin{pmatrix}q_0+i q_1&q_2+i q_3\\-q_2+i q_3&q_0-i q_1\end{pmatrix}.
$$
Here $\mathbf i,\mathbf j,\mathbf k$ represent $iZ,iY,iX$ respectively. In a corresponding orthogonal ordering of the real Bloch coordinates,
$$
\operatorname{tr}(\rho q)=q_0+i\vec q\cdot r,\qquad |r|\le1.
$$
The use of $i$ for the scalar complex imaginary unit in this expectation is distinct from the quaternion basis element $\mathbf i$.

Put $A=Ch$, $F=h^*D$, $A'=B^*A$, $F'=B^*F$. Multiplying (1) by $e^{i\delta}$ gives
$$
e^{2i\delta}\langle A\rangle_\rho+\langle F\rangle_\rho=0,\qquad
e^{2i\delta}\langle A'\rangle_\rho-\langle F'\rangle_\rho=0. \tag{2}
$$
Set $t=\cos(2\delta)$, $x=\sin(2\delta)r$, and $g=(t,x)\in\mathbb R^4$. Then $\|g\|\le1$. Form the real matrix with quaternion coordinate rows
$$
M_\gamma=\begin{pmatrix}-\bar A\\F\\-\bar A'\\F'\end{pmatrix},\qquad
S=\begin{pmatrix}0&1&0&0\\1&0&0&0\\0&0&0&-1\\0&0&-1&0\end{pmatrix}.
$$
For $|t|<1$, the real and imaginary parts of (2) are equivalent to
$$
M_\gamma g=S M_\gamma e_0. \tag{3}
$$
For example the first equation yields $-A_0t+\vec A\cdot x=F_0$ and $F_0t+\vec F\cdot x=-A_0$; the second yields the negative swap on the last two rows. Conversely, recover $\delta$ and $r=x/\sin(2\delta)$ from any solution of (3) in the ball. At $t=\pm1$, the ball forces $x=0$; choose $r=0$, and (2) follows directly. Thus no division or endpoint case is omitted.

Let $L_h$ denote left quaternion multiplication by $h$, as a real orthogonal matrix. Since $B$ commutes with $h$, every row quaternion of $M_\gamma$ is the left product by $\bar h$ of its row at $\gamma=0$. Therefore
$$
M_\gamma=M_0L_{\bar h}^{\mathsf T}=M_0L_h,
\qquad
M_0=\begin{pmatrix}-\bar C\\D\\-\bar C B\\\bar B D\end{pmatrix}.
$$
Put $u=L_he_0=h$ and $v=L_hg$. Equation (3) is equivalent to
$$
M_0v=SM_0u,\qquad
u\in E:=\operatorname{span}_{\mathbb R}\{1,\mathbf i\},\quad
\|u\|=1,\quad\|v\|\le1. \tag{4}
$$
Conversely each unit $u\in E$ is an allowed $h$, so (4) is an exact reformulation, not a relaxation.

If $M_0$ is invertible, set $T=M_0^{-1}SM_0$ and let $T_E$ consist of its first two columns. A graph effect exists exactly when
$$
\lambda_{\min}(T_E^{\mathsf T}T_E)\le1. \tag{5}
$$
Consequently strictly positive definiteness of the rational two-by-two matrix $T_E^{\mathsf T}T_E-I_2$ is an exact obstruction.

### When the graph solution already gives one-way discrimination

Under the simple-spectrum hypothesis on $W$ used below, a common hollow ray exists exactly when (4) has a solution with $\|v\|=1$. In the invertible case this is precisely
$$
\lambda_{\min}(T_E^{\mathsf T}T_E)\le1\le
\lambda_{\max}(T_E^{\mathsf T}T_E). \tag{6}
$$
Indeed $\|v\|=1$ is equivalent to $t^2+\|x\|^2=1$. For $|t|<1$, the recovered Bloch vector has norm one, so $\rho$ is pure and the rank-one graph effect itself supplies a hollow ray. If $t=\pm1$, equation (3) fixes the necessary scalar parts. Choose a unit Bloch vector perpendicular to the two remaining imaginary coefficient vectors in (2); there are at most two such real homogeneous constraints in three coordinates. This supplies a pure density matrix at the endpoint too. Conversely a hollow ray extends to a commuting isotropic graph, as proved below, and its pure density matrix produces $\|v\|=1$. By [hollow-ray completion](hollow-ray.md), (6) is equivalent to an Alice-first one-way projective protocol, not just to one ray.

Thus invertible inputs have the following exact alternatives for this route:

| Spectrum of $T_E^{\mathsf T}T_E$ | Consequence |
| --- | --- |
| It includes 1 between its two eigenvalues, allowing equality | A one-way projective protocol exists. |
| Its smaller eigenvalue exceeds 1 | No graph effect exists, and no Alice-first one-way protocol exists. |
| Its larger eigenvalue is below 1 | The four-effect two-message protocol exists, but no Alice-first one-way protocol exists. |

The last row is a conditional possibility of the exact criterion. We have not proved that an imprimitive input can realize it, nor proved the tempting inequality $\lambda_{\max}\ge1$ for all such inputs. Numerical absence of examples does not establish that inequality. In particular this note makes no universal assertion that one-way and graph feasibility coincide in the invertible case.

**Singular matrices.** Let $M_0^+$ be its real Moore–Penrose inverse. Restrict $u$ to
$$
E_0=\{u\in E:(I-M_0M_0^+)SM_0u=0\}.
$$
On this subspace the least-norm solution is $v=M_0^+SM_0u$. If $E_0=0$ there is no solution. Otherwise (4) holds exactly when this linear map has a unit input of output norm at most one. In any real basis of $E_0$, this means its output Gram matrix minus its input Gram matrix is not positive definite. The space has dimension at most two. Moore–Penrose inversion of a rational matrix is rational; the checker constructs it through a full-rank factorization and verifies the Penrose identities. This includes rank loss, endpoint equality, and zero matrices.

For singular $M_0$, every feasible graph solution also yields a hollow ray. Its least-norm solution is perpendicular to $\ker M_0$; adding a suitable kernel vector increases its norm to one while preserving (4). The preceding pure-density argument then applies. Thus graph feasibility and Alice-first one-way feasibility do coincide in the singular case, under the same simple-$W$ hypothesis.

## A rational obstruction

Take unit quaternions
$$
B=(4-3\mathbf i)/5,\quad
C=(-1+3\mathbf i-3\mathbf j-9\mathbf k)/10,\quad
D=(-5+9\mathbf i-9\mathbf j-3\mathbf k)/14.
$$
The encodings $I,W,V$ above are exactly unitary and pairwise Hilbert–Schmidt orthogonal. They are complex irreducible: $W$ has four distinct diagonal eigenvalues, and both complex matrices $C,D$ are entrywise nonzero, so the bipartite graph of the off-diagonal blocks forces every commuting diagonal matrix to be scalar.

For this input,
$$
\det M_0=-\frac{972}{6125},\qquad
T_E^{\mathsf T}T_E=
\begin{pmatrix}
206897/18225&-46253/6075\\
-46253/6075&14147/2025
\end{pmatrix}.
$$
The leading entry of its difference from $I_2$ is $188672/18225>0$, and that difference has determinant $72959/18225>0$. In fact the stronger difference from $(6/5)I_2$ is positive definite. Thus every unit input in (4) has output squared norm strictly greater than $6/5$, and no density matrix or phases solve (1).

This excludes more than a convenient graph parameter choice for the specified pair. For this $B$, both $\Re B$ and $\Im B$ have nonzero coefficients in $I,Z$. If a two-plane $P$ satisfies $PWP=0$, its isotropy for $\Re W$ makes it the graph of a unitary $H$. Isotropy for $\Im W$ then gives $H^*ZH=Z$, so $H$ has precisely the commuting diagonal form used above. A rank-one isotropic vector also extends to one of these planes: its paired top and bottom coordinate magnitudes agree, and diagonal phases match each pair. Orthogonal output supports for labels 0 and 1 force an effect's rank to be at most two. Therefore the example admits **no nonzero orthogonality-preserving first effect that makes this specified pair's Bob supports orthogonal**.

The conclusion is restricted to this first-effect route and this specified label pair. It does not exclude arbitrary LOCC, all other label-pair constructions, or a different class of first instruments. The simultaneous quaternionic-projector obstruction is a separate calculation in [spin-fixture.py](spin-fixture.py).

### Changing the quaternionic structure gives an analytic protocol

The same rational input has a three-message construction that does not need a numerical ten-effect seed. Let $\Theta=\operatorname{diag}(iY,iY)K$ be the standard Kramers antiunitary and put $J=\operatorname{diag}(I_2,-I_2)$. The alternate antiunitary $\Theta'=J\Theta$ still squares to $-I$. It commutes with $W$ and anticommutes with $V$. Since it is antilinear, it therefore commutes with $iV$.

Use the common unitary basis change $T=\operatorname{diag}(I_2,iI_2)$. Directly,
$$
T\Theta'T^*=\Theta,\qquad TWT^*=W,\qquad
T(iV)T^*=\begin{pmatrix}0&C\\-D&0\end{pmatrix}=:\widetilde V.
$$
The individual label phase $i$ and the common conjugation preserve the physical discrimination problem. Thus switching quaternionic structure is represented in the same fixed convention by the simple rational replacement $D\mapsto-D$.

For a quaternionic line with unit five-dimensional coordinate $n$, let $R_U$ be the real rotation induced by $H\mapsto UHU^*$. Orthogonality-preserving lines form the sphere in the real kernel of the three overlap rows $\Re\operatorname{Tr}(\Gamma_aU_i^*U_j)$. In the fixed basis of [spin-fixture.py](spin-fixture.py), the exact checker verifies the following uniform bounds on both nonzero two-dimensional kernels, separately for each initiating direction:
$$
\begin{array}{ll}
\text{standard encodings }(I,W,V):
 &\|n+R_Wn+R_Vn\|^2>51/50,\\[2pt]
\text{twisted encodings }(I,W,\widetilde V):
 &\|n+R_Wn+R_{\widetilde V}n\|^2<24/25.
\end{array}
$$
These are rational restricted-Gram certificates: on a rational null-space basis $N$, put $G=NN^{\mathsf T}$ and $M=N[(I+R_W+R_V)^{\mathsf T}(I+R_W+R_V)-I]N^{\mathsf T}$. The standard calculation checks $M-G/50\succ0$; the twisted calculation checks $-M-G/25\succ0$. Positive definiteness is checked by exact two-by-two Sylvester minors, not by floating-point eigenvalues. The same calculations use inverse encodings for the other initiating direction and include $-n$, hence both complementary outcomes.

The standard structure therefore gives a strict PPT obstruction for every symmetry-preserving first projector, by the [detector theorem](branch-detector.md). The alternate structure puts every admissible first line strictly inside the [subcritical completion regime](spin-completion.md). Choose such a line and its complement, and apply that theorem on both branches: a traceless orthogonality-preserving Bob metric direction has positivity endpoints of quaternionic rank one, and the cubic detector quantity has a zero on each side of the identity. Their positive convex combination gives a finite Bob POVM; the coplanar imaginary Gram vectors then give Alice's qubit measurement and Bob's readout. This supplies an analytic three-message protocol for the original input after undoing the fixed change of basis.

The first planes in this construction preserve $\Theta'$, rather than the original $\Theta$. Thus there is no contradiction with the standard-symmetry obstruction or with the specified-pair isotropic-graph obstruction. A choice of antiunitary can change the success of a symmetry-restricted first-move strategy even for the same physical triple. The computation concerns this exact input; it does not prove that one of these two structures is subcritical for every imprimitive triple.

An independent [exact three-message projective-first protocol](spin-continuation/README.md) also distinguishes this same rational input, using an explicit ten-effect completion certificate. It demonstrates the distinction between the specified orthogonal-support route and a more general continuation.

## A positive strict-crossing example

Keep $B=(4-3\mathbf i)/5$, and instead choose
$$
C=(-5-12\mathbf i+18\mathbf j+6\mathbf k)/23,\qquad
D=(-1-18\mathbf j-6\mathbf k)/19.
$$
These are unit quaternions. The resulting imprimitive triple is again orthogonal and irreducible. Its exact matrices satisfy
$$
\det M_0=\frac{108864}{954845},\qquad
T_E^{\mathsf T}T_E=
\begin{pmatrix}
21593/178605&-1429/11907\\
-1429/11907&393319/39690
\end{pmatrix},
$$
and
$$
\det(T_E^{\mathsf T}T_E-I_2)=-\frac{778619}{99225}<0.
$$
The eigenvalues therefore lie strictly on opposite sides of 1. Criterion (6) constructs a pure graph density and a hollow ray, and the completion theorem gives a one-message projective protocol. The checker verifies this crossing with rational arithmetic; approximate eigenvalues are unnecessary.

## Verification

Run `python3 check_imprimitive_graph.py`. The standard-library checker verifies the unit blocks, trace orthogonality, the obstruction and positive-crossing certificates, the singular-case implementation, and the standard/alternate quaternionic bounds in both initiating directions. The quaternionic calculations reuse only the fixed rational helpers in [spin-fixture.py](spin-fixture.py). Its output is an exact algebraic test; there is no phase grid, numerical optimizer, or limiting argument in the certificate. The functions `imprimitive_fixture_blocks()` and `fixture_encodings()` expose the unchanged hard rational input for independent continuation certificates.
