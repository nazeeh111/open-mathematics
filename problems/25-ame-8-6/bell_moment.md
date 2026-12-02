# Two-copy tests for the Bell-code phase family

Let $G=\mathbb F_2^4\times\mathbb F_3^4$, $n=|G|=1296$, and $\psi(g)=\lambda(g)/\sqrt n$ on the logical Bell-code basis. For a displacement and character $(\delta,k)$ define
$$
A(\delta,k)=\left|\frac1n\sum_g\lambda(g+\delta)\overline{\lambda(g)}\,\chi_k(g)\right|^2.
$$
Let $W_u$ be the corresponding logical Weyl basis, choosing signs of its labels consistently with the above formula. A candidate must satisfy $0\le A(u)\le1$, $A(-u)=A(u)$, $\sum_k A(\delta,k)=1$ for every $\delta$, and $A(0,k)=\mathbf1_{\{k=0\}}$. It vanishes at each forbidden derivative frequency listed by the Bell balanced-cut audit.

The symplectic Fourier transform of $A$ is $A$ itself. To see this, expand the rank-one density matrix $P_\psi$ in the logical Weyl basis. Orthogonality and the Weyl commutation relation give
$$
\operatorname{Tr}(P_\psi W_u P_\psi W_u^\dagger)
=\frac1n\sum_v A(v)\chi([u,v]).
$$
The left hand side is $A(u)$ by rank one. Here $\chi([u,v])$ is the product of the primary-factor commutator characters. Summing the fixed-point identity over a subgroup $H\subseteq G\times\widehat G$ yields the necessary equality
$$
\sum_{u\in H}A(u)=\frac{|H|}{n}\sum_{v\in H^\perp}A(v).
$$

In addition, average $P_\psi\otimes P_\psi$ over identical Weyl conjugations on the two copies. The resulting density matrix is
$$
\Omega_{\rm log}=\frac1{n^2}\sum_v A(v)W_v\otimes W_v^\dagger,
$$
so this operator must be positive semidefinite. Its partial transpose is diagonal in the logical Bell basis. Self-duality makes those eigenvalues $A(v)/n$. The two-copy positivity test before partial transposition is distinct. The binary-sector operators $W_v\otimes W_v^\dagger$ commute, and the ternary-sector operators act as copies of the Weyl representation with doubled commutator. Thus ordinary positivity can be checked in at most $16^2$ blocks of size $81$. This is a relaxation of the common-phase problem.

## Direct conditioning of the ordinary AME twirl

The ordinary AME two-copy twirl averages over arbitrary unitaries on each six-dimensional site. Let $\Omega$ be its uniquely prescribed operator and $P$ the single-copy Bell-code projector. A natural conditioning attempt is
$$
\widetilde\Omega=\frac{(P\otimes P)\Omega(P\otimes P)}
{\operatorname{Tr}[(P\otimes P)\Omega]}.
$$
This specific candidate fails even a one-coordinate logical phase constraint.

Write $\Omega=\sum_{S\subseteq[8]} c_{|S|}F_S$, where the coefficients follow from the swap spectrum and $F_S$ is the product of site swaps. Expanding each swap into a dual Weyl-basis sum gives the coefficient of a physical Weyl operator of weight $w$ as
$$
b_w=\sum_{s=w}^8\binom{8-w}{s-w}\frac{c_s}{6^s}.
$$
For any logical Weyl $V$ represented by a physical Weyl operator preserving the Bell code, its moment in the conditioned operator is the sum of $b_w$ over the stabilizer coset $V^{-1}\mathcal S$, divided by the corresponding sum over $\mathcal S$. This follows by evaluating the trace of $PVW$ against the physical Weyl expansion. The trace has magnitude $\operatorname{rank}P$ on the stabilizer coset and vanishes otherwise.

Choose $V$ to act by the binary character of the first Bell-label coordinate. It is a physical Weyl operator supported on the first Bell pair and a nontrivial diagonal operator on the logical labels. Its moment must vanish in the target relaxation by $A(0,k)=0$ for $k\ne0$. The exact stabilizer support distribution is $1,140,1155$ at weights $0,6,8$. The selected coset has counts $1,3,135,1157$ at weights $2,4,6,8$. These give the conditioned expectation
$$
\operatorname{Tr}\big(\widetilde\Omega\,(V\otimes V^\dagger)\big)
=\frac{4944551}{6438885565}>0.
$$

Run `python3 -B bell_moment.py` to check the coset counts and expectation. This rules out directly projecting the ordinary AME twirl as a feasible assignment. It leaves the feasibility of the full logical ambiguity-power relaxation open.
