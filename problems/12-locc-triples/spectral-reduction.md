# Reducing the universal question by relative spectra

Normalize the first unitary to $I$ by a common left multiplication, and call the other two $W,V$. Permuting labels, conjugating simultaneously, and rephasing individual labels preserve the task. A common invariant subspace of $W,V$ is reducing since they are finite-dimensional unitaries.

**Reduction.** Every reducible triple is perfectly distinguishable with at most two classical messages. Every triple with a common eigenline, and every triple for which any of $W,V,W^*V$ has a repeated eigenvalue, is distinguishable with one message. Consequently a counterexample to unrestricted LOCC would have to be irreducible with three simple relative spectra. These assertions concern exact discrimination on one copy using no shared ancilla.

We also give coordinates for a dense part of the remaining regular locus. A proof of success on this chart with a uniform finite round bound would settle the universal problem. Density alone cannot turn a sequence of protocols of unbounded length into an attained exact protocol.

## A relative unitary with repeated eigenvalues

Four numbers of modulus one summing to zero come in opposite pairs. For example, their monic root polynomial has zero cubic coefficient; its linear coefficient is also zero, since the sum of the inverses is the conjugate of the sum. Thus it is even. In particular a repeated eigenvalue in a traceless ququart unitary gives two copies each of opposite eigenvalues. Conversely such a gate is Hermitian after a phase change.

Relabel the two states in question and set $W=\operatorname{diag}(I_2,-I_2)$. Both diagonal two-by-two blocks of $V$ have trace zero, by $\operatorname{tr}V=\operatorname{tr}(W^*V)=0$. Use the cosine–sine decomposition in this splitting:
$$
 V=L\begin{pmatrix}C&-S\\S&C\end{pmatrix}R,\qquad
 C=\operatorname{diag}(c_1,c_2),\quad S=(I-C^2)^{1/2},\quad 0\le c_j\le1.
$$
Here $L,R$ are block-diagonal unitaries. To obtain the decomposition, choose orthonormal inputs in the top plane by singular value decomposition of the top-left block. Their images have top and bottom components $c_j p_j$ and $s_j q_j$ in orthonormal bases; extend the bases for zero components. The orthonormal vectors $-s_jp_j+c_jq_j$ span the image of the complementary input plane, giving its input basis by pullback.

Conjugation by $R$ preserves $W$ and leaves $V$ in the form $(D_0\oplus D_1)\bigl(\begin{smallmatrix} C&-S\\S&C\end{smallmatrix}\bigr)$. The trace equations now read $\operatorname{tr}(D_a C)=0$ for $a=0,1$. If $c_1\ne c_2$, the two diagonal entries of each qubit unitary $D_a$ have equal modulus, so this equation forces both entries to be zero. If $c_1=c_2>0$, the $D_a$ are traceless and each is a phase times a Pauli matrix along a real axis. Choose one qubit basis with Bloch axis perpendicular to both axes and use it in both planes. This makes both $D_a$ off-diagonal, leaving the scalar blocks of the cosine–sine matrix unchanged.

In either case there are two tags, each consisting of the correspondingly indexed top and bottom basis vectors. $W$ preserves each tag plane and $V$ exchanges the planes. If $c_1=c_2=0$ write $V=\bigl(\begin{smallmatrix}0&B\\D&0\end{smallmatrix}\bigr)$ with $B,D$ unitary; choose an eigenbasis $p_k$ of $BD$ on top and assign the bottom vector $Dp_k$ the opposite tag to $p_k$. This gives the same exchange property. For each tag, mix its top and bottom vectors with equal amplitudes and both signs to form an orthonormal basis. Alice measures the conjugate basis. For each basis vector $x$, Bob receives $x,Wx,Vx$. The first two are orthogonal by the equal amplitudes, and the last has the other tag. Sending the basis outcome completes the protocol with the label at Bob.

## A common eigenline forces a second one

Choose phases so both gates act as $1$ on the common line. The antipodal spectral pairing permits bases in which
$$
 W=\operatorname{diag}(1,-1,w,-w),\qquad V=T\operatorname{diag}(1,-1,t,-t)T^*,\quad T=1\oplus R,\quad R\in U(3).
$$
Use row and column indices $0,1,2,3$. Holding $T$ fixed, write $\operatorname{tr}(W^*V)=A+Bt+\bar w(C+Dt)$ for real $A,B,C,D$, by expanding with the squared moduli of $T$. Set $\Delta(t)=|A+Bt|^2-|C+Dt|^2$. On the unit circle this is affine in $\Re t$; at the input value it vanishes.

At $t=1$, the hypothetical gate $V(1)$ is the reflection $2(|0\rangle\langle0|+|v_+\rangle\langle v_+|)-I$, with $v_+$ column 2 of $T$. Put $p_2=|(v_+)_2|^2$, $p_3=|(v_+)_3|^2$. Since $W$ is traceless,
$$
 \operatorname{tr}(W^*V(1))=2[(p_2+p_3)+\bar w(p_2-p_3)],\qquad \Delta(1)=16p_2p_3 .
$$
The same identity at $t=-1$ uses $v_-$, column 3. For nonreal $t$, zero is a strict convex combination of the two nonnegative endpoint values. Both are zero. Thus each of $v_+,v_-$ lacks at least one of coordinates 2 and 3. If they lack the same coordinate, their two-dimensional span is the plane of the other two qutrit coordinates. Its orthogonal qutrit eigenvector is the missing coordinate vector. Otherwise one column lies in coordinates $1,2$ and the other in $1,3$. Their orthogonality forces at least one first-qutrit-coordinate entry to vanish, making that column a coordinate vector. In both cases there is a second simultaneous eigenline orthogonal to the first. If $t$ is real, the reflection equation gives $\langle v_\pm,W^*v_\pm\rangle=-1$ at the actual endpoint. Equality in the unitary norm bound gives $Wv_\pm=-v_\pm$, again a second simultaneous eigenline.

Take their common span as the first two-by-two block in the [common-plane theorem](common-plane.md). In that block the three gates have diagonal entries $(1,\lambda_i)$ for phases $\lambda_i$. At least one pair has nonzero trace overlap $1+\bar\lambda_i\lambda_j$, since three phases cannot all be mutually antipodal. The one-message part of the theorem applies. If a reducible triple originally supplied a three-plane, its orthogonal complement supplies a line. If it supplied a two-plane, the common-plane theorem applies directly. This exhausts the reducible cases.

In fact the reducible triples failing one-way discrimination are precisely those equivalent to the phase-decorated Pauli family of Nathanson, with each of $z_1,z_2,\bar z_1 z_2$ nonreal. By the common-plane theorem, failure requires all within-block pairwise trace overlaps to vanish; that case has normal form $\operatorname{diag}(1,z_j)\otimes P_j$, with $(P_0,P_1,P_2)=(I,X,Z)$ and $z_0=1$. For a rank-one first effect with vector $(u,v)$, the three required equations are, up to nonzero factors, $u^*P u+\eta v^*P v=0$ for $P=X,Z,Y$ and those three phase ratios. If all ratios are nonreal, the Pauli expectations must vanish separately in each component, impossible for a nonzero pure qubit vector. The transposed encodings give the same obstruction in reverse. If some ratio is real, choose equal-length $u,v$ with unit Bloch directions along its Pauli axis and signs making the two terms cancel. The other two equations vanish by perpendicularity. The four choices given by simultaneous antipodes and the interblock mixing sign form a one-way orthonormal measurement as in the common-plane argument. [Nathanson, Theorem 1 and Appendix A](https://arxiv.org/pdf/1310.4220)

## Coordinates for the remaining triples

Choose an eigenbasis for $W$, absorb independent global phases, and write
$$
 W=P_0+wP_1,\qquad V=R(P_0+tP_1)R^*,\qquad
 P_0=\operatorname{diag}(1,-1,0,0),\quad P_1=\operatorname{diag}(0,0,1,-1).
$$
Here $R\in U(4)$ is the relative eigenbasis, with $w,t$ on the unit circle. The four coefficients $(A,B;C,D)$ are the entries of the real matrix $[\operatorname{tr}(P_a RP_bR^*)]_{a,b=0,1}$. They are alternating sums of squared moduli in two-by-two blocks of $R$. The last trace equation is
$$
  A+Bt+\bar w(C+Dt)=0.
$$
In the open chart where $\Delta(1)\Delta(-1)<0$, both phase choices are obtained from
$$
 q=\frac{C^2+D^2-A^2-B^2}{2(AB-CD)},\qquad
 t=q\pm i\sqrt{1-q^2},\qquad \bar w=-\frac{A+Bt}{C+Dt}.
$$
Indeed $\Delta(t)$ is affine and nonconstant in $\Re t$. Its unique zero there is $-1<q<1$. The denominator $C+Dt$ cannot vanish there: it would force $C=D=0$ and then $A=B=0$. The modulus equation makes $w$ a unit phase. Simultaneously conjugating the phases takes both normalized encodings to their adjoints; this preserves unrestricted distinguishability by swapping the parties and complex-conjugating their instruments.

**Density.** In the irreducible locus where all three relative spectra are simple, solutions outside this open chart occupy real dimension at most 41 in a smooth 42-dimensional space of ordered encodings. The count includes global phases. Here are the details.

- **Regularity of the input locus.** Normalize $U_0=I$. The three complex trace constraints are independent at these inputs. The Hermitian real and imaginary parts of $W$ are independent, as are those of $W^*V$. A nonzero Hermitian matrix common to their two real spans would commute with both $W$ and $W^*V$, hence with $V$. It has trace zero, so a nontrivial eigenspace would reduce both gates. This proves independence of all four parts. Varying $W$ along $W e^{iH}$ gives real rank four for $\operatorname{tr}W$ and $\operatorname{tr}(W^*V)$; varying $V$ gives two further directions for $\operatorname{tr}V$. The independent first unitary contributes 16 dimensions, so the total local dimension is $16+32-6=42$.
- **The exceptional equations.** Simplicity implies $w,t\notin\{1,-1\}$. If $\Delta(1)\Delta(-1)$ is not negative, then $\Delta(t)=0$ at an interior real part forces both endpoint values to vanish. Put $F_+=P_0+P_1$, $F_-=P_0-P_1$ and $h_{ab}=\operatorname{tr}(F_a R F_b R^*)$ for $a,b\in\{+,-\}$. The endpoint values factor as $h_{++}h_{-+}$ and $h_{+-}h_{--}$. Writing $w=e^{i\theta}$, $t=e^{i\phi}$ and expanding $W=e^{i\theta/2}(\cos(\theta/2)F_+-i\sin(\theta/2)F_-)$ and similarly $V$, the real trace equation couples $h_{++}$ to $h_{--}$, and the imaginary equation couples $h_{+-}$ to $h_{-+}$. All four half-angle sines and cosines are nonzero. Hence either both diagonal overlaps vanish or both cross overlaps vanish. Unless all four vanish, the remaining equation fixes a nonzero product or ratio of the two half-angle tangents, so the phase fiber has dimension at most one.
- **Counting the relative bases.** Let $K$ and $L$ be the positive planes of $RF_+R^*$ and $RF_-R^*$. Choose $K$ in the complex Grassmannian (real dimension eight); $L$ then consists of one line in $K$ and one in $K^\perp$ (four further dimensions). These choices specify the four ordered eigenlines of $R$'s column frame. For the two prescribed diagonal zeros, the first equation is $\operatorname{tr}(P_K F_+)=0$, where $P_K$ is the projector onto $K$. This is a nonconstant analytic condition, leaving base dimension at most seven. On the fiber the other zero is $\operatorname{tr}(P_L F_-)=0$. It is nonconstant unless both compressions of $F_-$ to $K,K^\perp$ are scalar. The planes $K$ with even the first compression scalar have dimension at most five: the orthogonal projection from $K$ onto the positive plane of $F_-$ has equal singular values. At the endpoints $K$ is one of its two eigenplanes; otherwise $K$ is the graph over the positive plane of a positive scalar times a two-by-two unitary. Thus ordinary fibers leave at most $7+3=10$ dimensions, exceptional ones at most $5+4=9$. Exchanging the two fixed signs gives the same bound for the two prescribed cross zeros.
- **When all four vanish.** The two conditions on $K$ say $(P_K)_{00}=(P_K)_{11}$ and $(P_K)_{22}=(P_K)_{33}$. In Plücker coordinates $z_{ab}$ the diagonal entries are proportional to $\sum_{b\ne a}|z_{ab}|^2$, using antisymmetric indices. On the chart $z_{01}\ne0$ normalize it to one. The four mixed minors $z_{02},z_{03},z_{12},z_{13}$ are free complex coordinates (equivalently, entries of the graph map up to signs); the last minor is fixed by the Plücker relation. The two base conditions give $|z_{02}|=|z_{13}|$ and $|z_{03}|=|z_{12}|$, leaving dimension at most six. The omitted chart divisor already has complex dimension at most three. Imposing even one of the two conditions on $L$ now gives at most $6+3=9$ dimensions, or $5+4=9$ on the scalar-compression exceptions. The phases may contribute two here.

For each normalized pair, selecting the eigenbasis of $W$ costs 12 dimensions (four column phases are irrelevant; use local frame charts). Two independent global phases cost two more. Adding back the first unitary gives the bounds $16+12+2+10+1=41$ and $16+12+2+9+2=41$. The coordinates, zero sets and projections in this count are semialgebraic; lower-dimensional images cannot contain an open subset of the regular input manifold. [Semialgebraic dimension and fibers](https://perso.univ-rennes1.fr/michel.coste/polyens/SAG.pdf)

**What the reduction permits.** Gaussian-rational unitaries $R$ are dense, by rational approximation of the skew-Hermitian parameter in the Cayley transform and density of its chart. The strict endpoint test is open, and the phase formulas are continuous on each of the two sheets. Thus a countable set of samples, with real and imaginary parts in at most a real quadratic extension of the rationals, suffices as follows.

- If any original triple has a positive error gap against unrestricted LOCC, an algebraic chart triple also has a positive gap. Optimum success is continuous in the inputs: the difference for any one measurement is bounded by the mean trace distance of the input projectors, uniformly over measurements. The solved strata cannot contain a gap.
- If every algebraic chart triple can be discriminated with at most a **fixed** finite number $r\ge2$ of classical messages, every triple is perfectly distinguishable within that bound. Take limits in the compact set of bounded-round measurements and apply the solved cases above. With no uniform round bound this limiting argument only supplies success probabilities tending to one. [Chitambar et al., bounded-round compactness](https://arxiv.org/abs/1210.4583)

In either direction a single feasible hollow ray already suffices for an orthonormal protocol by the [hollow-ray extension theorem](hollow-ray.md). Hence a negative instance must also have empty hollow-ray sets for both directions.

These statements give a search space and sufficient proof targets. They do not establish either universal exact discrimination or a counterexample. The generic separately concave envelope approach to unrestricted *minimum-error* scores is also discussed in a 2026 preprint; its reported computability of positive-precision brackets does not decide exact attainment at value one. [Abel, abstract](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7573038)

## Reproduction and limits of the search

Run `python3 check_spectral_chart.py` for an exact dense-eigenbasis example with $q=-691/735$, and a noncommuting example with exactly two common eigenlines. The verifier uses rational and quadratic-field arithmetic. The [Lean directory](lean/) specifies which support, cofactor and quaternion identities are formally checked.

The numerical experiment `python3 search_spectral_chart.py` (NumPy 2.5.5) varies both the relative unitary frame and the auxiliary witness in the [detector test](detector-test.md). Each start samples a unitary polar factor until the strict endpoint test passes. For each frame it alternates maximization on the detectors and rank truncation; it then proposes 90 local changes of frame, retaining improvements. A score strictly above one, after rigorous reconstruction, would exclude even separable discrimination. With the fixed seed the largest observed scores were 0.9999999752 in 45 starts at partial-sum index 2 and auxiliary size 3, 0.9999988485 in 20 starts at index 2 and size 4, and 1.0000000000 (rounded) in 25 starts at index 3 and size 4. These are local lower estimates, subject to floating-point error. They neither exclude a violating triple elsewhere nor establish that any chart triple is distinguishable.
