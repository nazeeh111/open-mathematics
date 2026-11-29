# Product triples with complementary tag measurements

Consider three states of the form
$$
\psi_j=((I\otimes A_j)\Phi_2)\otimes((I\otimes B_j)\Phi_2),
\qquad j=0,1,2,
$$
where $\Phi_2=(|00\rangle+|11\rangle)/\sqrt2$, the first factors are mutually orthogonal, and the tag gates $B_j$ are in $SU(2)$ after absorbing individual phases. The two qubits on each side constitute that party's local system of dimension four. The following criterion gives a finite protocol with two classical messages and the answer at Alice.

## Exact feasibility criterion for this protocol

Write the tag gates as real unit quaternions $q_j$, using $q=(a,b)\mapsto aI+i b\cdot\sigma$, where $\sigma=(X,Y,Z)$. Choose a unit quaternion $q$ perpendicular in $\mathbb R^4$ to the span of the three $q_j$. A common left multiplication by $q^*$, implemented on Bob's tag, preserves the real Gram matrix $G=(g_{ij})$. The transformed quaternions have scalar parts $\langle q,q_j\rangle=0$, so the new gates are $i n_j\cdot\sigma$ for real unit vectors $n_j\in\mathbb R^3$ with $n_i^T n_j=g_{ij}$.

The protocol starts with Alice measuring her tag in the conjugate of a qubit basis with Bloch directions $\pm r$, where $r$ is a real unit vector. On the $+$ outcome, Bob's tag for label $j$ has Bloch vector $R_j r$, where
$$
R_j=2n_j n_j^T-I.
$$
On the $-$ outcome the vectors are negated. Indeed, conjugating the input Bloch matrix by $i n_j\cdot\sigma$ fixes its component along $n_j$ and negates its perpendicular component. The conjugate measurement prepares the corresponding vector in Bob's half of $\Phi_2$ before the gate acts. Each outcome has probability $1/2$ under every label.

The complementary-projector construction is the pure-qubit exclusion criterion, allowing a zero effect when some label need never be named as excluded. [Heinosaari and Kerppo](https://arxiv.org/abs/1804.10457)

Bob seeks a tag POVM that excludes a label on each outcome. A nonzero positive qubit effect that excludes a pure flag is proportional to its complementary projector. Grouping outcomes by the label they exclude gives effects
$$
F_j=p_j(I-(R_j r)\cdot\sigma),
\qquad p_j\ge0.
$$
Their sum is the identity precisely when $\sum_j p_j=1$ and $\sum_jp_j R_j r=0$. The negative Alice branch has the same condition, with the sign flipped in the effects. In terms of
$$
S(p)=\sum_j p_j n_j n_j^T,
$$
the condition says that $S(p)$ has eigenvalue $1/2$ with eigenvector $r$. This happens for some simplex point $p$ if and only if the following semidefinite feasibility problem has a solution:
$$
p_j\ge0,\qquad \sum_j p_j=1,\qquad S(p)\preceq I/2.
$$
For necessity, $S(p)\succeq0$ has trace one, so an eigenvalue $1/2$ must be maximal. For sufficiency, move along the simplex segment from a feasible $p$ to any vertex. The maximal eigenvalue is initially at most $1/2$, equals one at the vertex, and is continuous. Use a point where it equals $1/2$ and take a corresponding unit eigenvector.

Once Bob has a tag outcome, at most two labels remain. The first pair has stayed untouched. For the possible remaining labels $j,k$, Bob can measure his first qubit in a basis with zero diagonal for $A_k A_j^*$. This is a traceless qubit unitary, hence a phase times a Pauli matrix along a real axis. A basis along any perpendicular Bloch axis works. For each Bob outcome $b$, the two conditional Alice vectors are proportional to $\overline{A_j^*b}$ and $\overline{A_k^*b}$. Their inner product is zero by the zero diagonal condition. Alice sends her tag outcome, then Bob sends his exclusion and first-qubit outcomes together. Alice reads the label locally.

## A sufficient condition from the Gram matrix

Suppose $g_{01}g_{12}g_{20}<0$. Changing the signs of individual quaternions changes only the phases of the original states. Choose signs so all three off-diagonal entries are negative. For $\{i,j,k\}=\{0,1,2\}$ set
$$
c_i=\left|\frac{g_{ij}g_{ik}}{g_{jk}}\right|,
\qquad p_i=\frac{\lambda}{1+c_i},
\qquad \lambda=\left(\sum_i\frac1{1+c_i}\right)^{-1}.
$$
Let $D=\operatorname{diag}(\sqrt{p_i})$ and $v_i=\sqrt{p_i c_i}$. Since $\sqrt{c_ic_j}=|g_{ij}|$ for $i\ne j$ and $p_i(1+c_i)=\lambda$, one has
$$
DGD=\lambda I-vv^T.
$$
This weighted Gram matrix has the same eigenvalues as $S(p)$, since the two are $M^TM$ and $MM^T$ for the matrix with columns $\sqrt{p_i}n_i$. Its eigenvalues are $\lambda,\lambda,1-2\lambda$ by the trace condition, with $\lambda$ maximal by the rank-one subtraction. Positivity gives $\lambda\le1/2$, establishing feasibility.

## An irreducible example requiring feedback

Take
$$
U_0=I_4,\qquad
U_1=iX\otimes e^{i\theta Z},\qquad
U_2=iZ\otimes e^{i\phi H},\qquad
H=(7X+24Z)/25,\quad \theta=\pi/3,\quad \phi=2\pi/3.
$$
The first-qubit gates $I,iX,iZ$ have pairwise trace zero for their relatives. This makes the three full states orthogonal for any tags. The tag Gram entries are
$$
g_{01}=1/2,\qquad g_{02}=-1/2,\qquad
g_{12}=-1/4+(3/4)(24/25)=47/100.
$$
One can use $p=(47,50,50)/147$ without interpolation. In the pure quaternion coordinates the direction $r=(n_1+n_2)/\|n_1+n_2\|$ is perpendicular to $n_0$ because $g_{01}+g_{02}=0$. Since the last two weights agree, $S(p)r=p_1(1+g_{12})r=r/2$.

There is no common proper invariant subspace for $U_1,U_2$. The eigenvalues of $U_1$ are distinct, and its eigenbasis is the product of the first-qubit $X$ basis and the second-qubit $Z$ basis. Any invariant subspace for $U_1$ is spanned by a subset of these vectors. The factor $iZ$ swaps the first-qubit $X$ eigenspaces, and all entries of $e^{i\phi H}$ in the second-qubit $Z$ basis are nonzero. Each basis vector therefore connects under $U_2$ to both basis vectors in the opposite $X$ eigenspace, requiring any nonempty invariant subset to contain every basis vector.

To see why neither direction admits one-way discrimination, first replace $H$ with $Z$. Write a unit vector in the relevant local system as $u\otimes|0\rangle+v\otimes|1\rangle$. The three Alice overlap entries come from $U_1,U_2,U_1^*U_2$, whose first factors are phases times $X,Z,Y$, respectively. For each entry, after a phase is removed, its form is $e^{i\alpha}a+e^{-i\alpha}b$, where $a=u^*\sigma_\ell u$, $b=v^*\sigma_\ell v$ are real and $\alpha$ is one of $\theta,\phi,\phi-\theta$. The squared modulus is
$$
\cos^2\alpha(a+b)^2+\sin^2\alpha(a-b)^2\ge (a^2+b^2)/2.
$$
The squared lengths of the Pauli expectation vectors of $u,v$ are $\|u\|^4,\|v\|^4$. Therefore the three overlap entries have Euclidean norm at least $1/2$. For Bob the entries come from $U_1^*,U_2^*,U_1 U_2^*$ up to conjugation or transpose conventions, which just reverses phases or conjugates the vector in this calculation. The same lower bound holds.

Returning to $H$ changes $U_2$ in operator norm by
$$
|\sin\phi|\,\|H-Z\|=\frac{\sqrt3}{2}\sqrt{(7/25)^2+(1/25)^2}=\sqrt{3/50}.
$$
In either direction precisely two of the relative-gate overlaps can change, by at most this norm each. The resulting overlap vector still has norm at least $1/2-\sqrt{3/25}>0$. A perfect one-way protocol would have to provide a nonzero rank-one first effect with zero overlaps. Indeed, every first outcome must leave orthogonal conditional states on the receiving party, and refining a positive first effect into rank-one terms leaves each conditional vector in the corresponding conditional support. Each nonzero term occurs with positive probability on all three maximally entangled inputs. The positive overlap gap rules out such a term.

Run `python3 check_tags.py` for the exact arithmetic in the Gram matrix, the exclusion direction and the overlap-gap bound. The feasibility criterion concerns this tag protocol. The example and criterion do not settle discrimination for arbitrary triples.

## A case requiring a different first measurement

Keep the displayed matrices and tilt $H$, and instead take $\theta=\pi/12$, $\phi=\pi/6$. They still form an irreducible orthogonal triple by the same simple-spectrum and connectivity argument. At $H=Z$ the coefficient bound for the three squared overlaps becomes $2\sin^2(\pi/12)(a^2+b^2)$, so the overlap-vector norm is at least $\sin(\pi/12)$. The change at the displayed tilt has norm at most $\sqrt2\sin(\pi/6)\|H-Z\|=1/5$ for the overlap vector. Since $\sin^2(\pi/12)=(2-\sqrt3)/4>1/25$, both one-way directions still fail.

The pure-tag exclusion step also fails in this case. In the original tag basis each $B_j$ rotates a Bloch direction $r$ by an angle of at most $2\phi=\pi/3$, so $r\cdot R_j r\ge1/2$ for all three labels. Every convex combination stays in this open hemisphere. The common left multiplication used in the criterion merely rotates the entire configuration. Thus neither a common reducing plane nor projective preparation and exclusion on the tag supplies the protocol for this explicit input. The [correlated first measurement](product-protocol.md) solves this positive-Gram example in two messages.
