# Discriminating three Bell states with local qubit tags

Alice holds one payload qubit. Bob holds the other payload qubit and a tag qubit. The three hypotheses are
$$
\psi_i=((I\otimes P_i)\Phi_2)\otimes t_i,
\qquad (P_0,P_X,P_Z)=(I,X,Z),
$$
where $t_i$ are unit tag vectors and $\Phi_2=(|00\rangle+|11\rangle)/\sqrt2$. Write $r_i$ for the tag Bloch vectors.

**Theorem.** The hypotheses admit exact LOCC discrimination with almost-sure finite termination if and only if $0\in\operatorname{conv}\{r_0,r_X,r_Z\}$. When this holds, one message from Bob to Alice suffices. The necessity proof concerns exact terminating protocols, including ones with no uniform round bound. The separate [qubit closure theorem](qubit-closure.md) shows that failure of the criterion entails a strictly positive error even in the unrestricted LOCC closure.

## Sufficiency

If the Bloch vectors enclose zero, take nonnegative weights $p_i$ summing to one with $\sum_i p_i r_i=0$. The three tag effects $2p_i|t_i^\perp\rangle\langle t_i^\perp|$ sum to identity. On the outcome indexed by $i$, its label is excluded. Before sending anything, Bob measures his payload in a basis that distinguishes the remaining two Bell hypotheses with Alice's final readout. Such a basis can be chosen with Bloch axis perpendicular to the traceless relative Pauli axis. Then on either Bob payload result, the two remaining Alice vectors are orthogonal. Bob sends both his tag and payload outcomes, and Alice reads the label. An orthogonal pair of tags already suffices, since their antipodal Bloch vectors enclose zero.

## A necessary detector bound

The following bound handles repeated tags and places the result relative to the pure-state detector test. Put $N=\sum_i r_i$ and write $T_i=P_i\otimes t_i$ for the isometric encodings from Alice's payload into Bob's two qubits. The normalized coefficient matrices are $T_i/\sqrt2$. The [all-rank detector bound](detector-bound.md) gives
$$
\alpha=\frac12\left\|\sum_i T_iT_i^*\right\|_{\mathrm{op}}
=\frac{3+\|N\|}{4}.
$$
In particular all pure-state detector inequalities hold when $\|N\|\le1$.

For $\|N\|>1$, the first detector inequality fails. Choose a unit tag $t$ maximizing $L=\sum_i|\langle t,t_i\rangle|^2=(3+\|N\|)/2$, and take $\sqrt{p_i}=|\langle t,t_i\rangle|/\sqrt L$. Attach Bell detectors with encodings $D_i$ whose transposes are $P_i^*$ times a phase that makes $\langle t,t_i\rangle$ nonnegative after multiplication. For a zero overlap its detector is arbitrary. Apply the coherent input coefficient matrix
$$
\frac12\sum_i\sqrt{p_i}(T_i\otimes D_i)
$$
to $\operatorname{vec}(I_2)/\sqrt2$. The tensor-vector identity gives terms proportional to $\operatorname{vec}(T_i D_i^T)$. Projecting these vectors onto the receiver's common tag $t$ gives a norm of $\sqrt L/2$. The input's largest squared Schmidt coefficient is therefore at least $L/4=(3+\|N\|)/8>1/2$. The output Bell ensemble has first partial sum $1/2$. The [detector argument](detector-test.md) excludes even perfect separable discrimination.

If two tag rays coincide, $N=2r+s$, where $r,s$ are unit vectors. Its norm exceeds one unless $s=-r$. That exception is already solved by an orthogonal pair of tags. This handles every repeated-ray case. The rest of the proof can assume pairwise distinct tag rays and nonzero overlaps between tags.

## Stopping at the first informative Alice operation

Before Bob acts, every Alice effect that preserves the three orthogonalities is scalar. Indeed, the three nonzero tag overlaps multiply zero-expectation constraints for the three Pauli axes. More generally, until her first nonscalar effect, Alice's retained operations are proportional to isometries and can be absorbed into a change of local coordinates. Bob can combine all his earlier operations along each history into a cumulative effect $F$ on his payload and tag. Alice's scalar outcome probabilities can be included as weights in $F$.

On a successful history at which Alice can make her first nonscalar move, write $K_{ij}=T_i^*FT_j$. Its trace is zero because the surviving states are orthogonal, with equations involving a vanished label automatic. The nonscalar preserving effect has a nonzero Bloch vector. Its direction also gives a projective Alice measurement preserving all the overlaps, since both complementary rank-one projectors are in the real linear span of the effect and identity. Thus for some orthonormal pair $u,v$ in encoding coordinates, both collections
$$
\{\sqrt F(P_i u\otimes t_i)\}_i,qquad
\{\sqrt F(P_i v\otimes t_i)\}_i
$$
are pairwise orthogonal, allowing zero vectors. Alice could perform this projective measurement and tell Bob the result, after which his vectors suffice to read the label. If a history finishes before any nonscalar Alice move, its effect kills at least one label and has this same property. In fact an orthogonality-preserving effect killing one label always admits a terminal Alice basis, since the remaining overlap imposes at most two real constraints on a Bloch direction.

Stopping the actual protocol at those histories therefore gives a Bob POVM of effects with this property. For protocols with no uniform round bound, sum their stopping effects. The residual positive effect for a history that never stops has expectation zero on every input by almost-sure finite termination. The sum of the three original Bob marginals is positive definite, because two distinct tag rays span the tag qubit. Thus the residual operator is zero, so the stopping effects are complete.

## Characterizing the stopping effects

The distinct tag rays admit a nonzero linear dependence $\sum_i k_i t_i=0$ with all $k_i\ne0$. Fix a stopping effect $F$ and a terminal basis $u,v$ as above. For any payload vector $s$, the two vectors
$$
\sum_i k_i\langle P_i u,s\rangle(P_i u\otimes t_i),\qquad
-\sum_i k_i\langle P_i v,s\rangle(P_i v\otimes t_i)
$$
are equal. Subtracting them gives $\sum_i k_i s\otimes t_i=0$. Their squared norms after $\sqrt F$ are equal, and each norm is a diagonal sum by terminal orthogonality. Write
$$
w_i=\|\sqrt F(P_i u\otimes t_i)\|^2,\qquad
w_i'=\|\sqrt F(P_i v\otimes t_i)\|^2.
$$
Equality for every $s$ gives the matrix identity
$$
\sum_i |k_i|^2w_i|P_i u\rangle\langle P_i u|
=
\sum_i |k_i|^2w_i'|P_i v\rangle\langle P_i v|.
$$
If $r$ is the Bloch vector of $u$, the traceless parts yield
$$
r_x(\ell_0+\ell_X-\ell_Z)=0,\qquad
r_y(\ell_0-\ell_X-\ell_Z)=0,\qquad
r_z(\ell_0-\ell_X+\ell_Z)=0,
$$
where $\ell_i=|k_i|^2(w_i+w_i')\ge0$.

If at least two coordinates of $r$ are nonzero, these equations force some $\ell_i=0$. Then $F$ annihilates the entire Bob support of label $i$, because $P_i u,P_i v$ span the payload. Otherwise $r$ is a Pauli axis. For the $X$ axis the pair $0,X$ shares a payload ray on either Alice outcome, for the $Z$ axis the pair is $0,Z$, and for the $Y$ axis it is $X,Z$. The common payload rays for the two outcomes are orthogonal. The two corresponding diagonal payload blocks of $F$ must therefore each make that pair's tag vectors orthogonal.

Thus an orthogonality-preserving effect is usable at a stopping history exactly when it kills at least one label or its terminal overlap equations hold for one of the three Pauli bases. This is a union of linear positive-semidefinite cones. Every such effect has
$$
\operatorname{tr}_{\mathrm{payload}}F
\in\operatorname{cone}\{ |t_i^\perp\rangle\langle t_i^\perp|:i=0,X,Z\}.
$$
For an excluded label this follows because the partial trace annihilates its tag. For a Pauli basis, each positive tag block that makes the indicated pair orthogonal is a nonnegative combination of the two complementary tag projectors. To see this, express the positive form in the basis of the two independent tag vectors. It is diagonal there, so its rank-one terms are projectors along the two dual directions, each perpendicular to the other tag. Adding the two payload blocks gives the claimed cone membership.

Completeness of the stopping effects implies that their tag partial traces sum to $2I_2$. The cone of the three complementary projectors is closed, so it contains $I_2$ even for an unbounded sequence of stopping effects. Taking trace and traceless parts is exactly the condition that the tag Bloch vectors enclose zero. This proves necessity.

## A subcritical example with no exact protocol

Use three tags
$$
t_j=\sqrt{3/5}\,|0\rangle+e^{2\pi i j/3}\sqrt{2/5}\,|1\rangle
\qquad (j=0,1,2).
$$
Their Bloch triangle lies in the plane at height $1/5$, so it misses the origin. Their Bloch sum has norm $3/5$. Every pure-state detector inequality therefore holds, but the stopping-effect theorem excludes exact terminating LOCC. This example separates the detector threshold from the exact discrimination criterion for the Bell-tag model.
