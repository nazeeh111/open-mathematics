# PPT discrimination of Bell states with local tags

Consider three distinct two-qubit Bell payloads $\beta_i$ with pure qubit tags $t_i$ on Bob, so the hypotheses are $\beta_i\otimes t_i$, $i=0,1,2$. Write the tag projections as $P_i=|t_i\rangle\langle t_i|=(I+r_i\cdot\sigma)/2$, where $r_i$ are unit Bloch vectors.

**Theorem.** Perfect PPT discrimination is possible exactly when $\|\sum_i r_i\|\le1$. On the boundary $\|\sum_i r_i\|=1$, let $t$ be the top eigenvector of $\sum_iP_i$. If $0<|\langle t,t_i\rangle|^2<1$ for all three tags, perfect separable discrimination is impossible. The other boundary cases admit LOCC discrimination.

## Pauli twirl and necessity

The bilateral Pauli twirl on the payload leaves its four Bell projections $B_\mu$ fixed and deletes off-diagonal blocks in that basis. It preserves PPT, separability, and every hypothesis probability. Thus the three effects can be taken as
$$
M_i=\sum_{\mu=0,1,2,*}B_\mu\otimes F_{i,\mu},\qquad
F_{i,\mu}\succeq0,\qquad\sum_iF_{i,\mu}=I .
$$
Here $*$ denotes the unused fourth Bell state. Perfect discrimination requires $F_{i,i}t_i=t_i$ and $F_{i,j}t_j=0$ for every other occupied $j$. Equivalently $F_{i,i}=P_i+\eta_i(I-P_i)$ and $F_{i,j}=f_{ij}(I-P_j)$ for $i\ne j$, with $\eta_i,f_{ij}\ge0$.

The qubit reduction map on Alice, $M\mapsto I_2\otimes\operatorname{tr}_A M-M$, is a local unitary conjugate of partial transpose on Alice because $Y X^T Y=(\operatorname{tr}X)I-X$ for $2\times2$ matrices. For the twirled effects, PPT is therefore equivalent to
$$
2F_{i,\mu}\preceq S_i:=\sum_\nu F_{i,\nu}\quad\text{for every }i,\mu .
$$
Using the occupied diagonal blocks and summing over $i$ gives
$$
2\sum_i P_i\preceq 2\sum_i F_{i,i}\preceq \sum_i S_i=4I .
$$
This is exactly the claimed norm bound.

## Construction on the boundary

When $\|\sum_i r_i\|=1$, choose an ordered tag basis $t,t_\perp$ in which $\sum_iP_i=\operatorname{diag}(2,1)$. Write
$$
P_i=\begin{pmatrix}a_i&z_i\\\bar z_i&b_i\end{pmatrix},
\qquad a_i=1-b_i,\qquad
\sum_i b_i=1,\qquad \sum_i z_i=0 .
$$
For distinct $i,j,k$, purity gives $|z_i|^2=a_i b_i$ and the zero sum gives
$$
2\operatorname{Re}(z_i\bar z_j)=|z_k|^2-|z_i|^2-|z_j|^2=-2b_i b_j .
$$
If any $b_i$ is zero, its tag equals $t$ up to phase, and the remaining two tag projections sum to $I$. They are orthogonal. If any $b_i=1$, the other two are zero, so this argument still applies. Bob measures the tag in the orthogonal pair's basis. Each outcome excludes one label, and a local discrimination of the two remaining Bell states completes the protocol.

Otherwise all $a_i,b_i>0$. Put $Q_i=I-P_i$, $P_\perp=|t_\perp\rangle\langle t_\perp|$, and define
$$
\begin{aligned}
F_{i,i}&=P_i,\qquad F_{i,j}=\frac{b_i}{a_j}Q_j\quad (j\ne i,\ j\ne *),\\
C_i&=\sum_{j\ne i,\ j\ne *}\frac{b_i}{a_j}Q_j,\\
F_{i,*}&=P_i-C_i+2b_i P_\perp,\qquad H_i=P_i+b_i P_\perp .
\end{aligned}
$$
Every occupied column sums to $I$, since $\sum_{i\ne j}b_i=a_j$. The unused column sums to $\sum_iP_i-\sum_iQ_i+2P_\perp=I$. The row sum is $2H_i$.

To check positivity and PPT, use the two remaining occupied indices $j,k$. The matrix $H_i-F_{i,j}$ has diagonal entries $b_k/a_j,b_i$ and determinant zero. The matrices $H_i-F_{i,*}=C_i-b_iP_\perp$ and $F_{i,*}$ both have bottom diagonal entry $b_i>0$ and determinant $2b_i^2 b_jb_k/(a_j a_k)$. These determinants follow by expanding the off-diagonal norms using $\operatorname{Re}(z_i\bar z_j)=-b_i b_j$. Hence all three matrices are positive. The remaining checks are $F_{i,i},F_{i,j}\succeq0$ by definition and $H_i-F_{i,i}=b_iP_\perp\succeq0$. This verifies all effects and all PPT inequalities.

For a triple in the strict interior, choose a Bloch axis $n$ so that no tag is orthogonal to either eigenvector of $n\cdot\sigma$. Apply the two families of positive local filters $\sqrt{I+x n\cdot\sigma}$ and $\sqrt{I-y n\cdot\sigma}$ to the tags, with $x,y$ varying separately from zero to one. At zero the tag-vector sum has norm less than one. At one all three normalized tags in each family coincide, so its norm is three. The intermediate value theorem gives $x,y\in(0,1)$ for which both families reach the boundary. Multiply the two effects by $y/(x+y)$ and $x/(x+y)$, respectively, to make a complete Bob measurement. Each branch now admits the boundary PPT POVM. Pulling those effects back through the local filters preserves positivity under Alice partial transpose. This completes the PPT construction.

## No separable measurement on the nondegenerate boundary

Retain the top tag vector $t$ and assume $0<b_i<1$ for all three indices. For **any** perfect PPT POVM after the Pauli twirl, the inequalities $S_i-2F_{i,i}\succeq0$ and $F_{i,i}-P_i\succeq0$ saturate on $t$. Indeed,
$$
\sum_i\bigl(S_i-2F_{i,i}\bigr)+2\sum_i\bigl(F_{i,i}-P_i\bigr)
  =4I-2\sum_iP_i
$$
annihilates $t$, and every term on the left is positive. Since $\langle t,(I-P_i)t\rangle=b_i>0$, this forces $F_{i,i}=P_i$. In addition it forces $(S_i/2-F_{i,i})t=0$. No choice of the unused blocks is assumed here.

Suppose the twirled $M_i$ are separable and decompose $M_i$ into positive rank-one product summands. Consider one nonzero summand $|u\rangle\langle u|\otimes|b\rangle\langle b|$, with $u$ unit on Alice and the weight absorbed into $b$ on Bob. Relabel the Bell payload by a Pauli on Bob so that label $i$ becomes the identity Bell state. The two other occupied labels correspond to distinct Pauli axes $j,k$ and the unused label to the remaining axis $\ell$. Denote their Pauli matrices by $\sigma_j,\sigma_k,\sigma_\ell$. One can choose Bell phases so the Bell vector for axis $\nu$ has coefficient matrix $\bar\sigma_\nu/\sqrt2$. Write $b=\sum_{p=0}^1 |p\rangle\otimes A|p\rangle$, where $A$ maps Bob's payload qubit to his tag. The projection of the product vector onto Bell block $\nu$, as a tag vector, is then $A\sigma_\nu u/\sqrt2$, with $\sigma_i=I$.

Positivity of the summands and $F_{i,i}=P_i$ give $Au=c\,t_i$ for some scalar $c$. The qubit reduction map sends this summand to the positive product operator with Alice factor $I-|u\rangle\langle u|$. The reduced effect's Bell-$i$ tag block $S_i/2-F_{i,i}$ kills $t$. Thus $Au_\perp=d\,t_\perp$ for a unit orthogonal partner $u_\perp$ and some $d$. The two wrong occupied Bell blocks annihilate the corresponding tags, so with
$$
n_\nu=\langle u,\sigma_\nu u\rangle,\qquad
m_\nu=\langle u_\perp,\sigma_\nu u\rangle,\qquad
g_\nu=\frac{\langle t_\nu,t_i\rangle}{\langle t_\nu,t_\perp\rangle},
$$
they require $d m_\nu=-c n_\nu g_\nu$ for $\nu=j,k$.

Here $|g_j|^2=b_k/b_j$, $|g_k|^2=b_j/b_k$, and $g_j\bar g_k=-1$. For the moduli, use $|\langle t_j,t_i\rangle|^2=\operatorname{tr}(P_iP_j)=b_k$ by the boundary identities. For the phase, choose $t_\nu=(\sqrt{a_\nu},\eta_\nu\sqrt{b_\nu})$ with unit $\eta_\nu$, so $z_\nu=\bar\eta_\nu\sqrt{a_\nu b_\nu}$ and $g_j=\sqrt{a_i}\bar z_j/b_j+\eta_i\sqrt{b_i}$. Expanding gives $\operatorname{Re}(g_j\bar g_k)=-a_i-b_i=-1$, and the moduli then fix the phase.

If $c=0$, the two equations force $d=0$, since at least one of $m_j,m_k$ is nonzero. This would give $A=0$, so take $c\ne0$. If $d=0$, the two Bloch components $n_j,n_k$ are zero. Thus $|n_\ell|=1$ and the unused tag amplitude $A\sigma_\ell u$ has norm $|c|$. If $d\ne0$, both $n_j,n_k$ must be nonzero, since $|m_\nu|^2=1-n_\nu^2$. The transition ratio $m_j/m_k$ is real from the two equations and $g_j\bar g_k=-1$. On the other hand, the Pauli multiplication identities give
$$
m_j\bar m_k=-n_j n_k\ \pm i n_\ell .
$$
Hence $n_\ell=0$. The same identity then gives $m_j/m_k=-n_k/n_j$, so $n_k^2/n_j^2=b_k/b_j$. Because $n_j^2+n_k^2=1$, the two wrong-label equations imply $|d|=|c|$. The unused amplitude is now $d\,m_\ell t_\perp$, still of norm $|c|$ because $|m_\ell|=1$.

In both cases, the atom contributes equal traces $|c|^2/2$ to the correct and unused Bell blocks. Summing over the atoms gives $\operatorname{tr}F_{i,*}=\operatorname{tr}F_{i,i}=1$ for each $i$. The unused column would have total trace three, contradicting $\sum_iF_{i,*}=I$ on a qubit. This excludes every perfect separable POVM. Compactness gives a positive equal-prior SEP error gap, which also persists for nearby triples of tags by continuity. A small tag filter $\sqrt{I-x\sigma_z}$, in the basis $t,t_\perp$, takes such a boundary point into the strict interior. Indeed the $z$-component of each normalized Bloch vector changes from $r_{i,z}$ to $(r_{i,z}-x)/(1-x r_{i,z})$, so the derivative of the sum's norm at $x=0$ is $-\sum_i(1-r_{i,z}^2)<0$. Thus the strict interior also contains nearby examples with perfect PPT discrimination but a strict SEP gap.

## A branch of an exactly distinguishable ququart triple

Take tilted trine tags $t_i=\sqrt{2/3}|0\rangle+\omega^i\sqrt{1/3}|1\rangle$, $\omega=e^{2\pi i/3}$. They have $\sum_iP_i=\operatorname{diag}(2,1)$ and all $b_i=1/3$. The [exact tilted-trine checker](check_tagged_ppt.py) verifies the displayed PPT effects with rational arithmetic in appropriate coordinates. The SEP obstruction is the argument above.

These tagged states arise from an orthogonality-preserving Alice projection on a ququart maximally entangled triple. Choose qubit gates $V_i$ with $V_i|0\rangle=t_i$ and use encodings $\sigma_i\otimes V_i$. Projecting the Alice tag onto $|0\rangle$ leaves the tagged Bell branch, while the distinct payloads guarantee orthogonality before projection. The [product-encoding protocol](product-protocol.md) solves the original discrimination problem using a different measurement. The boundary result leaves the full SEP criterion for tagged states in the strict interior open.

## A strict-interior separation between SEP and exact LOCC

Take the occupied Bell labels in cyclic Pauli order $X,Y,Z$, with the identity Bell state unused. The tags are proportional to
$$
t_j=(1,h\omega^j)^T,\qquad h=7/9,\qquad \omega=(-1+i\sqrt3)/2 .
$$
Their Bloch vectors form a trine at height $16/65$, so their sum has norm $48/65<1$. They are pairwise distinct, and their convex hull excludes the origin. The [Bell-tag stopping theorem](bell-tags.md) excludes exact LOCC discrimination with almost-sure finite termination. Its [measurable-transcript extension](qubit-continuation.md) also excludes an exact decoder on the transcript of a single compatible protocol. The [qubit closure theorem](qubit-closure.md) strengthens this to a strictly positive error gap for limits of LOCC protocols.

Nevertheless, the [exact product-atom certificate](check_tagged_sep.py) gives a perfect separable POVM. The certificate uses field coordinates $x+y\,i\sqrt3$ with $x,y\in\mathbb Q$. For each of six atoms of the $X$-label effect, it specifies an Alice vector $u$ and two free coordinates of the Bob payload-to-tag matrix $A$. It solves the two linear equations making $A\sigma_j u$ perpendicular to $t_j$ on the wrong occupied labels. It uses $iY$ in place of $Y$ to keep all matrix entries in the field. This phase does not affect projectors. The Pauli-twirled atom has Bell block $\tfrac12 (A\sigma_\mu u)(A\sigma_\mu u)^*$.

A bilateral payload rotation cycles the three occupied axes and fixes the unused Bell projection. Combine it with the tag rotation $D=\operatorname{diag}(1,\omega)$. This product unitary maps each hypothesis to the next up to phase. The other labeled effects are the two cyclic images of the first. Thus completeness amounts to four real coordinates in the first occupied column and two diagonal coordinates in the unused column. In the latter the off-diagonal entries sum to zero under the three tag rotations. If the first label has blocks $F_0,F_1,F_2,F_*$, the required equations are
$$
F_0+D F_2 D^*+D^2 F_1(D^2)^*=I,\qquad
3\operatorname{diag}(F_*)=I.
$$
The verifier solves those six rational equations for the six atom weights and checks that every weight exceeds $1/20$. The product generation and positive coefficients prove separability. Completeness and wrong-label annihilation prove exact identification. Run $\texttt{python3 check_tagged_sep.py}$ to reproduce the certificate.

As in the boundary example, the tagged ensemble can arise from a rank-two Alice projection on an original product-encoding ququart triple. The separation concerns the resulting branch. The [product-encoding protocol](product-protocol.md) solves the original triple by a different first measurement.
