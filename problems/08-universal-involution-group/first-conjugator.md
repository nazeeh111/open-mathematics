# The first conjugator equation and upper-central elements of weight six

**Subsequent result.** The [full finiteness proof](README.md) now identifies the universal group with its order-$2^{268}$ image. The account below records the scope of this intermediate calculation.

In the universal group $G=G_4$ put
$$
X=[a,b],\quad Y=[X,c],\quad D=[X,d],\quad t=[Y,d],\quad s=[t,a],\quad P=[Y,D].
$$
Commutators use $[x,y]=x^{-1}y^{-1}xy$ and associate to the left. Every bracket of square-one elements is square-one and symmetric. We prove the ordinary identity
$$
[s,a^b]=[P,a]=B_1B_4,\qquad
 B_1=[Y,a,d,b,a],\quad B_4=[D,a,c,b,a].
$$
This settles the first conjugator $h=b$ in the [bounded orbit test](orbit-horizon.md). The [three central tests and 64 other conjugator equations](orbit-centralizer-equations.txt) are sufficient. Below we also dispense with two of those equations in a further quotient. The unrestricted order remains open.

## Centers of overlapping triples

In the universal rank-three group the three elements $[[x,y],[x,z]]$, with the repeated letter chosen successively as $x,y,z$, generate the entire fourth lower-central subgroup. It equals the center and has order eight. The [table check](shared_centers.py) verifies both equalities in the [exact rank-three model](rank-three-certificate.md). Consequently in any admissible group a triple whose three basic pair commutators commute with one another has class at most three.

If a square-one element $u$ centralizes two of the three marks, it centralizes the fourth term of their triple. The [Lean proof](lean/TripleCenterGuard.lean) checks all three commutations using the ordinary rank-three laws in the adjacent marking. In particular, the fourth terms of any two marked triples sharing two marks commute elementwise. Each generator of either fourth term is square-one and centralizes both shared marks.

We also use two identities. When $u,v$ commute, their triple with a square-one $h$ has class at most three. Hence $[u,h,v]=[u,[h,v]]$ by Jacobi, with signs immaterial for square-one commutators. When $u$ commutes with square-one $x,y$, we have $[u,[x,h,y]]=[u,h,x,y]$. The [ordinary adjacent table](adjacent_relative_table.py) gives endpoint 102 for both words with marks $(u,x,y,h)$. Erasing $u$ annihilates both, so their values agree in every such marking. The same identity gives $[s,a^b]=[s,X]=[P,a]$: use $a^b=aX$, $[s,a]=1$, and then $(u,x,y,h)=(X,Y,a,d)$.

## Proof of the coefficient identity

Put $K=[a,c]$, $J=[a,d]$, and
$$
U=[Y,a]=[X,K],\qquad V=[D,a]=[X,J],\qquad T=[K,J].
$$
The equalities for $U,V$ use the commuting pair $X,a$. The elements $U,V,T$ lie in the fourth terms of the triples on $a,b,c$, on $a,b,d$, and on $a,c,d$, respectively. They commute pairwise by the shared-mark result. Also $P$ belongs to the fourth term of the triple on $X,c,d$. The element $U$ commutes with $X,c$ and $V$ commutes with $X,d$, so both commute with $P$.

The three basic pair commutators in $\langle Y,D,a\rangle$ are $P,U,V$. Hence the triple has class at most three, and Jacobi gives the exact equality
$$
[P,a]=[U,D]\,[V,Y].
$$
Likewise $\langle X,K,J\rangle$ has class at most three. Its central elements
$$
R=[U,J],\qquad S=[V,K],\qquad H=[T,X]
$$
satisfy $RS=H$. Since $T$ commutes with $a$, the commuting-pair identity gives $H=[T,b,a]$, central in the class-three triple on $T,b,a$. Thus $[H,b]=1$. As $H$ also commutes with $R,S$, it follows that $[R,b]=[S,b]$.

In $F=\langle a,b,d\rangle$ set $E=[b,d,a]$ and $F_1=[d,a,b]$. Jacobi in degree three gives $D=EF_1 z$ with $z\in\gamma_4(F)$. The factors commute since $F$ has class four. The element $U$ commutes with $z$ by the shared-mark result, since $U$ centralizes $a,b$. In the adjacent group on $U,b,a,d$ the class is at most five. There $[U,E]$ has local weight four and $F_1$ has local weight three. They commute. The ordinary product formula for commutators therefore gives
$$
[U,D]=[U,E][U,F_1]=B_1 [R,b].
$$
The last step uses the endpoint-102 identity for $[U,E]$ and the commuting pair $U,b$ for $[U,F_1]=[U,[J,b]]$. Interchanging $c,d$ gives
$$
[V,Y]=B_4 [S,b].
$$
The remaining factors $[R,b]=[S,b]$ are square-one. They commute with $B_1,B_4$ because the latter lie in $Z_4(G)$ and the former lie in $\gamma_7(G)$. The cancellation proves the claimed identity. Here upper-central membership of the coefficients is the [ordinary lift result](upper_central_automorphisms.md).

## Two families of upper-central lifts

The element $P$ commutes with $c,d$ in the rank-three group on $X,c,d$. Its commutator with $a$ is in $Z_4(G)$ by the identity just proved. Interchanging $a,b$ fixes $X,P$ and proves the same for $b$. Hence $P\in Z_5(G)\cap\gamma_6(G)$.

For $R=[[X,K],J]$ we have $R\in Z_6(G)\cap\gamma_6(G)$. To prove this, conjugate $d$ by $a$ while fixing all other marks. This is an involutory automorphism, sending $D$ to $D^a=DV$ and fixing $Y$. Since $[P,V]=1$, its image of $P$ is $[Y,V]P$. Both $P$ and its image lie in $Z_5(G)$, so $[Y,V]\in Z_5(G)$. The identity $[V,Y]=B_4[R,b]$ now puts $[R,b]$ in $Z_5(G)$. Interchanging $b,c$ fixes $R$, so the same holds for $[R,c]$. All of $X,K,J$ commute with $a$. Finally the exact class-three Jacobi identity expresses $R$ as the product of the analogous two words with $d$ in their first pair of indices after $a$. Each commutes with $d$ modulo $Z_5(G)$ by the already established first-pair case. Thus all four marking commutators of $R$ lie in $Z_5(G)$.

## A finite normal subgroup with image of order $2^{160}$

Let $N$ be the ordinary normal closure of the 116 earlier lifts and of the following finite list. Take the marking permutations of $P,R$, followed by zero, one or two substitutions that conjugate one mark by another and fix the other marks. Each substitution is an actual automorphism. Every seed of $N$ is square-one and belongs to $Z_6(G)\cap\gamma_6(G)$. This intersection is abelian since $[Z_j,\gamma_j]=1$. The conjugates generate an elementary abelian group. It is finite: adjoining to the seeds all successive marking brackets through length five gives a finite generating set stable under conjugation by the marks, because length-six tails vanish.

Write $M$ for the maximal finite image of $G$. In $M$ the image of $N$ has binary rank 160. The [filtered computation](polarized_layer_image.py) uses the [exact class-eight group](class8_filtered_lower.md). Through degree eight the successive dimensions in lower-central degrees six, seven and eight are as follows.

| Included words | Six | Seven | Eight |
|---|---:|---:|---:|
| Earlier 116 lifts | 0 | 24 | 48 |
| Add permutations of $P,R$ | 14 | 24 | 48 |
| Add one partial conjugation | 14 | 44 | 52 |
| Add two partial conjugations | 14 | 44 | 58 |

In the elementary sixth term the difference between a partial conjugation and the identity raises the lower-central weight by at least one. Indeed the lower-central Lie ring is generated in degree one, and the substitution fixes that degree. Consequently any three successive differences vanish in the class-eight calculation. The space displayed is stable under all further partial conjugations and hence under inner conjugation; the earlier 116-dimensional image was already invariant under these substitutions. In $M$ the earlier lifts contain all of $\gamma_9(M)$ in their image, with rank 44. Thus the full image is normal and has dimension $14+44+58+44=160$.

The ordinary quotient $G/N$ is finite exactly when $G$ is finite. Its largest finite image has order **$2^{108}$** and class eight: every finite image of $G/N$ factors through $M/\pi(N)$, which attains the order. The surviving ranks in degrees six, seven and eight are $30,16,2$. In particular all 160 independent image directions have commuting square-one lifts in $G$, giving an embedded elementary abelian subgroup of that rank. The argument leaves the actual order of $G/N$ open.

In $M/\pi(N)$ the orbit of $s$ has 128 elements. Its marking-distance shells have sizes $1,3,6,12,21,29,28,17,7,3,1$. Its span is elementary abelian of rank twelve, with the conjugates through distances zero, one, two and three spanning ranks $1,4,10,12$. Applying the [orbit proof](orbit-horizon.md) with this finite $N$ gives two tests in **$G/N$**. Finiteness is equivalent to exactly 128 distinct conjugates of $sN$ through radius eleven. Equivalently the conjugates through radius four must generate a subgroup of order $2^{12}$. The class-eight calculation checks the finite-image side of these tests.

## Two further conjugators modulo the hypercenter

Write $A_c=\langle X^{\langle a,b,c\rangle}\rangle$ and define $A_d$ analogously. In the exact class-four triple, $A_c=\langle X,Y,[Y,a],[Y,b]\rangle$ is elementary abelian. Indeed $X$ centralizes $a,b$, $Y$ centralizes $c$, and the last two generators are central. The same argument works for $A_d$.

In $G/Z_5(G)$ the images of $A_c,A_d$ commute. For their displayed generators the only mixed brackets requiring proof are $[Y,D]=P$ and the brackets of $Y$ with $[D,a],[D,b]$ or of $D$ with $[Y,a],[Y,b]$. The latter all lie in $Z_5(G)$ by the preceding automorphism argument and marking interchanges. Brackets between the remaining fourth-term generators vanish by the shared-mark result.

Conjugating the whole $a,b,c$ triple by $h\in\langle a,b,c\rangle$ and fixing $d$ defines an automorphism preserving $A_c$. Consequently $A_c$ centralizes $[X^h,d]$ modulo $Z_5(G)$ for every $h$. Since it also centralizes $X^h$, it centralizes $A_c^d$ modulo $Z_5(G)$. In that quotient $t=[Y,d]$ centralizes $A_c$. It also centralizes $A_d$, because $Y$ centralizes $A_d$ there and $d$ normalizes $A_d$. Since $a$ normalizes both subgroups, $s=[t,a]$ centralizes both modulo $Z_5(G)$.

For $h=c,d$ the element $a^{bh}=a^hX^h$ therefore centralizes $s$ modulo $Z_5(G)$. Here $X^h\in A_h$, and $[s,a^h]\in Z_4(G)$ by the [proved local identities](orbit-horizon.md). These are the conjugator tests $bc,bd$. This proves upper-central membership of their left sides. The specific coefficient products in those two rows have only been verified in $M$.

The three rows $b,bc,bd$ may accordingly be dropped from the 68 literal equations for deciding finiteness. To justify sufficiency, take the quotient by the full hypercenter. The other 65 equations, the three unconditional upper-central memberships, and the orbit argument give a finite orbit of the image of $s$. Its automorphic images also have finite orbits there, since the hypercenter is characteristic. The [finite-index argument](fifth-term-pairing.md) gives finiteness of this quotient. Thus the hypercenter has finite index and is finitely generated; in this finitely generated group the union of the finite upper-central terms is already the hypercenter. Its finite generating set lies in a common term. The quotient is a finite nilpotent image of $G$, so $G$ is nilpotent and, being finitely generated by involutions, finite. Necessity follows from $G=M$ in the finite case.

Run the following from this problem directory.

    python3 adjacent_relative_table.py
    python3 shared_centers.py
    lean/verify_rank_three.sh
    python3 polarized_layer_image.py

The [Lean coefficient theorem](lean/FirstConjugatorCoefficients.lean) proves the full identity $[s,a^b]=B_1B_4$ in every four-mark admissible model. Its proof uses the verified rank-three identities, the shared-mark guard and a 233-edge adjacent table certificate. Its only reported axioms are Lean’s standard `propext` and `Quot.sound`. The upper-central series deductions and the rank-160 image calculation use the ordinary group argument and Python. The unrestricted order remains open. Nazeeh Abdul-Hadi specified the universal problem and the requirement for an ordinary-group argument. Codex developed the deductions and computational certificates.
