# What the conditional Gram matrix can certify

On every orthogonal maximally entangled ququart triple, two classes of upper bounds on LOCC success have optimal value exactly one. The first consists of real polynomials of degree at most two in the entries of the conditional Gram matrix (hence up to degree four in the local effects). The second consists of positively homogeneous functions of that matrix, with no smoothness assumption. In both classes the upper bound must be separately concave in the normalized local effects. This restriction concerns a proposed route to a counterexample. It leaves the unrestricted discrimination problem open.

## Setup and four attainable values

Use trace-one positive local effects. Write Alice's physical effect as $A^T$ and Bob's as $B$. For $\psi_i=(I\otimes U_i)\Phi_4$, let
$$
G(A,B)_{ij}=\langle\psi_i,(A^T\otimes B)\psi_j\rangle
=\tfrac14\operatorname{tr}(A U_i^*B U_j).
$$
The root $(I/4,I/4)$ gives $G_*=I_3/16$. The terminal reward is $g(G)=\max_i G_{ii}$. Suppose $F(A,B)=p(G(A,B))$ is separately concave and majorizes this reward. Refining local effects splits one normalized effect into a convex combination and fixes the other. Conditional Jensen bounds equal-prior success by $16p(G_*)/3$ for every finite-round tree. The bound passes to limits of finite-output measurements and to almost-surely terminating protocols by truncation. See the [local-effect normalization and polynomial bound](locc-polynomial-degree.md).

Let $E_{ii}$ be a matrix unit on the three-dimensional label space. All four matrices $0,E_{11}/4,E_{22}/4,E_{33}/4$ are attained on pure product effects. For zero, fix any Alice ray $x$ and choose Bob's ray perpendicular to the three $U_i x$. For axis $i$, choose $x$ such that $U_i x$ is orthogonal to both other images and use Bob's ray $U_i x$. Such an $x$ exists for each chosen label by [simultaneous zero diagonals for two traceless ququart unitaries](binary-label.md). The average of the four matrices is $G_*$. The four effects may belong to different measurements.

## A full-dimensional compression

There is a unit vector $x$ for which the $4\times3$ matrix $T=[U_1x,U_2x,U_3x]$ has rank three. The finite phase argument below gives one among 27 rays in an eigenbasis of a relative unitary. This includes repeated relative spectra.

Fix this pure Alice effect. The attainable $G=\tfrac14 T^*BT$ are precisely
$$
\mathcal D_x=\{H\succeq0:\ 4\operatorname{tr}((T^*T)^{-1}H)\le1\}.
$$
Indeed, writing $T^+=(T^*T)^{-1}T^*$, the compression of any solution $B$ to the range of $T$ must equal $4(T^+)^*H T^+$. Its trace is the left side of the inequality. Conversely this positive block can be completed to trace one on the one-dimensional orthogonal complement with zero cross terms. This completion depends affinely on $H$. Thus $p$ is concave on $\mathcal D_x$, which contains an open ball in the full real space of Hermitian $3\times3$ matrices.

## The obstruction

* **Quadratic polynomials.** Fix an interior point of that ball. Concavity along each short line through it forces the quadratic coefficient in every Hermitian direction to be nonpositive. A quadratic polynomial has the same directional quadratic coefficient at every base point, so $p$ is globally concave. Applying Jensen to the four attainable values gives $p(G_*)\ge (0+3/4)/4=3/16$.
* **Positive homogeneity.** For any two positive matrices and their segment, one common positive rescaling puts the entire segment in $\mathcal D_x$. Concavity there and degree-one positive homogeneity extend concavity to the full positive cone. Equivalently, apply concavity to a sufficiently small positive multiple of the four-point configuration and divide by its scale. The same lower bound follows. It suffices to assume homogeneity along attainable rays, with $p(0)=0$.
* **A test with no degree or homogeneity restriction.** If $\operatorname{tr}((T^*T)^{-1})\le4$ for even one ray, $G_*$ itself lies in $\mathcal D_x$. Let $d_i=((T^*T)^{-1})_{ii}$. At the three attained axis matrices $H_i=E_{ii}/(4d_i)$ the reward is $1/(4d_i)$. Assign them weights $d_i/4$ and assign the remaining weight to zero. This represents $G_*$ inside a single convex fiber. Jensen gives $p(G_*)\ge3/16$. The trace test here is sufficient. The finite search below guarantees a trace bound of five.

In each conclusion $p(G)=\operatorname{tr}G$ attains equality and meets the majorant and concavity requirements. In particular an upper certificate strictly below perfect success on any input must retain information beyond the conditional Gram matrix if it is quadratic in that matrix or positively homogeneous in it. General quartic functions of the two local effects can retain such information. No implication about which physical POVMs are implementable follows from mixing abstract Gram matrices across different fibers.

## How close a single ray comes to the trace test

For every triple a ray exists with $\operatorname{tr}((T^*T)^{-1})\le5$. A sufficient condition for the sharper bound four is that, after normalizing the first gate to $I$ and diagonalizing the second gate $W$, the third gate $V$ satisfies $\sum_j|V_{jj}|^2\ge4/3$ in the chosen eigenbasis. Permutations of the gates are allowed.

The phase average uses Nathanson’s construction for the one-way error bound $2/(3d)$, which gives error at most $1/6$ here. We use its overlap estimate to bound the inverse trace on a single ray. [Nathanson, Theorem 3 and Section V](https://arxiv.org/pdf/1310.4220)

To see this, choose $x_j=e^{i\theta_j}/2$ in that basis with independent uniform cube roots of unity. A common phase drops out, leaving 27 rays. The first two columns of $T$ are orthonormal since $W$ is traceless. Put $s=|x^*Vx|^2+|x^*W^*Vx|^2$. The Gram determinant is $1-s$ and the trace of its adjugate is $3-s$. Both relative unitaries in $s$ have trace zero and the same entrywise magnitudes. Averaging the phases gives $\mathbb E s=(4-\sum_j|V_{jj}|^2)/8\le1/2$: in each squared modulus the off-diagonal terms contribute their squared magnitudes divided by 16. Choose $s\le\mathbb E s$. The determinant is positive and $(3-s)/(1-s)\le5$. When the diagonal condition holds, $\mathbb E s\le1/3$ and the bound is four. In particular the unrestricted-function trace test always works at least on the scaled logical matrix $(4/5)G_*$. Scaling back to the physical root requires an additional argument for a general nonhomogeneous function.

On the [real two-message fixture](full-rank-feedback.md), even the single vector $(1,1,1,1)/2$ gives inverse trace between 3.679 and 3.680. Thus the single-fiber test succeeds on an input where neither direction admits a perfect one-message protocol. Run `python3 feedback-chart/pencil/check_gram_certificate.py` from this folder to reproduce the interval and the 27-ray character identity using the standard library.

## Verification and contributions

The [Lean file](lean/GramCertificate.lean) checks the abstract quadratic concavity and four-point Jensen steps. The finite phase average, local quantum compression and LOCC interpretation are mathematical arguments above. Nazeeh Abdul-Hadi specified the one-copy question, unrestricted communication model, and verification and publication requirements. OpenAI Codex derived and drafted this partial certificate obstruction and used independent agent review and Lean 4 checking. The universal question has no formal proof in this packet.

To replay the formal check, use Lean 4.19.0 and mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. From that mathlib environment run `lake env lean /absolute/path/to/GramCertificate.lean` with the imported modules built. The file prints both theorems’ axiom dependencies.
