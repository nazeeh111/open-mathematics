# A denominator occurring at one stage

Use the normalized rational stages from [the lattice reduction](lattice-restriction.md). Write $H(s)=D R(s)$, where $D=\operatorname{diag}(1,z)$ and $R(s)=\left(\begin{smallmatrix}1&-s\\s&1\end{smallmatrix}\right)$. A dyadic parameter has reduced denominator a power of two, including one. Write $m$ for the odd part of the length.

**Theorem.** Suppose exactly one parameter has a non-dyadic reduced denominator, and write it as $t/d$ with $d>0$. The odd part of $d^2+t^2$ divides $m$. In particular $d^2+t^2\mid 2m$, independently of the number of other stages and of the power of two in the length.

## A prime-by-prime proof

The full product matrix $M$ has integral polynomial entries: its first column is the signed disjoint-support vector $(A,B)^T$, and its second is $(-B^*,A^*)^T$ with the common reversal width, as follows by induction on the stages. The constant coefficient of the upper left entry of any product of normalized stages is one, including the empty product. Also $\det H(s)=z(1+s^2)$ and $n=\prod(1+s^2)$.

More generally, fix an odd prime $r$ dividing just one stage denominator. Write that stage as $H(t/d)$, put $e=v_r(d)>0$, and factor $M=L H(t/d) R$. Work over the ring of rationals with denominator coprime to $r$. The matrices $L,R$ have coefficients in this ring. The matrix $K=dH(t/d)$ is invertible over the field $\mathbb F_r(z)$ after reduction, since its determinant reduces to $t^2z\ne0$. From $LKR=dM$, every coefficient on the left is divisible by $r^e$. Multiplying by the adjugate of $L$ gives the same divisibility for $\det(L)KR$. The reduction of $KR$ is nonzero since $R$ has a unit coefficient and $K$ is invertible modulo $r$. Thus the scalar factor of the monomial $\det L$ is divisible by $r^e$. Multiplication on the right by the adjugate of $R$ gives the same result for $\det R$. When $r\nmid n$, both valuations equal $e$, by the determinant of $M$.

Under the theorem's hypothesis put $d=2^b D_0$ with $D_0$ odd. Let $U,V$ be the products of the odd parts of the primitive norm numerators of the dyadic stages to the left and right. Their denominators are powers of two. Applying the preceding argument to every prime power in $D_0$ gives $D_0\mid U$ and $D_0\mid V$. The norm product gives exactly
$$
 m=(U/D_0)(V/D_0)\,\operatorname{oddpart}(d^2+t^2).
$$
A primitive sum of two squares has at most one factor of two. This proves the theorem.

## Positions of the compensating stages

The same prime-by-prime hypothesis has a stronger consequence about order. Call a stage with parameter integral at $r$ *singular modulo* $r$ when its residue $a$ satisfies $1+a^2=0$. By the determinant argument there is at least one on either side of the denominator. Take the closest on each side, with residues $a,b$ on the left and right. The list of intervening residues on the right of the denominator is the reverse of the list on the left, with each residue negated; also $b=-a$. All zero-parameter stages count in these lists.

To see this, reduction of $K$ is a nonzero scalar times $G=D\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$. A singular stage of residue $b$ maps onto the line of slope $bz$ and a singular stage of residue $a$ has kernel of slope $-a$. Consecutive singular stages with no denominator between them have nonzero product across the connecting nonsingular stages: the latter act on a slope $s$ by $s\mapsto z(q+s)/(1-qs)$, preserving slopes regular and zero at $z=0$. Such a slope cannot be the nonzero constant $-a$. Factoring the chain at its rank-one stages, the only scalar factor that can vanish therefore connects the two specified stages across $G$. It must vanish because $dM=0$ after reduction.

Let $P,Q$ be the intervening nonsingular words on the left and right. We require $PGQ$ to take slope $bz$ to $-a$. Projectively, $G^{-1}H(q)^{-1}G=H(-q)$, and $G^{-1}$ takes slope $-a$ to $-az$ since $a^2=-1$. Thus $Q$ acting on $bz$ gives the same slope as the reverse sign-negated word of $P$ acting on $-az$. On either side the coefficient of $z$ in the resulting slope equals the outermost parameter. This identifies a nonsingular stage and lets us invert it. A bare endpoint has coefficient whose square is $-1$, so both words must run out together. Equality of their remaining slopes gives $b=-a$.

## Consequences at odd part 65

Every odd denominator prime is 1 modulo 4: the global norm product forces the prime to divide a primitive sum of two squares. For $m=65$ the theorem forces $d^2+t^2\mid130$. Hence $d\le11$, its only possible odd prime divisor is 5, and $d=5$ or 10. Checking the divisors of 130 gives $d=5,\ |t|=1$. Consequently the only possible isolated non-dyadic rotation parameter at **every** length $2^a\cdot65$ is $\pm1/5$.

Here $UV=125$ and $5\mid U,V$, so the dyadic stages outside $0,\pm1$ have odd norm factors either 5 and 25, or 5, 5 and 5. A reduced dyadic parameter with odd norm factor 5 has magnitude $1/2,2$ or 3; with factor 25 it has magnitude $3/4$ or 7. This follows by writing its primitive norm numerator as 5, 10, 25 or 50 and enumerating the square decompositions. The first and last exceptional parameters are strictly between $-1$ and 1, by the endpoint argument in the lattice reduction. They must be dyadic. In the two-factor case they are $\pm1/2,\pm3/4$, in either order and with the same sign by the modular reflection at 5. In the three-factor case they both have magnitude $1/2$, and the third dyadic exception has magnitude $1/2,2$ or 3. The [unrestricted fold enumeration](length130/README.md) separately excludes length 130.

[SingleDenominator.lean](lean/SingleDenominator.lean) verifies the magnitude $1/5$ from the norm and prime-factor constraints and the two possible dyadic endpoint magnitudes from the stated norm bound. The determinant valuation and word-reflection arguments are proved above. Run Lean from the pinned Lean directory with warnings treated as errors.
