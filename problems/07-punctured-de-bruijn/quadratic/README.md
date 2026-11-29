# Quadratic trace filters

Let $F=\mathbb F_{2^n}$, let $\alpha$ generate $F^*$, and form the cycle $f(\alpha^i)$ from a Boolean quadratic $f$ with $f(0)=0$. The window condition is equivalent to the map $P(x)=(f(\alpha^j x))_{0\le j<n}$ permuting $F$ onto $\mathbb F_2^n$. In particular $f$ is balanced. With balance included, ideal correlation means $f(x)+f(zx)$ is balanced on $F$ for every $z\in F\setminus\{1\}$. The case $z=0$ encodes balance and the other cases use the extra sign $+1$ at $x=0$.

## Polar tests

For a quadratic Boolean function $h$ with $h(0)=0$, define $B_h(x,y)=h(x+y)+h(x)+h(y)$. The restriction of $h$ to the radical $R_h$ of $B_h$ is linear, and the square of the sign sum is $2^n\sum_{u\in R_h}(-1)^{h(u)}$, by writing the two arguments in the square as $x,x+u$. Therefore balance is equivalent to $h|_{R_h}\ne0$. This applies to every shift pair for ideal correlation. It applies to every nonempty subset sum of the first $n$ shift coordinates for the window condition, by character inversion on $\mathbb F_2^n$. Equivalently, for each $u\ne0$ the vector $P(u)$ must lie outside the image of $x\mapsto P(x+u)+P(x)+P(u)$. This is the criterion for the absence of collisions $P(x)=P(x+u)$.

## Multiplier normalization

For $n\ge3$, the zero support is a cyclic difference set with parameters
$(2^n-1,2^{n-1}-1,2^{n-2}-1)$. Its order $2^{n-2}$ exceeds its parameter $2^{n-2}-1$. Hall's multiplier theorem gives $2D=D+t$ for some $t$. Translating by $-t$ makes the support invariant under doubling, so a cyclic rotation makes $f(x^2)=f(x)$. Rotation amounts to multiplying the field argument by a nonzero scalar and preserves the presence of each exponent orbit. Orders one and two follow directly from the window condition. [Multiplier argument and source](../sparse11/).

On $F^*$, polynomial interpolation with exponents modulo $2^n-1$ shows that each coefficient of the normalized filter is fixed by squaring. The Boolean degree-two monomials have exponents $2^i+2^j$ in field coordinates, so the uniquely grouped orbit expansion for $n\ge3$ consists of the linear trace $\operatorname{Tr}_{F/\mathbb F_2}(x)$ and terms $\operatorname{Tr}_{F/\mathbb F_2}(x^{2^k+1})$ with $0<k<n/2$. If $n$ is even, the additional midpoint orbit gives $\operatorname{Tr}_{\mathbb F_{2^{n/2}}/\mathbb F_2}(x^{2^{n/2}+1})$. Every term occurs with coefficient zero or one. Full orbit size follows by tracking the unordered pair of exponents modulo $n$ under cyclic shifts: a nonidentity stabilizer can only interchange the pair, which requires distance $n/2$.

## One quadratic monomial and an optional linear term

Write the original filter as $f(x)=\operatorname{Tr}_{F/\mathbb F_2}(a x^d+b x)$, where $d=2^k+1$, $0<k<n$, and $a\ne0$. Put $g=\gcd(k,n)$, $Q=2^g$, $K=\mathbb F_Q$, $m=n/g$, and $E=2^k$.

For polar coefficient $c\ne0$, a nonzero $r$ belongs to the radical precisely when $c r^E+(cr)^{2^{n-k}}=0$, by nondegeneracy of the absolute trace pairing. Raising to $E$ and multiplying by $r^E$ gives the equivalent condition $cr^d\in K^*$.

**Even $m$.** The power image $H=(F^*)^d$ has index $Q+1$, since $\gcd(2^k+1,2^n-1)=Q+1$, and it contains $K^*$, since $d$ acts as squaring on $K$. A polar form with nonzero coefficient therefore has a nontrivial radical exactly when its coefficient lies in $H$. Balance at $z=0$ forces $a\in H$. Balance at other $z$ with $z^d\ne1$ forces $a(1+z^d)\in H$. Hence $1+H\subseteq H\cup\{0\}$, which by multiplication with $H$ implies closure under addition. The resulting subfield would have size $Q(Q^{m-1}+1)/(Q+1)$, which for $m>2$ is $Q$ times an odd integer greater than one. This is impossible. When $m=2$, the quadratic term is $\operatorname{Tr}_{K/\mathbb F_2}((a+a^Q)x^{Q+1})$, whose polar form has zero radical if $a+a^Q\ne0$, by the radical test and $H=K^*$. If $a+a^Q=0$, the quadratic term vanishes and a balanced filter gives a linear m-sequence.

**Odd $m$.** Now $d$ is coprime to $2^n-1$. If $b=0$, the cycle is an m-sequence because $\alpha^d$ is primitive. Suppose $b\ne0$. Since $m\ge3$, both exponent orbits are full and distinct. Multiplier normalization makes the filter $\operatorname{Tr}_{F/\mathbb F_2}(x^d+x)$. Its polar radical is $K$, since $d$ is invertible on $F^*$ and induces squaring on $K^*$. For $r\in K$, the value is $\operatorname{Tr}_{F/\mathbb F_2}(r^2+r)=0$. It fails balance by the polar test. This excludes the mixed Gold filter in every order.

## Further restrictions for arbitrary quadratic supports

Write $\sigma(x)=x^2$. For a normalized quadratic filter, the polar form equals $\operatorname{Tr}_{F/\mathbb F_2}(y\,A(\sigma)x)$, where each full quadratic orbit indexed by $k$ contributes $X^k+X^{n-k}$ to $A(X)$, and the midpoint orbit, when present, contributes $X^{n/2}$. Its radical is $\ker A(\sigma)$. The restriction of $f$ to that kernel is a Frobenius-invariant binary linear functional.

If $n$ is odd, $1$ belongs to the radical. For $r$ in the radical, linearity and Frobenius invariance give
$$
f(r)=f\Big(\sum_{i=0}^{n-1}r^{2^i}\Big)=f\big(\operatorname{Tr}_{F/\mathbb F_2}(r)\big)
$$
because the $n$ equal summands in the value sum add to $f(r)$. Thus balance is equivalent to $f(1)=1$, or an odd number of orbit terms.

If the midpoint term occurs for even $n$, then $A(1)=1$. On the radical $\sigma+1$ is invertible, by a Bézout identity between $A(X)$ and $X+1$. The invariant functional $f|_{\ker A(\sigma)}$ vanishes on the image of $\sigma+1$, hence vanishes everywhere. So a normalized balanced filter can never contain the midpoint term.

For even $n=2^v u$ with odd $u$, a balanced filter further requires $(X+1)^{2^{v-1}+1}\mid A(X)$, using the convention that every power divides $A=0$. Indeed, the relative trace to $E=\mathbb F_{2^{2^v}}$ projects the radical into its intersection with $E$. The invariant linear restriction of $f$ takes the same value at $r$ and its projection, since the latter sums $u$ conjugates with $u$ odd. On $E$, $(\sigma+1)^{2^v}=0$. If the multiplicity of $X+1$ in $A$ is at most $2^{v-1}$, the factor of $A$ coprime to $X+1$ is invertible on $E$, so the projected radical lies in $\ker(\sigma+1)^{2^{v-1}}=\mathbb F_{2^{2^{v-1}}}$. This field lies in $\mathbb F_{2^{n/2}}$, where every full trace term vanishes because its absolute trace factors through an even-degree extension. The midpoint term was already excluded, so $f$ vanishes on its radical in this case.

For even $n$, ideal correlation supplies a further condition on the polar matrix $M$ in the splitting coordinates $x_i=x^{2^i}$ on $F\otimes_{\mathbb F_2}\overline{\mathbb F}_2$. For the pair $f(x)+f(zx)$, its polar matrix has entries $M_{ij}(1+z^{2^i}z^{2^j})$. Let $P(Z_0,\ldots,Z_{n-1})$ be the Pfaffian with $z^{2^i}$ replaced by $Z_i$. Each matching uses each vertex once, so $P$ is multilinear. Substituting $Z_i=z^{2^i}$ gives a polynomial of degree at most $2^n-1$, which vanishes at every $z\in F$, since balance forces a nontrivial radical and the pair at $z=1$ is zero. The polynomial is therefore zero. Distinct subsets of variables give distinct binary exponents, so every coefficient of $P$ vanishes. The coefficient indexed by an even subset $S$ is $\operatorname{Pf}(M[S])\operatorname{Pf}(M[S^c])$, since selecting a product of $Z_i Z_j$ marks precisely the matching edges inside $S$, leaving a matching on its complement. Thus no partition into two even subsets can have both principal polar submatrices nonsingular.

## The full quadratic support in odd order

Let $n\ge5$ be odd and let $f(x)=\sum_{i<j}x^{2^i+2^j}+b\operatorname{Tr}(x)$ with $b\in\mathbb F_2$. Its quadratic part contains every quadratic exponent orbit. Write $\operatorname{Tr}=\operatorname{Tr}_{F/\mathbb F_2}$. The polar operator for $f$ is $x\mapsto\operatorname{Tr}(x)+x$, by expanding the polarization of the sum of pairs.

Take $u\ne1$ with $\operatorname{Tr}(u)=1$ and let $z=1+1/u$. A member $x$ of the polar radical for $f(x)+f(zx)$ satisfies
$$
(1+z^2)x=A+Bz,\qquad A=\operatorname{Tr}(x),\quad B=\operatorname{Tr}(zx).
$$
Thus $x=(A+Bz)u^2$. Since $\operatorname{Tr}(u^2)=1$, $\operatorname{Tr}(zu^2)=0$, and $\operatorname{Tr}(z^2u^2)=0$, the trace equations give $B=0$ with $A$ arbitrary. The radical is $\{0,u^2\}$, and the shift pair at $u^2$ is
$$
f(u^2)+f(u+u^2)=f(u)+B_f(u,u^2)=f(u)+1+\operatorname{Tr}(u^3).
$$
Ideal correlation forces this value to be one. Consequently the quadratic Boolean function $h(u)=f(u)+\operatorname{Tr}(u^3)$ vanishes on the trace-one affine hyperplane except possibly at $1$. The indicator of one point in this affine space has degree $n-1>2$ in affine coordinates, so $h$ vanishes on the whole hyperplane. Polarizing the restriction shows $B_h$ vanishes on pairs from the trace-zero linear hyperplane.

For trace-zero $x$, the polar operator of $h$ is $x+x^2+x^{2^{n-1}}$, also of trace zero. By the preceding vanishing, it lies in the annihilator of the trace-zero space under the trace pairing, which is $\mathbb F_2$. Oddness of $n$ now forces it to be zero. Squaring gives $x^4+x^2+x=0$ for every trace-zero $x$. The nonzero degree-four polynomial has at most four roots, a contradiction. The full quadratic support therefore fails ideal correlation with either choice of the linear term.

## Orders that are powers of two

Let $n=2^v$. Every balanced quadratic trace filter with ideal correlation produces an m-sequence. Work in the multiplier normalization above, so $f(x^2)=f(x)$. For $n=1$, the only balanced choice with $f(0)=0$ is the identity. Suppose $n\ge2$, write $d=n/2$ and $Q=2^d$, and let $E=\mathbb F_Q\subset F$. Balance implies $(X+1)^{d+1}\mid A(X)$. In particular $X^d+1=(X+1)^d$ divides $A$, so $E=\ker(\sigma^d+1)$ lies in the polar radical. The midpoint term is absent, and every full trace term vanishes on $E$. Hence $f(x+e)=f(x)$ for all $e\in E$.

The relative trace $L(x)=x+x^Q$ is a surjective binary linear map from $F$ to $E$ with kernel $E$. Thus $f=h\circ L$ for a Boolean function $h$ on $E$ with $h(0)=0$. A linear section of $L$ expresses $h$ as a quadratic filter, and $L(x^2)=L(x)^2$ makes $h$ Frobenius invariant. For $z\in E$, $L(zx)=zL(x)$, so $f(x)+f(zx)=h(L(x))+h(zL(x))$. Since all fibres of $L$ have the same size, the required balance for $z\in E\setminus\{1\}$ descends to $h$. Induction gives $h(y)=\operatorname{Tr}_{E/\mathbb F_2}(y)$. By trace transitivity $f(x)=\operatorname{Tr}_{F/\mathbb F_2}(x)$, which gives an m-sequence in the original rotation as well.

There is also a restriction for arbitrary $n$. Let $d\mid n$ with $u=n/d$ odd, put $E=\mathbb F_{2^d}$, and assume $f$ is in multiplier normalization. Then $f|_E$ inherits balance and ideal correlation. For $z\in E$, write $q_z(x)=f(x)+f(zx)$, let $\tau=\sigma^d$, and put $P=1+\tau+\cdots+\tau^{u-1}$, the relative trace projection onto $E$. The function $q_z$ is $\tau$-invariant, so its polar radical $R_z$ is $\tau$-stable. For $r\in R_z$, the invariant linear functional $q_z|_{R_z}$ satisfies $q_z(Pr)=q_z(r)$, since $u$ is odd. For $r\in E$, the pairing satisfies $B_{q_z}(r,Px)=B_{q_z}(r,x)$, again by invariance and oddness. Therefore the radical of $q_z|_E$ is exactly $E\cap R_z$, and the polar balance criterion gives equivalence of balance on $F$ and on $E$ for these $z$. In particular, on the subfield of degree $2^{v_2(n)}$, the normalized filter must restrict to the absolute trace by the power-of-two theorem.

The descent also covers some orders with odd part greater than one. Write $n=2^v u$ with $u$ odd. Suppose every quadratic offset $k$ in the normalized filter is divisible by $u$. Then $A(X)=C(X^u)$. For $v>0$, the root $X=1$ of $X^u+1$ is simple, so the multiplicity condition on $A$ implies $(Y+1)^{2^{v-1}+1}\mid C(Y)$. In particular, $X^{n/2}+1\mid A(X)$. This gives the same factorization $f=h\circ L$ through the relative trace to degree $n/2$.

Let $A_h(X)$ be the normalized polar polynomial of $h$, of degree less than $n/2$. The trace pairing and $B_f(x,y)=B_h(Lx,Ly)$ give
$$
A(X)=(X^{n/2}+1)A_h(X).
$$
Indeed $A_h(\sigma)Lx$ lies in $E$, so $\operatorname{Tr}_{E/\mathbb F_2}(Ly\cdot A_h(\sigma)Lx)=\operatorname{Tr}_{F/\mathbb F_2}(y\cdot A_h(\sigma)Lx)$. Nondegeneracy of the trace pairing gives the operator identity. Both polynomials have degree less than $n$, so their equality as $\sigma$-operators gives polynomial equality, by the root bound for the corresponding linearized polynomial in the field variable. Since $A$ only has powers divisible by $u$, the identity forces the same property for $A_h$. Repeating gives degree $u$, where a polar polynomial with exponents divisible by $u$ has no quadratic offsets. The balanced normalized filter at that stage is the absolute trace, and trace transitivity again shows that the original filter produces an m-sequence.

In both descents, once Frobenius invariance is given, balance alone suffices. It gives the polar multiplicity condition at each stage and descends through each constant-fibre relative trace. Ideal correlation supplies the multiplier normalization for the original cycle.

In a normal basis the Frobenius map is cyclic coordinate rotation. Prior work studies balancedness via the affine equivalence of rotation-symmetric quadratic Boolean functions. [Chirvasitu and Cusick](https://arxiv.org/abs/1908.08448).

[check.py](check.py) independently builds the full truth tables of all rotation-invariant quadratic filters with zero constant term in a normal basis at orders 1, 2, 4, 8 and 16. At each tested order, only the coordinate parity has the required balance.
