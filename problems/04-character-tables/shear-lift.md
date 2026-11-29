# Attempting a higher-class lift of the field-shear construction

The [mixed-order control](mixed-fusion.md) matches full tables at lengths two and three. Its nonabelian kernel $N$ has class two. Producing a mixed witness by the same mechanism would need a kernel of derived length three, hence class at least four. The following obstruction rules out lifting this particular kernel while retaining the commuting shears.

**Proposition.** Let $L$ be a finite 2-group with $L/\gamma_3(L)$ identified with the control kernel $N$. If its automorphisms include commuting lifts of the sixteen indicated shears, then $\gamma_3(L)=1$.

Write $F=\mathbb F_{16}$. In the control the quotient coordinate is $x\in F$, the central coordinate is $w\in F$, and the product adds the cross term $xy^2$ in the central coordinate. The shear with parameter $a$ adds $ax^8$ there. The commutator is
$$
\beta(x,y)=xy^2+x^2y .
$$
Its values span $W=F$ over $\mathbb F_2$: if $\operatorname{Tr}(k\beta(x,y))$ vanishes for all $x,y$, nondegeneracy of the trace pairing gives $k y^2+(ky)^8=0$ for every $y$. The two distinct monomials of degree below sixteen are independent, so $k=0$. In particular $N'=W$.

Pass to $E=L/(\gamma_4(L)\gamma_3(L)^2)$. Its kernel over $N$ is a central elementary abelian group $M$. Every lifted shear acts trivially on $M$: it acts identically modulo $L'$, and triple commutators modulo $\gamma_4$ are trilinear in elements modulo $L'$ and generate $\gamma_3/\gamma_4$. The preimage of $W$ is $E'M$, which is abelian by the class-three bound.

For $w\in W$ and $y\in N/W$, let $\gamma(w,y)\in M$ be the commutator of lifts. Changing a lift of $w$ by $M$, or a lift of $y$ by $E'M$, leaves it unchanged. Centrality makes $\gamma$ biadditive. Write $D_a(w)$ for the change of a lift of $w$ under the lifted shear $a$, in additive notation for $M$. This is likewise independent of the lift and additive in $w$. The commutation of the lifted shears on an element above $x$ gives
$$
D_a(bx^8)=D_b(ax^8).
$$
Indeed each shear changes that element by a factor in the abelian preimage of $W$, and either order of application gives the same product there. Taking $b=1$ shows $D_a(w)=\delta(aw)$ with $\delta=D_1$. Applying a shear to the commutator above $\beta(x,y)$ now gives
$$
\delta(a\beta(x,y))=\gamma(ax^8,y)+\gamma(ay^8,x).
$$
The cross commutators are central, and the two correction factors in $E'M$ commute. Signs disappear in $M$. The class-three Hall–Witt identity further gives $\sum_{\rm cyc}\gamma(\beta(x,y),z)=0$.

Apply any binary linear functional to $M$. The resulting scalar forms can be written $\delta(w)=\operatorname{Tr}(kw)$ and $\gamma(w,y)=\operatorname{Tr}(w f(y))$ with $f$ binary-linear. Equality for all $a$ gives
$$
k(xy^2+x^2y)=x^8 f(y)+y^8 f(x).
$$
Express $f$ in the basis of linearized monomials of degrees $1,2,4,8$. Comparing the coefficient of $x$ gives $ky^2=f_0 y^8$ identically, so $k=0$. Setting $y=1$ in the remaining identity gives $f(x)=c x^8$.

Hall–Witt now says the absolute trace of $c$ times the alternating determinant on the Frobenius columns $x,x^2,x^8$ (and the same columns at $y,z$) vanishes identically. In the trace expansion the four determinants have distinct degree-index sets, the four translates of $\{0,1,3\}$ modulo four. Their monomials are disjoint and have individual-variable degree below sixteen after reduction as functions on $F$. Independence of these monomials forces $c=0$. Since every scalar functional vanishes on $\gamma$, all the lifted triple commutators vanish in $E$. Thus $M=1$. The finite abelian 2-group $\gamma_3(L)/\gamma_4(L)$ equals its own subgroup of squares and is trivial. Nilpotence then gives $\gamma_3(L)=1$, as claimed.

Run `python3 computation/shear_lift.py` to check the two linear constraints independently over the prime field. The shear constraints have rank 16; adding Hall–Witt gives rank 20 on the four scalar coordinates of $\delta$ and sixteen of $\gamma$. [Lean](lean/ShearLift.lean) constructs the two families of binary rows from the field-coordinate formulas and kernel-checks an elimination certificate forcing the coefficient vector to be zero. The passage from the group extension to those equations is proved above on paper. The proposition concerns the specified quotient **with its shears**. A different class-two quotient or an action that does not lift these shears remains possible.
