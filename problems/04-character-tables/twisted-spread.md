# A two-coordinate construction and its lifting obstruction

We tested a class-two kernel with reducible Frattini quotient and a larger group of commuting shears, two features required by the [mixed-order restrictions](mixed-binary.md). It gives a full ordinary-table match at consecutive lengths. The attempt to obtain the fourth derived step fails for a reason that extends to other shear families.

## Concrete groups

Use $F=\mathbb F_{16}=\mathbb F_2[t]/(t^4+t+1)$, write $\delta=t$, and let $V=W=F^2$. For $a,b\in F$ set
$$
 S_{a,b}(x,y)=(ax+by,\;\delta b^2x+a^2 y).
$$
The additive parameter group $A=F^2$ acts on $V\oplus W$ by adding $S_{a,b}v$ to the $W$-coordinate. At any nonzero input $v$ the evaluations exhaust $W$. Indeed every nonzero parameter gives an invertible matrix: its determinant is $a^3+\delta b^3$ and $\delta$ is not a cube. Equality of the two finite sizes gives the evaluation assertion.

Compare two group laws on $V\oplus W$. One is addition. The other adds the bilinear cross term $B(x,y)=(x_1^2 y_1^4,x_2^2 y_2^4)$ to the second coordinate, with $x,y\in V$ the first coordinates of the two factors. Bilinearity proves associativity. The commutator is $\beta(x,y)=B(x,y)+B(y,x)$ and spans $W$. To see this in each coordinate, the image is nonzero because the square and fourth-power functions are independent. Its additive span is invariant under a scalar of order five, which acts irreducibly on $F$. The two coordinate supports can be used separately. Let the cyclic group $C$ of order five act by the same scalar $\alpha$ on both coordinate spaces: $\alpha^6=\alpha$ verifies compatibility with $B$. It commutes with all shears. Form the two semidirect products by $A\times C$. In both cases the derived group is the entire kernel: for each kernel element $g$ the map $g\mapsto g^c g^{-1}$ for a generator $c$ is a bijection by fixed-point-freeness. Thus the two derived lengths are two and three.

Both groups have order $5\cdot256^3=83{,}886{,}080$. Here is the row and column correspondence. Write $P$ for the extension of the kernel by $A$ alone. It has central subgroup $W$, and $P/W=V\oplus A$ on both sides. For each nontrivial character $\lambda$ of $W$, the alternating commutator pairing on $P/W$ obtained by applying $\lambda$ is nondegenerate. Pairing against all shear parameters first forces the $V$-coordinate of a radical vector to vanish; pairing against all $V$ then forces its $A$-coordinate to vanish. This works with either kernel law. Every irreducible above $\lambda$ vanishes off $W$ by conjugating with a suitable element. On $W$ it equals its degree times $\lambda$. The row norm gives degree 256, and the displayed values give uniqueness. Existence follows by induction from $W$.

In the full group, $C$ permutes those nontrivial central characters freely, so each orbit gives one induced irreducible from $P$. This row vanishes off $W$ and on $W$ equals 256 times the sum of the orbit characters. The remaining rows are inflated from the common quotient $(V\rtimes C)\times A$. Match rows by these labels. On $W$ match columns by scalar orbits. Outside $W$ use quotient classes, since there all noninflated rows vanish and irreducible rows separate classes. This gives equality of all ordinary entries on 14,387 rows and columns. It supplies no length-four example.

## Why lifting the same shears fails

More generally, take vector spaces $V,W$ over a finite field $F$ of characteristic two and an odd prime-order scalar $\alpha$ generating $F$ over its prime field. Suppose $N_0$ is a class-two 2-group with elementary abelian abelianization $V$ and derived subgroup $W$. Its commutator $\beta$ is biadditive and equivariant for the same scalar on both spaces. Let $S$ be an additive family of $F$-linear shears $s:V\to W$. Assume the vectors $x$ for which $Sx=W$ span $V$ over $F$. Then a finite 2-group $L$ with $L/\gamma_3(L)=N_0$ and commuting automorphism lifts of those shears has class at most two.

Indeed take $M=(\gamma_3/\gamma_4)\otimes\mathbb F_2$ and apply any binary linear functional on $M$. Let $\gamma(w,y)$ be the resulting scalar third bracket and $E_s(w)$ the scalar correction to a lift of $w$ under shear $s$. The first corrections for these IA automorphisms are derivations on the lower-central layers, and they commute, as in the [field-line calculation](mixed-large-prime.md). Consequently
$$
 E_s(t x)=E_t(s x),\qquad E_s(\beta(v,v'))=\gamma(sv,v')+\gamma(sv',v).
$$
Here $s,t$ denote shears. Fix any $x$ with $Sx=W$. If $s x=0$, then $E_s$ vanishes, by the first identity and surjectivity at $x$. Thus $E_s(w)$ depends on $s$ only through $u=s x$. It is symmetric in $u,w$ and balanced over $F$ by applying the first identity at $\lambda x$. It equals $\operatorname{Tr} T_x(u,w)$ for a symmetric $F$-bilinear form $T_x$. No field-linearity of the parameter family is required.

Apply the second identity to $v=hx$, $v'=kx$. Write $\gamma(u,hx)=\operatorname{Tr}(u\cdot f_x(h))$ using the trace pairing in a basis of $W$. Vary $u=sx$ over all of $W$ to obtain, componentwise,
$$
 T_x(-,\beta(hx,kx))= h f_x(k)+k f_x(h).
$$
Every nonzero Frobenius monomial of $\beta(hx,kx)$ uses **nonzero indices in both variables**: its associated powers must sum to one modulo the order of $\alpha$. The terms on the right have an index zero. Comparison gives $f_x(h)=h f_x(1)$, i.e. $\gamma(u,hx)=\gamma(hu,x)$. Since full-evaluation vectors span and are stable under nonzero scalars, additivity extends this balance identity to all $x$. Hence $\gamma$ is the trace of an $F$-bilinear form $T:W\times V\to F$.

Apply Hall–Witt in the graded Lie algebra to independent scalar multiples $h x,k y,l z$. In $T(\beta(hx,ky),lz)$ the third slot has weight one before the field trace, and the weights in the other two slots sum to one modulo the odd order of $\alpha$. The third slot is uniquely distinguished by this property: either other slot also being the sum of its companions would make twice a nonzero weight zero. This remains true if the two input weights coincide. Consequently the Frobenius-translated monomials in the absolute trace cannot cancel against either cyclic permutation. Two monomials within this first summand can coincide only with the same translate, by the exponent in the third slot, and then with the same two input indices. Reduced monomial independence on $F^3$ forces $T(\beta(x,y),z)=0$. The brackets span $W$, so $\gamma=0$. All scalar functionals give the same conclusion; $M=0$ implies $\gamma_3(L)=1$ by finite nilpotence.

For the explicit matrices there is an additional direct check that does not depend on a chosen $\beta$. Run `python3 computation/twisted-spread.py`. On all 255 nonzero input vectors it verifies bijective evaluation. The commutation equations on the 64 binary coefficients of $E$ have rank 64. Setting $E=0$, the derivation equations on the 64 coefficients of $\gamma$ also have rank 64. The parameter and basis encodings use the same field polynomial as the construction.
