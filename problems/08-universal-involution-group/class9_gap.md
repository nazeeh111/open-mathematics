# Class-nine gap and projected involution tests

Let $Q=U'/\gamma_{10}(U')$, of order $2^{256}$, and $C=\gamma_9(Q)$, of dimension 32 over $\mathbb F_2$. The quotient $Q/C$ is the exact class-eight group. Let $A$ be the known admissible class-nine quotient from the four rooted [bilinear factors](bilinear_residual.md) supplemented with the exact class-eight group. Then $Q$ maps onto $A$ and the kernel $K$ lies in $C$ with dimension eight. Every nonzero linear functional $\lambda:K\to\mathbb F_2$ defines one candidate over $A$, the quotient of $Q$ by $\ker\lambda$. Quotienting can create additional involutions, so checking only those already square-one in $Q$ does not check these candidates.

## Affine families in the upper cover

The subgroup $B=\gamma_5(Q)$ is elementary abelian of rank 220. If $x$ is square-one, the square-one elements of $xB$ are $xu$ with $u\in C_B(x)$. If $y$ is square-one and $r=xy$, then $(xuy)^4$ is $r^4$ times the norm of $u^y$ under the action of $r$ on $B$. The norm is a linear map on $B$. Once the baseline pair has passed, checking a basis of $C_B(x)$ suffices. Testing each pair in both orders checks independent shifts in both fibres, since the action of their product on $B$ does not change under either shift. The [affine verifier](class9_gap_probe.g) checks 16 ordered marked pairs and then 17,956 pairs from 134 validated rank-three word seeds. All of these complete fibre tests pass in $Q$.

## Any input in the third lower-central subgroup

The [weight-three verifier](class9_weight3_probe.g) uses the exact lower-central filtration, rather than selecting individual representatives by sampling. An input $x$ of weight at least three and a marked input $y$ have fourth-power test $[x,y]^2$ when both are square-one. This test is insensitive to changing $x$ by an element of weight at least five, since the commutator then changes in weight at least six and its square is unchanged in class nine. At each fixed leading weight-three class, varying the weight-four coordinates changes the potential defect affinely: the commutator changes by a linear weight-five component, whose square vanishes, and its only contribution to the square is its bracket with the weight-four commutator component in degree nine.

Any potential square-one lift must have square zero through weight seven. The weight-six square is fixed by the leading class. Once that term vanishes, the weight-seven square equation is affine in the weight-four coordinates, as their squares begin at weight eight. The verifier tests all 256 leading classes and finds 13 feasible affine families. In each family the projected fourth defect is identically zero against all four marked generators. Thus the defect vanishes even before testing the remaining square-one lift conditions in weights eight and nine. This conclusion also applies to square-one elements acquired in a central quotient over the exact class-eight quotient.

It suffices to consider the complementary input $y$ only against the marks for this weight range. If $y$ has weight at least two, then $[x,y]\in B$ has square one. Otherwise $y$ has a single marked linear component and its square-one condition in class three forces its quadratic component to lie in the span of brackets with that mark. Conjugate both inputs by a marked word to kill this quadratic component, so $y$ equals the corresponding mark modulo weight three. Replacing $y$ by that mark changes $[x,y]$ only in weight at least six, leaving its square unchanged. Thus every pair with an input of weight at least three passes the pair law in each of these central quotients.

## All 255 characters on the projected marker fibres

The [table exporter](class9_gap_tables.g) picks 32 independent simple marked commutator words at weight nine. The [character verifier](class9_gap_characters.py) evaluates them in the four rooted admissible factors by semidirect multiplication and the skew map on $I^7V$. It computes the map from the actual polycyclic coordinates of $C$, giving rank 24 and kernel dimension eight.

For each ordered pair of marks $x,y$, let $U_x$ be the vector space of $u\in B$ such that $xu$ is square-one modulo $C$. The two maps
\[
       q(u)=(xu)^2,\qquad d(u)=(xuy)^4
\]
take values in $C$ and are linear on $U_x$. The exact marker-fibre test in $Q$ checks $d$ on $\ker q$, allowing the exporter to retain just representatives over a basis of $q(U_x)$. Each image has rank eight. Restrict to $q(u)\in K$ to allow square-one lifts in an extension of $A$. On these directions $d(u)\in K$ by admissibility of $A$. For a nonzero character $\lambda$ of $K$, the pair law on this family is equivalent to $\lambda d$ vanishing on $\ker(\lambda q)$, or equivalently to $\lambda d=0$ or $\lambda d=\lambda q$.

Every fourth-defect column in the 128 exported directions is zero in $Q$. The restricted square-obstruction image has dimension two for each ordered pair. Thus all 255 characters pass the projected marker-fibre check, including elements that only become square-one after quotienting. Checking both orders and linearity of the norm covers simultaneous independent shifts of both marked fibres. Together with the weight-three result this bounds where a failure can occur. It does not certify a class-nine extension over $A$, since two inputs outside $\gamma_3$ and outside the tested projected marker fibres have not been covered.

To reproduce the computations, use GAP with the ANUPQ setup in the [finite-image proof](finite-images.md). Read `class9_gap_probe.g` and `class9_weight3_probe.g` for the two fibre checks. Capture the output of `class9_gap_tables.g` in a text file and pass that file to `python3 class9_gap_characters.py`.
