# Which order-three product symmetries can fix an AME(8,6)?

Let a product of local order-dividing-three unitaries fix a putative AME up to phase. Write $\omega=e^{2\pi i/3}$. Local scalar multiples by powers of $\omega$ have no effect on the ray. A nontrivial product must satisfy one of two restrictions.

* At least five site factors have eigenvalue multiplicities $(2,2,2)$.
* Every site has multiplicities $(3,2,1)$ up to permutation. After cyclically shifting each exponent so the multiplicity three comes first, let k denote the number of reversed spectra $(3,1,2)$, the others being $(3,2,1)$. Up to simultaneous conjugation, the only admissible pairs $(k,r)$ are $(0,2),(2,1),(4,0)$, where $\omega^r$ is the eigenvalue after these shifts.

Both alternatives can occur at the level of the classical four-site measurement probabilities. Existence of a pure four-uniform tensor remains open.

## Reduction

Jointly measure the eight factors in their local eigenbases. The resulting exponent variables $X_i\in\mathbb Z/3$ sum to r, and every four are independent with marginals equal to the corresponding multiplicities divided by six. Put $z_i=\mathbb E\omega^{X_i}$. For a four-set S the fixed sum yields
$$\prod_{i\in S}z_i=\omega^r\prod_{i\notin S}\bar z_i.$$
One to four zero traces are impossible, by putting them all on one side of a cut. With five or more zero traces one can take the product distribution and condition on the desired sum. The complement of any four sites contains a uniform exponent, so the conditioning preserves all four-site marginals.

If all traces are nonzero, exchanging one site between halves shows their absolute values agree. For descending multiplicities $(a,b,c)$ the integer $36|z_i|^2=a^2+b^2+c^2-ab-bc-ca$ takes the values $3,9,12,21,36$ for $(3,2,1)$, $(3,3,0)$ or $(4,1,1)$, $(4,2,0)$, $(5,1,0)$, and $(6,0,0)$ respectively. The last case is scalar. For a spectrum with three distinct multiplicities, cyclic phase shifts leave two orientations; simultaneous conjugation exchanges them and sends r to its negative. Therefore one need only check k from zero to four. At squared trace nine use the two canonical spectra $(4,1,1)$ and $(0,3,3)$ with k from zero to eight. Multiplication by local phases accounts for every ordering of the latter two spectra.

## Exact feasibility certificates

Average a classical distribution over permutations of sites with identical local spectra. In a group of n sites with spectral multiplicities s, let I and J count the sites with exponent 1 and 2 respectively. Drop histogram combinations that violate the fixed sum or use symbols whose multiplicity vanishes. A probability vector on the remaining histogram tuples gives four-wise independence exactly when
$$
\mathbb E\prod_g {I_g\choose a_g}{J_g\choose b_g}
=\prod_g {n_g\choose a_g}{n_g-a_g\choose b_g}
       (s_{g,1}/6)^{a_g}(s_{g,2}/6)^{b_g}
$$
for all nonnegative indices of total degree at most four and $a_g+b_g\le n_g$. Indeed the binomial factors count choices of specified disjoint sites for exponents 1 and 2. Site exchangeability recovers the probabilities of each specified event. Inclusion-exclusion supplies events specifying exponent zero. The degree-zero identity normalizes the weights. One can lift any such distribution to the full six-label measurement distribution by choosing uniformly within each observed eigenspace at each site.

Run `python3 ternary_bias.py` to verify all 72 systems using exact rational arithmetic in the standard library. The [certificate file](ternary_bias.json) stores sparse witnesses. With moment matrix A and specified moment vector b, each accepted primal witness has $p\ge0$ and $Ap=b$. Each accepted dual witness has $A^ty\ge0$ and $b^ty<0$. There are three primal and 69 dual certificates. Regeneration with `python3 ternary_bias.py --generate` additionally uses SciPy for candidate bases and numerical separation. The script converts candidates to rational solutions and verifies both kinds exactly.

## A group containing a symmetry of the exceptional type

Let G be an elementary abelian group of projective product symmetries of exponent three. If one element has the exceptional all-$(3,2,1)$ spectrum above, then **all local factors commute and G has rank at most four**.

Choose local representatives of order dividing three. Their determinant exponents give a linear map into the length-eight ternary space. Indeed local products commute up to scalar cube roots. The cube of the product of two representatives is the identity, by the commutation relation and the factor of three in the commutator exponent. The remaining scalar ambiguity has determinant one in dimension six. The determinant image has weights at most three or exactly eight: balanced spectra have determinant one, and every $(3,2,1)$ spectrum has nontrivial determinant.

Let v be the full-support image of an exceptional element. A word w of weight one to three would make one of $v+w,v-w$ have weight five to seven, which is impossible. Consequently every nonzero image has full support. Projection onto one coordinate is then injective, and the determinant image has dimension one. Let K be its kernel and g an exceptional element. Every element of $g+K$ is exceptional, so has nonzero trace at every site. If a local representative commuted with such a factor up to a nontrivial scalar, conjugation would change its trace. Hence each element in this coset commutes locally with every group element. The coset generates G, establishing local commutativity.

At each site choose a simultaneous diagonalization and ordinary commuting order-three lifts of a basis for K. The local K-eigenspaces are indexed by characters $\lambda\in K^*$. Suppose some k in K is balanced at this site. Each such eigenspace then has multiplicity at most two. Let $z_\lambda$ be the sum of the g eigenvalues on that eigenspace. The squared trace of $g+k$ is three for every k, so orthogonality of characters gives $\sum_\lambda |z_\lambda|^2=3$. One or two cube roots never sum to zero, and their squared sum magnitude is at least one. Six total dimensions therefore require exactly three distinct characters of multiplicity two, with all three squared magnitudes one. These characters lie on one affine line: otherwise some nonzero difference occurs once among their ordered differences, giving a nonzero Fourier coefficient in the constant squared trace. Their common difference yields a linear coordinate on K whose nonzero values are precisely the balanced site factors. At a site where no k is balanced, use the zero coordinate. Every nonidentity k in K has at least five balanced sites by the single-element test, so these coordinates give a linear length-eight ternary code of minimum distance at least five and dimension equal to the rank of K. A ternary code of dimension four and distance five would have length at least $5+2+1+1=9$ by the Griesmer bound. Thus K has rank at most three, proving the claim.

## All locally commuting groups

If all local factors commute and the group contains no exceptional element, the rank is at most three. Together with the previous bound, any rank-four diagonal group would require an exceptional element.

For uniform g in a group of rank d, examine the probability that a fixed site is balanced. If its determinant exponent is a nonzero linear functional, balance requires that functional to vanish, with probability at most one third. Otherwise write its six local eigenvalue exponents as linear functions $\lambda_i(g)$, choosing simultaneous diagonal order-three lifts of group generators. Their sum is identically zero. If their outcome multiplicities are $n_0,n_1,n_2$, then these three numbers are congruent modulo three. With total six their only unordered patterns are $(6,0,0),(3,3,0),(4,1,1),(2,2,2)$. Therefore balance is exactly $Q(g)=1$ for the quadratic form $Q=\sum_i\lambda_i^2$, since its value modulo three is $n_1+n_2$. Its rank is at most four: the exponent vector is in the orthogonal complement of the all-ones vector in six coordinates, and the form there descends to the four-dimensional quotient by that vector.

Over $\mathbb F_3$, diagonalize the form with nonzero coefficients one or two. The fraction at level one is $2/3$ for a single positive square. The maximum for ranks zero through four, excluding that case, is respectively $0,0,4/9,4/9,10/27$. These small counts follow by convolving the residue-count vector $(1,0,0)$ successively with $(1,2,0)$ for coefficient one or $(1,0,2)$ for coefficient two, then dividing by $3^{\mathrm{rank}}$. Thus either the balanced values are the nonzero values of one linear coordinate, or the balanced fraction is at most $4/9$.

Every nonidentity g has at least five balanced sites. For rank at least four the expected count is at least $5(1-3^{-4})$, exceeding $8(2/3)-2(2/9)$. Thus at most one site fails to have a single linear coordinate detecting balance. With all eight such coordinates the group embeds into a ternary length-eight code of distance at least five. With seven it embeds into a length-seven code of distance at least four. Both are incompatible with rank four by the Griesmer bound.

## Excluding rank four in the exceptional case

Suppose the determinant kernel K has dimension three in the exceptional case. The length-eight code above uses every site since the ternary Griesmer bound for dimension three and distance five is eight. Thus at every site its three local characters have the form $m_i+t\ell_i$, $t\in\mathbb F_3$, with multiplicity two and $\ell_i\ne0$. Choose commuting lifts on the full group by multiplying powers of lifts of independent generators. This makes the exponent of the global eigenvalue a linear character.

In each of the three local character spaces the two eigenvalues of the exceptional element g are distinct. Their sum is minus the missing cube root. Write that missing root as $\omega^{q_i(t)}$, where $q_i(t)=a_i t^2+b_i t+c_i$. We must have $a_i\ne0$, since an affine exponent gives total trace of magnitude zero or three, while the required magnitude is $\sqrt3$. For $k\in K$, completing the square gives the ratio of the local traces of $g+k$ and g as
$$
\omega^{m_i(k)-((b_i+\ell_i(k))^2-b_i^2)/(4a_i)} .
$$
By the balanced-cut trace equation, the product of the eight local trace phases equals the global eigenvalue. Its ratio between $g+k$ and g is therefore a character of k. Multiplication of the local expressions forces their homogeneous quadratic part to vanish (evaluate at k and at its negative). In coordinates on K this requires
$$
\sum_i a_i^{-1}\ell_i\ell_i^t=0.
$$

Every projective line in the plane of column labels contains at most three of the eight points, counted with multiplicity, by distance five. A point of multiplicity two leaves at most one further point on each of its four incident lines, giving total at most six. A point of multiplicity three precludes every other point. Thus the eight columns are distinct projective points. The [exhaustive check](ternary_arc.py) tries all eight-element subsets of the 13 points. Exactly 117 meet the distance bound, and none admits a solution of the displayed matrix identity with eight nonzero weights. Column normalization is harmless since both nonzero ternary scalars square to one. This excludes rank four also in the exceptional case.

There is also an analytic proof of the finite-plane step. The five omitted points meet every line. If they contain no whole line, let $n_j$ count lines meeting them in j points, for $j=1,2,3$. Counting lines, incidences, and pairs gives $n_1+n_2+n_3=13$, $n_1+2n_2+3n_3=20$, and $n_2+3n_3=10$. This forces three lines containing three points each. After fixing one triple, both other triples would contain the two points outside the first triple, contrary to uniqueness of their joining line. Thus the omitted set is a whole line and one further point. In projective coordinates the eight columns are $(1,x,y)$ for the ternary affine plane minus one point.

Extend the weights by zero at the missing point. The matrix identity makes this function orthogonal over the field to $1,x,y,x^2,xy,y^2$ on the affine plane. These six functions are independent by polynomial interpolation. Their three-dimensional orthogonal complement consists of affine-linear functions, since every monomial of total degree at most three sums to zero over the plane. An affine-linear function vanishing at one point vanishes on a line or everywhere. It cannot be nonzero on the other eight points.

Consequently every locally commuting projective elementary abelian group of ternary product symmetries has **rank at most three**. Equivalently, in every product basis the support satisfies at most three independent additive ternary checks with arbitrary single-site functions, modulo local constants. An elementary abelian projective group with an exceptional element is subject to the same bound because its local representatives all commute.
