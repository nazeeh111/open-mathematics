# No binary aperiodic Golay pair at length 164

[Preprint](golay164.pdf) · [LaTeX source](golay164.tex) · [arXiv package](golay164-arxiv.zip) · [Reproduce the exclusion](reproduction.md) · [Lean reduction](../lean/Search164.lean)

**All branches are excluded.** For binary sequences the two autocorrelation sums cannot cancel separately at all 163 positive lags. This extends the earlier classification through 163 to every positive length through 169. It leaves the general length conjecture open.

Normalize the two agreement masks by reversing or negating a row and exchanging the rows as needed. A regular mask, or the common-square case, gives a pair at 82. The remaining 22 multiplicity cases reduce to finite systems of polynomial equations with reflected coefficients. Both formerly open balanced patterns have been searched in both factor orders.

| Part | Input count | Nonregular pairs |
| --- | ---: | ---: |
| 18 higher-multiplicity cases, after first coprimality | 8,583,643,134 | 2,332 |
| Four balanced cases, first-mask labels | 3,298,534,883,328 | 303 |
| Same four cases, second-mask labels | 4,398,046,511,104 | Same 303 |

The two balanced rows count different traversals of the same cases. The [primary archive](certified/counts.json) contains 1,674 intervals and the [opposite archive](certified/transpose.json) contains 1,024. The [lag proofs](certified/lags.jsonl) exclude the 2,635 nonregular pairs by 2,622 parity contradictions, 12 contradictions modulo eight and one exact lag sum of $-72$ at distance four. The [length-82 replay](certified/short.json) independently reproduces the earlier exclusion.

Lean 4 derives the reduction to length 82 or one of the 22 nonregular cases from the original lag equations. It also checks both orders of each [archived sign case](certified/signs.tsv). Full traversal coverage is a computer-assisted step outside Lean. See [verification scope and commands](reproduction.md).

## Earlier reductions

The material below records the narrower searches that preceded the complete computation.

At 41 the order of 2 is 20, since $2^{10}\equiv-1\pmod{41}$ and $2^4\not\equiv1$. Consequently $\Phi=J_{41}$ splits over $\mathbb F_2$ into two reciprocal irreducible factors $f,g$ of degree 20 (coefficient masks $\mathtt{17ce7d}$ and $\mathtt{1b4e5b}$). The half-length 82 was excluded by Borwein and Ferguson. [Classification below 100, Section 7](https://www.norbertwiener.umd.edu/crowds/documents/borwein_ferguson.pdf)

The [signed-translation search](half_reflection.md) excludes equal and complementary halves of either agreement mask. The only signed cyclic reflection is the forced complementing mirror. Each mask takes both values in [every residue class modulo four](residue_four.md). The [fold weight distribution](fold_weights.py) and [factor residue test](balanced-signature.md) give further restrictions. Before the fourth-power and single-factor exclusion, these filters gave a sufficient cover of 3,297,459,044,352 first masks. This is a search bound. [Cover calculation](refined_cover.py) The [raw row calculation](defect-lift.md) confines the reversal distance of the antipodal products of either sign row to $\{10,14,\ldots,74\}$.

The [quaternary column argument](../quaternary-rank.md) excludes each filter support of at most five terms at 41. The exact [short-lift check of all 504 six-term classes](../certificates/41-six-term-lifts.json) forces at least seven occupied terms in both modular factor orientations. Larger supports remain possible.

The [affine multiplier calculation](affine-multipliers.md) excludes another construction route at 164 and tests the published periodic rows against arbitrary aperiodic partners. A separate [integral-center reflection exclusion](integer_reflection.md) covers 1,048,576 normalized masks.

### Exact valuation sums and the earlier search boundary

The [December 11 preprint](descent.pdf) proves that the two orders at each self-reciprocal irreducible of $J_{4m}$ sum to its exact multiplicity whenever $m$ is odd. [LaTeX](descent.tex) · [Source ZIP](descent-arxiv.zip) · [Lean common-factor lemma](../lean/CommonFactor.lean)

At 164 the [full fourth-power and single-factor search](split.md) excludes all 4,290,772,992 normalized first masks with multiplicities $(4,1)$ or $(1,4)$ for either scalar order. Together with the [half-period exclusions](half_reflection.md) this left only **$(4,0)$ paired with $(0,4)$** and **$(3,1)$ paired with $(1,3)$**, up to interchange. The sufficient first-mask cover dropped to 3,293,168,271,360 before the [bounded interval tests](intervals.json). Those tests cover the first $2^{26}$ of $2^{40}$ raw indices in each orientation. The older counts below describe earlier stages of the reduction. The new descent replaces the two-sided half search but does not replace the one-sided exclusions.

### Valuation coverage

Use the normalized mirror agreement selectors $S,T$ and $V=S\cap T$. Write $J_k=1+\dots+z^{k-1}$. At $4p$ with $p$ odd, their ordinary polynomial identity is $ST=J_{4p}V$ over $\mathbb F_2$. The signed sparse subpartitions with support $S\setminus T$ and $V$ have combined constant norm $2p$. At one, their squared sums consequently add to 2 modulo 4, so both sums are odd. This makes $V(1)=1$ in the binary field. Each selector has even weight $2p$, and $J_{4p}=(1+z)^3\Phi^4$ with $\Phi=J_p$. The two selector orders at $1+z$ therefore sum exactly to three and both are positive. One is one and the other is two. Reversing the second binary row exchanges the selectors. The independent constant-bit normalizations are obtained by alternation and sign change of the rows. [Selector reduction](../paper.pdf)

When $\Phi=fg$ splits into two reciprocal factors of equal degree $h=(p-1)/2$, write $(e,a,b)$ for the exponents in $\gcd(S,J_{4p})$. Across the two selectors the two $a$ exponents sum to at least four, as do the two $b$ exponents. If neither selector has $a+b>4$, both have sum four, and the other selector has exponents $(4-a,4-b)=(b,a)$. The central pair with $(a,b)=(2,2)$ on both sides descends as shown below. Among the remaining sum-four pairs choose the unique selector with $e=2$. Together with all normalized masks having $a+b>4$, at either $e$, this gives a sufficient collection of first masks.

For each divisor $D=(1+z)^e f^a g^b$, divisibility of a normalized mirror mask by $D$ gives $S=DH$ with $H+H^*=J_{4p}/D$ in width $w=4p-\deg D$, and $H_0=1$. The number of solutions is $2^{\lceil w/2\rceil-1}$ when $w\ge2$ and either the width is even or the quotient's central coefficient vanishes. At odd width that coefficient is its value at one, so $e=3$ gives zero. At width one there is no solution. Taking a forward difference in all three divisor exponents counts exact gcds, with the value zero outside the allowed range. Summing the exact counts over the sufficient collection gives **4,400,189,800,448 distinct normalized masks** at $p=41$. The count before partition tests is about 63.3 times the 69,524,783,104 primitive inputs in the length-136 calculation. Kernel ranks and per-input cost at 164 still need separate measurement.

The [count verifier](count164.py) also certifies optimality among covers using only the three exponents and their stated restrictions: connect admissible $e=1$ and $e=2$ classes whenever their nonlinear exponents sum to at least four separately, leaving out the proved central descent. A vertex costs its number of masks. The program finds a vertex cover, then verifies an integral nonnegative edge packing whose load at each vertex is at most that cost and whose total equals the cover cost. Every cover costs at least that packing. This optimization does not preclude finer reductions using additional structure.

### The branch where both selectors contain $\Phi^2$

The following argument also covers valuations larger than two. It needs $\Phi$ to have reciprocal irreducible factors when the gcd is split below. Set $K=1+z^{2p}$ and $J=J_{2p}=(1+z)\Phi^2$. A selector divisible by $\Phi^2$ has residue zero or $J$ modulo $K$. The other two multiples of $\Phi^2$ of degree below $2p$ have odd weight. Thus the two halves of the selector are equal or complementary. Equal halves give $KA$, with $A+A^*=J$, $A$ of odd weight $p$ and order exactly two in the full selector at $1+z$. Complementary halves give $KB+z^{2p}J$, with $B^*=B$ in width $2p$ and order one at $1+z$ in the full selector. Consequently there must be precisely one selector of each form. Interchange them if needed. Both $A$ and $B$ have constant bit one. Substituting their expressions and $V=K(A\cap B)+z^{2p}A$ into the ordinary identity gives
$$AB=J(A\cap B).$$
Write $U=\gcd(A,J)$. Since $A(1)=1$, we have $U\mid\Phi^2$. The displayed equation requires $J/U\mid B$. If $U=1$, the normalized degree bound gives $B=J$, so the complementary-half selector is regular and the pair descends to the excluded length 82. When the two selectors are both exactly $(2,2)$, the repeating selector $KA$ has exactly two copies of each nonlinear irreducible, hence $U=1$.

If $U\ne1$, put $D=\deg U$. For the two-field case $U=f^i g^j$ with $0\le i,j\le2$. The normalized choices $B=(J/U)C$ have $C$ palindromic in width $D+1$, so there are $2^{D/2}$ of them. Alternatively $A=UC'$ gives $C'+(C')^*=J/U$ in even width $2p-D$, with $2^{p-D/2-1}$ choices after normalizing the constant bit. For a fixed $U$ enumerate the smaller family. When one half-row is fixed, the equations $AB=J(A\cap B)$ are linear in the other half-row, as are its prescribed symmetry and endpoint conditions. Exact gcd and sign tests then apply to survivors. At $p=41$, summing the minimum over the eight nonconstant divisors gives at most **3,149,825** coarse templates for this complete branch. The templates can overlap and are a separate bound, not an additional term in the 4,400,189,800,448-mask envelope.

The [small control](central_control.py) compares this construction at the smaller split prime 17 against an independent enumeration over every normalized mirror $A$ with unrestricted-palindrome elimination for $B$. The 833-template calculation and the unrestricted-mask control produce identical lists of 552 half-row pairs with $B\ne J$. No length-164 partition search is required to replay the controls.

~~~sh
python3 count164.py
python3 central_control.py
~~~

### Complete exclusion in the two-sided branch at 164

If both original selectors are divisible by $\Phi^2$, no signs are possible. Here $A$ is the mirror half-row, $B$ is the palindromic half-row, and both have constant bit one. The case $B=J$ descends to length 82. Among the remaining solutions of $AB=J(A\cap B)$, exactly **2,097,460** normalized ordered half-row pairs occur. Exactly 2,097,150 have a regular full selector and descend to 82. Each of the remaining **310** fails the first linear sign-parity test. This proves nonexistence in the stated branch. The two remaining valuation patterns are specified above.

To count the half-row pairs, fix the exact divisor $U=\gcd(A,J)$ and put $Q=J/U$. Write $B=QC$. Since $Q$ is reciprocal, $C$ is palindromic, and normalization fixes its endpoints. To require an exact gcd on the $A$ side, use inclusion-exclusion on divisibility by one more copy of each nonlinear factor where its exponent in $U$ is less than two. For a requested multiple $D$ of $U$, write $A=DE$, where $E+E^*=J/D$ in the prescribed width. The independent reflected pairs of coefficients define affine bases for $A$ and $B$. For each element of the smaller space, bilinearity gives affine equations on the other space. An inconsistent system contributes zero; a consistent one of rank $r$ on $m$ variables contributes $2^{m-r}$. Every allowed $A$ has exactly one partner $B=J$ to remove. The ordinary defect $F=AB+J(A\cap B)$ is reciprocal in width $4p-1$, since $A^*=J+A$, $B^*=B$, and $(A\cap B)^*=B+(A\cap B)$. Thus its first $2p$ coefficients suffice. All computations have exact binary coefficients.

For a separate sign pass, recover the full affine kernel at each fixed input and check the full ordinary product of every emitted pair with arbitrary-width integers. For $p=41$ the repeating full selector is regular when $A$ alternates or begins with 41 ones followed by 41 zeros. For the other selector the two regular half-rows are $J$ and the repeating pattern $1100$ truncated after 82 entries, in ascending order of exponents. The number of regular pairs after removing $B=J$ is checked by solving the full half-width equations for these three fixed rows and subtracting intersections. At $p=17$ the count is 552, with 510 regular and 42 other pairs, all of which fail sign parity. The independent direct enumeration described above also gives 552.

~~~sh
mkdir -p .run
c++ -O3 -std=c++17 central_count.cpp -o .run/central_count
python3 central_count.py 17 .run/central_count
python3 central_count.py 41 .run/central_count > .run/count.json
cmp .run/count.json ../certificates/164-central-count.json
python3 central_signs.py 41 .run/central_count > .run/signs.json
cmp .run/signs.json ../certificates/164-central-signs.json
~~~

The [independent parity replay](central_parity_review.py) builds all same-color edges directly at each lag and obtains a combination of lag equations with even incidence at every vertex and odd right-hand side, for each of the 310 archived inputs. The software carryless multiply build independently reproduces both length-164 JSON files when compiled with `-U__ARM_FEATURE_CRYPTO`.
