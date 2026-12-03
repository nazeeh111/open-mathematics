# Signed translations and axis 81 at length 164

**Theorem.** For a binary aperiodic Golay pair of length 164, neither agreement selector can be preserved or complemented by a nonidentity cyclic translation. The only signed cyclic reflection of either selector is its forced complementing mirror $i\mapsto163-i$. Existence of such a pair remains open. Lean 4.19.0 checks all 1,123 complementary-half and 962 repeating-half parity certificates against ordinary binary-row complementarity. The rank enumerations, regular-selector descent and 13 further sign rejections use the written reductions and executable checkers. [Formal scope and replay](../lean/half-reflection164.md).

Write $S$ for the agreement selector and $T$ for the reversed-agreement selector. If $S$ is preserved by $i\mapsto81-i\pmod{164}$, composition with the complementing ordinary mirror gives $S(i+82)=1-S(i)$. Thus $S=(B,\bar B)$ with $B$ palindromic in width 82, and signs may be normalized so $B_0=1$. The [integral-center calculation](integer_reflection.md) describes the reduction from other axes to this case.

Put $J=1+z+\cdots+z^{81}$, $K=1+z^{82}$, and $Q=(1+z)B+z^{82}$. Over the binary field $S=JQ$. Write $f,g$ for the two degree-20 reciprocal irreducible factors of $1+z+\cdots+z^{40}$. The branch labels in these receipts use coefficient masks `f=0x1b4e5b` and `g=0x17ce7d`. Then $J=(1+z)f^2g^2$ and $K=(1+z)^2 f^2g^2$. Every actual second selector satisfies the ordinary equation
$$QT=K(S\cap T).$$
In particular, if neither $f$ nor $g$ divides $Q$, then $f^2g^2\mid T$. The [earlier two-sided exclusion](README.md) applies because $f^2g^2\mid S$ as well. Requiring $f\mid Q$ or $g\mid Q$ gives two affine spaces of normalized $B$ of dimensions 30 each, intersecting in dimension 20. Their union has 2,146,435,072 distinct masks. The [generator](half_reflection.py) reduces these conditions directly on $Q$. The [separate dimension check](reflection_axes.py) uses divisibility of the full selector $S$.

## Necessary and sufficient parity equations

A normalized mirror partner has the form $T=(J+X,X^*)$ with $X_0=0$, where the star on $X$ uses width 82. Put $V=X+X^*$. The following two conditions are together equivalent to the ordinary selector equation:
$$
  (1+z)BX=B\cap X\pmod {z^{82}},\qquad QV=J\pmod K.
$$
Indeed $G=QT+K(S\cap T)$ is reciprocal in padded width 246: $JG=ST+J_{164}(S\cap T)$ is reciprocal in width 327 by the mirror rules for $S,T$, and $J$ itself is reciprocal. The first test kills the lowest 82 coefficients of $G$, because $(1+z)BJ=B$ modulo $z^{82}$ and $S\cap T$ there is $B+(B\cap X)$. It therefore kills the highest 82 coefficients as well. The second test asserts $K\mid G$: modulo $K$, we have $T=J+V$ and $QJ=Q(1)J=J$. The remaining middle block is $z^{82}$ times a polynomial of degree less than 82, so divisibility by $K$ forces $G=0$.

## Enumeration

The [ordinary-lag solver](half_reflection.cpp) uses a variable for each occupied site of $S$, indexed by its residue modulo 82, and fixes the side bit of position zero. For each ordinary positive lag it requires an even number of same-color edges. For an edge with endpoints $i,j$ the indicator is $1+x_i+x_j$ modulo two. The solver builds the incidence and right-hand-side parity directly in the two 82-site halves, checks all lags by binary elimination, and emits every consistent mask.

The [polynomial solver](half_reflection_fast.cpp) instead uses the two polynomial conditions above. First suppose $\gcd(Q,K)=f$. Then $V=J+(K/f)C$ where $C$ is palindromic in width 20, giving ten variables. For the $g$-family the same argument uses $K/g$. For a fixed lower half $L$ of $X$ and fixed $V$, its upper half is the reversal in width 41 of $L+(V\bmod z^{41})$. The lowest 41 equations of the first condition involve only $L$. They form a homogeneous triangular system with $L_0=0$. In a block of five coefficients, the linear map from a new binary block $t$ to its local defect is
$$t\longmapsto ((1+z)B\,t\bmod z^5)+(b\cap t),$$
where $b$ is the corresponding five-bit block of $B$. All local maps are reduced once. Processing the eight blocks at positions 1 through 40 yields a basis of the admissible $L$. Substituting that basis and the ten directions for $V$ into the remaining 41 coefficients gives a binary affine system whose consistency is checked exactly. Gray code updates the contributions of the fixed ten directions. Testing divisibility by $f^2$ and $g$ (or $g^2$ and $f$) detects all higher gcd cases because $Q(1)=1$.

In those cases the program solves all 82 triangular equations without restricting $V$ in advance, then enforces the second equation on the resulting basis. Concretely, for palindromic $V$ the 41 independent equations are the low bits of $(BV\bmod K)$ plus the cumulative sum of the lowest 41 bits of $V$, with alternating target starting with one. To see this, the prefix polynomial $P$ of $V$ has last bit zero, since $V$ has even weight. Thus $(1+z)P=V\pmod K$. Also $(BV\bmod K)_{81}=0$ since both factors are palindromes of even width. Multiplying the alternating-target equations by $1+z$ gives precisely $QV=J$; the last-bit condition chooses the stated target. Reflection about coefficient 81 in the cyclic indexing maps $j$ to $80-j$, so the lowest 41 equations and the last-bit condition determine the whole string.

Each half-open index range uses binary-reflected Gray order on the thirty independent directions. The ordinary-lag control and the full polynomial enumeration can replay the same ranges. For an emitted half-mask the sign verifier independently reconstructs all normalized partner masks from the ordinary lag equations and checks each one against the full polynomial product. A regular first or second mask descends to the excluded length 82. For a parity sign contradiction, the verifier obtains a set of lags whose ordinary same-color edges have even total incidence at every vertex and whose half edge counts have odd sum. It checks that certificate from the original edge list.

### Complementary-half result

For each factor the search covered all 1,073,741,824 indices. It retained 1,280 and 1,267 first masks, respectively. The original-lag solver independently reproduced every retained index in the first 23,068,672 positions of each 30-bit space, 46,137,344 branch indices in total. A separate original-lag enumeration of the entire $2^{20}$-mask intersection reproduced all 141 common survivors. The union has 2,406 [retained half-masks](half_reflection_complementary_masks.gz). One first selector is regular. For the others, the full original partition equations yield 3,182 ordered partners. Of these 2,046 have a regular second selector, 1,123 have [explicit sign-parity contradictions](half_reflection_complementary_signs.gz), 12 fail the next bit of the required edge count, and the last fails on all eight assignments in its three-dimensional residual sign space. The exact character-equation solver independently rules out all thirteen cases that passed the initial sign-parity tests. Their masks and the complete coverage hashes are in the [receipt](half_reflection_complementary.json). Thus a length-164 agreement selector cannot be complemented by translation through 82 or preserved by the cyclic reflection $i\mapsto81-i$.

## Preserving period 82

The same question for an additional *complementing* reflection reduces to a different branch. Here $S=(A,A)$ and $A^*=A+J$ in width 82. Every such $A$ has weight 41. If neither $f$ nor $g$ divides $A$, the master identity $AT=J(S\cap T)$ implies $f^2g^2\mid T$, handled by the two-sided exclusion. [The previous high-valuation computation](high_repeating.md) independently covers the union of $f^2,fg,g^2$ divisibility conditions, with 3,143,680 distinct $A$.

Again write $T=(J+X,X^*)$ with $X_0=0$ and $V=X+X^*$. Put $F=AT+J(S\cap T)$. Its product by $K$ is reciprocal in width 327, so $F$ is reciprocal in width 245. Thus vanishing modulo $z^{82}$ and modulo $K$ together force $F=0$. Multiplying its first 82 coefficients by $1+z$ gives $(1+z)AX=A\cap X\pmod{z^{82}}$, precisely the same triangular system as above. Modulo $K$, multiplication by $J$ sends a polynomial to its parity times $J$. As $A$ is odd, the cyclic test is
$$ AV=J\,(|A\cap V|\bmod 2)\pmod K. $$
The parity on the right equals the parity of the lower 41 bits of $V$, since $V$ is palindromic and $A$ selects one of each mirror pair.

Unlike the complementary-half case these equations are homogeneous. The zero solution gives the always-available regular $T$ supported on the first 82 positions. A first mask is retained precisely if the combined linear system has a nonzero solution. For $\gcd(A,K)=f$ or $g$, say $h$, the admissible $V$ comprise the span of $J$ and the ten palindromic directions $(K/h)C$ already described. Indeed $AJ=J$ modulo $K$. Every direction $(K/h)C$ has even lower-half parity: it is divisible by $(1+z)^2$, so its derivative at 1 is zero, and the odd-index sum of a width-82 palindrome equals its lower-half parity. The full polynomial $J$ has odd lower-half parity. Consequently the scalar parity on the right is correct for every vector in that eleven-dimensional space. In the general gcd case, after constructing all 82 triangular directions, the solver checks the displayed cyclic equation on the entire basis. Its low 41 residual coefficients suffice: since $A^*=A+J$ and $V$ is an even palindrome, $AV$ is reciprocal under $j\mapsto80-j$ modulo $K$. Its coefficient at 81 is exactly $|A\cap V|\bmod2$.

Compile the polynomial or original-lag scanner with `-DREPEATING_HALF` for this branch and use `--repeating` in the Python generator and replay. The independent lag scanner computes the rank of homogeneous perturbations around the regular default partition without using the polynomial equations. It labels the occupied site in each width-82 mirror pair by its representative from 0 through 40, in each of the two halves.

### Repeating-half result

The factor branches retain 435 and 442 first masks with partners beyond the regular default, respectively. Their intersection contains 251 such masks. Of the 626 [distinct first masks](half_reflection_repeating_masks.gz), two are regular. The other 624 produce 962 additional ordered pairs, all with [ordinary lag-parity contradictions](half_reflection_repeating_signs.gz). The 812 nonregular ordered pairs in the high-valuation subbranch coincide exactly with the independent previous enumeration; the other 150 pairs are in its complement. The [receipt](half_reflection_repeating.json) gives the disjoint coverage and verification hashes. Thus a length-164 agreement selector cannot have period 82.

## All signed cyclic translations

Let translation by $t$ modulo 164 preserve a selector and put $d=\gcd(t,164)$. Then $d$ is a period. A proper odd $d$ cannot occur: reflection $i\mapsto-1-i$ has a fixed residue modulo odd $d$, whereas it complements the selector. A period of two or four yields a regular selector by the mirror rule. The only remaining proper divisor, 82, was just excluded.

Now let a translation complement the selector. Its square preserves it, so $2t=0\pmod{164}$. A nonzero $t$ must be 82, excluded by the complementary-half computation. Composing any signed reflection with the forced complementing mirror gives a signed translation. It must be the identity, proving the reflection assertion for both agreement selectors.

## Reproduction

From the problem directory, the following commands rebuild the complementary-half branch. The single-job default and multi-job invocation enumerate identical half-open index ranges. The archived mask file is enough to repeat the sign phase separately.

~~~sh
mkdir -p length164/.run/half-reflection
c++ -std=c++17 -O3 length164/half_reflection_fast.cpp -o length164/.run/half-reflection/solver
python3 length164/half_reflection_replay.py length164/.run/half-reflection/e1 --executable length164/.run/half-reflection/solver --jobs 4 --masks length164/.run/half-reflection/e1-masks.gz --signs length164/.run/half-reflection/e1-signs.gz > length164/.run/half-reflection/e1.json
cmp length164/.run/half-reflection/e1.json length164/half_reflection_complementary.json
python3 length164/half_reflection.py length164/half_reflection_complementary_masks.gz
~~~

For the repeating branch, compile with `-DREPEATING_HALF`, pass `--repeating` to both Python commands and use the repeating archives. The gzip payloads contain ASCII lines in normalized numeric order of the first selector. Each sign line gives the full first and second masks and the subset of positive lags as hexadecimal bitsets. Their uncompressed SHA-256 hashes appear in the JSON receipts. The shard-manifest hash covers one line per expected range, in increasing start order and then $f,g$ order: the branch letter, inclusive beginning, exclusive end and SHA-256 of its complete output, separated by single spaces and followed by a newline. The original-lag implementation accepts the same arguments and basis file, allowing any individual range to be checked independently.
