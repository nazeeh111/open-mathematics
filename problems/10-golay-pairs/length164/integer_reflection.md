# Integral-center reflection of an agreement selector at length 164

Neither the agreement selector nor the reversed-agreement selector of a binary aperiodic Golay pair at length 164 can be fixed by a cyclic reflection of the form `i ↦ 2c−i (mod 164)`. The center `c` is integral. A complementing reflection of this form is impossible for any binary mask because it has a fixed point. Unrestricted existence at 164 remains open.

## The first selector

Reversing one signed row exchanges the two kinds of agreement, so take the agreement selector $S$. The forced mirror $i\mapsto163-i$ complements $S$. Composing it with the proposed reflection gives translation by $2c+1$ complementing $S$. If $41\nmid2c+1$, this odd step is invertible modulo 164 and its inverse is odd. Thus unit translation complements $S$, yielding an alternating selector. Otherwise $2c+1$ is $41$ or $-41$ modulo 164 and translation by 41 complements $S$. Write $B$ for the first 41 bits. Then $S$ consists of blocks $(B,\overline B,B,\overline B)$, where the bar is bitwise complementation. Applying the forced mirror makes $B$ palindromic. Negate one original row to normalize $B_0=1$. There are $2^{20}$ possibilities, including the alternating case.

## Unrestricted second selector

Write $R\subseteq S$ for one side of the signed sparse partition and $S\setminus R$ for the other. Use ordinary zero-padded edges $(i,i+k)$ inside $S$ at positive lag $k$. An integral zero correlation requires an even number of edges with both ends on the same side of the partition. For each edge this indicator modulo two is $1+r_i+r_{i+k}$. Hence each lag gives one affine equation on the 82 side bits. Exchanging the two sides sets $r_0=0$. The corresponding second selector is $T=(S\setminus R)\cup R^*$, where star reverses all 164 positions.

The partition $R$ consisting of the occupied sites in the upper 82 positions is always feasible: the same-side edges occur in two translates. Its $T$ is the entire lower half. This regular selector would descend to the excluded length 82. The two regular first selectors both descend as well. Their normalized blocks are the all-one and alternating masks.

Subtract the known partition to obtain a homogeneous system. The [first calculation](integer_reflection.cpp) builds the incidence row for each lag, cancels coefficients modulo two, and computes the kernel dimension in the 81 remaining variables. Each pair of adjacent 41-blocks contains exactly one occupied site of each residue modulo 41. This gives the compact column indexing used by the program.

The [independent calculation](integer_reflection_control.cpp) uses polynomial columns. Let $X$ mark a change of side on occupied sites, with $X_0=0$. Vanishing incidence at all positive lags is equivalent to $SX^*+S^*X=0$ over the binary field; the negative lags are their reversals and the central coefficient is zero. Put $J=1+z+\cdots+z^{40}$ and $C=(1+z)B+z^{41}$. Then
$$S=(1+z^{82})JC.$$
The prefactor is reciprocal, and reversal of $C$ uses width 42. Cancel to obtain $CX^*+C^*X=0$. Each variable at $j\in S\setminus\{0\}$ contributes $z^{163-j}C+z^jC^*$. This column is reciprocal in width 205, so its first 103 bits determine the full polynomial. Both programs independently enumerate the 20 free bits of $B$ and agree on every [positive kernel dimension](integer_reflection_dimensions.txt).

| Dimension | Number of normalized first selectors |
| ---: | ---: |
| 0 | 1,048,325 |
| 1 | 206 |
| 2 | 30 |
| 3 | 5 |
| 4 | 5 |
| 5 | 2 |
| 6 | 1 |
| 40 | 2 |

The dimension-40 rows are the two regular selectors. For each of the other 249 rows with positive dimension, the [sign verifier](integer_reflection.py) reconstructs the unrestricted second selectors and checks their ordinary binary-polynomial identity $ST=J_{164}(S\cap T)$. Besides the common default selector, it obtains 531 ordered pairs. Each fails sign parity. For every pair the [lag certificate](integer_reflection_signs.tsv) lists a set of positive lags where every vertex has even total incidence among edges of the same color, while the sum of their half edge counts is odd. Each constituent lag would require exactly half its edges to have opposing signs, giving a contradiction on adding these requirements modulo two. These finite searches and certificates were verified outside Lean.

From the problem directory, run the following with a C++17 compiler supporting unsigned 128-bit integers and Python 3.10 or newer.

~~~sh
mkdir -p length164/.run
c++ -std=c++17 -O3 length164/integer_reflection.cpp -o length164/.run/reflection-rank
c++ -std=c++17 -O3 length164/integer_reflection_control.cpp -o length164/.run/reflection-control
length164/.run/reflection-rank > length164/.run/reflection-rank.txt
length164/.run/reflection-control > length164/.run/reflection-control.txt
cmp length164/integer_reflection_dimensions.txt length164/.run/reflection-rank.txt
cmp length164/integer_reflection_dimensions.txt length164/.run/reflection-control.txt
python3 length164/integer_reflection.py length164/.run/reflection-rank.txt --certificates length164/.run/reflection-signs.tsv > length164/.run/reflection.json
cmp length164/integer_reflection.json length164/.run/reflection.json
cmp length164/integer_reflection_signs.tsv length164/.run/reflection-signs.tsv
~~~

## The only remaining cyclic reflection

Allow an arbitrary cyclic axis $i\mapsto b-i$, with $b$ any residue modulo 164. The forced mirror $i\mapsto-1-i$ complements the selector, so translation by $t=b+1$ must complement it. A translation of odd order cannot do this. For odd $t$ the preceding integral-center exclusion applies. For $t$ divisible by four its order is odd. For $t\equiv2\pmod4$ with $t\ne82$ one has $\gcd(t,164)=2$. Iterating twice gives period four, and the mirror rule gives a regular selector. Thus **only the reflection $i\mapsto81-i$ remains possible**.

In this case translation by 82 complements the selector. Write $S=(1+z^{82})B+z^{82}J_{82}$, where $B$ is a palindrome in width 82 with constant coefficient one after normalization. These are $2^{40}$ masks. Every one is divisible by $J_{82}=(1+z)\Phi_{41}^2$. Unless at least one of the two nonlinear irreducibles dividing $\Phi_{41}$ divides $S/J_{82}$, the selector identity forces the other selector to contain $\Phi_{41}^2$. The [two-sided exclusion](README.md) already settles that case. For each irreducible, exact binary elimination on the 40 free bits of $B$ leaves $2^{30}$ masks. The intersection has $2^{20}$ masks. The necessary union thus has **2,146,435,072** normalized masks before any further tests. The [count replay](reflection_axes.py) checks affine consistency as well as rank. This count does not assert existence for the remaining axis. The [subsequent exhaustive enumeration](half_reflection.md) excludes this axis as well.
