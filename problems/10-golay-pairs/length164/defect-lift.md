# Bounds on reversal mismatches in the antipodal products at length 164

**Theorem.** Let $A$ be either row of a binary aperiodic Golay pair of length 164. The 82 signs $A_iA_{i+82}$ have Hamming distance $10,14,\ldots$, or $74$ from their reversal. This necessary condition leaves existence at 164 open. The finite enumerations in this proof run outside Lean.

Put $F_i=[A_i\ne A_{i+82}]$ and $C=F+F^*$, with reversal in width 82 and addition in the binary field. The row sums have squares summing to 328. The only two even absolute values with that property are 2 and 18. Each row therefore has an odd number of minus signs. Counting minus signs modulo two gives $|F|$ odd. Among the 41 reversal pairs of $F$, an odd number have different bits. Thus $|C|$ is 2 modulo 4. The first case is $C=z^j+z^{81-j}$ for $0\le j<41$.

Write $J=1+\cdots+z^{163}$ and $K=1+z^{82}=(1+z)^2 f^2g^2$. The self-reciprocal irreducibles $f,g$ have coefficient masks 17ce7d and 1b4e5b, respectively, in hexadecimal. The normalized agreement selectors satisfy $S_0=T_0=1$, $S+S^*=T+T^*=J$, and $ST=J(S\cap T)$, where the intersection is coefficientwise. Write $D=S\bmod K$, $E=T\bmod K$. The mirror rule gives $D+E=C$ for either binary row, as in the [antipodal calculation](../antipodal-asymmetry.md). Complementing either normalized selector adds $J$, a multiple of $K$, so normalization preserves its fold. Exchanging the two selectors preserves $C$.

The multiplicities at each of $f,g$ across $S,T$ sum to at least four. Neither selector can have both multiplicities at least two: divisibility by $f^2g^2$ would make its two halves equal or complementary by the [half-row reduction](README.md), and [both possibilities have been excluded](half_reflection.md). Consequently each selector has one multiplicity at least three and the other at most one, with opposite orientations. Orient $S$ at $f$. Then $D=0\pmod{f^2}$ and $D=C\pmod{g^2}$. If $e$ is the order of $1+z$ in $S$, its order in $T$ is $3-e$, and $e$ is 1 or 2. The remaining CRT component of $D$ modulo $(1+z)^2$ is $C$ if $e=1$ and zero otherwise. This determines both folds exactly.

For $j\ne20$, $C$ is a unit at both nonlinear factors. Indeed, all their roots have order 41, and $41$ divides $81-2j$ in this range only at $j=20$. Thus $f^4\mid S$ and $g^4\mid T$. Set $P=(1+z)^e f^4$, $Q=J/P$. Write $S=P h$, $T=Q k$; the full ordinary equation is $hk=S\cap T$. With $D$ fixed, any difference of two normalized mirror lifts of $S$ has form $K\alpha$ for a palindrome $\alpha$ of width 82 with $\alpha_0=0$. The analogous change in $T$ is $K\beta$. Under the fourth-power conditions, $f^2\mid\alpha$ and $g^2\mid\beta$. Both palindromes have even weight, so $(1+z)^2f^2g^2\mid\alpha\beta$. The mixed change of the ordinary defect is
$$
\frac{K^2\alpha\beta}{PQ}+K(\alpha\cap\beta)
=(1+z)\alpha\beta+K(\alpha\cap\beta)=0\pmod K.
$$
The fold of the defect is therefore affine on these lift spaces. For the 40 choices of $j$ in this unit case, 44 of the 80 folded systems are consistent. Their combined 68 solutions all fail the full ordinary equation. [Generic lift and direct ordinary product test](defect_lift.py)

At $j=20$, $C=z^{20}(1+z^{41})$ has order one at both nonlinear factors. The exact valuations of $S$ at $g$ and $T$ at $f$ are one. Here use $P=(1+z)^ef^3g$, $Q=J/P$ to divide the ordinary equation. For each selector, binary elimination on the 40 mirror-pair changes gives a space of dimension 30 satisfying the required third-power divisibility. Changes divisible by the fourth power form a subspace of dimension 20. Partition the 30-dimensional space into its 1,024 cosets modulo this subspace. The mixed-change calculation above applies to the remaining 40 inner variables when both outer cosets are fixed. The input generator also tests each of the 400 mixed basis terms modulo $K$ and checks every ordinary quotient exactly. The folded defect is palindromic: $S+S^*=T+T^*=J$ implies $(S\cap T)^*=(S\cap T)+J+S+T$, while multiplying the two mirror identities gives the same correction for $(ST/J)^*$. A width-82 folded defect therefore vanishes if its low 41 coefficients vanish.

| Order $e$ | Outer coset pairs | Consistent systems | Inner solutions | Pass low 64 ordinary coefficients |
|---:|---:|---:|---:|---:|
| 1 | 1,048,576 | 1,024 | 1,048,576 | 0 |
| 2 | 1,048,576 | 1,024 | 1,051,648 | 0 |

The native solver traverses the outer choices in Gray order, solves each folded system over the binary field, and enumerates the entire kernel whenever consistent. Truncation modulo $z^{64}$ of $hk=S\cap T$ already rejects every survivor. An independent check reconstructs selected folded systems from the full ordinary products and explicitly tests every inner solution there. It includes consistent systems for both scalar exponents. A positive solver control retains the zero assignment for a planted length-four selector identity. [Input builder and independent controls](quarter_special.py) · [Native solver](quarter_special.cpp) · [Machine-readable receipt](quarter_special.json)

From the problem folder:

~~~sh
mkdir -p .fold-run/quarter-lift
python3 length164/defect_lift.py 1
c++ -std=c++17 -O3 length164/quarter_special.cpp -o .fold-run/quarter-lift/special
python3 length164/quarter_special.py --verify .fold-run/quarter-lift/special > .fold-run/quarter-lift/replay.json
cmp length164/quarter_special.json .fold-run/quarter-lift/replay.json
~~~

## Six-position defects

Among all $\binom{41}{3}=10,660$ six-position defects, the same generic lift handles 10,640. Their 13,060 consistent folded systems have 21,398 inner solutions and no ordinary selector pair. Dividing the other 20 defects by the irreducibles directly shows that both nonlinear multiplicities are exactly one. They have the form $(1+z^{41})b$ with $b$ a palindromic width-41 word of weight three. The exceptional algorithm just proved applies to each after replacing $C$ in the CRT step. In the scalar orders one and two, respectively, 84,065 and 84,096 out of 20,971,520 outer pairs per order are consistent. The inner systems generate 20,975,616 assignments in each orientation. All fail the low 64 ordinary coefficients. Thus two and six mismatches are both impossible. [All 20 exceptional receipts](quarter_special_six.json)

~~~sh
python3 length164/defect_lift.py 3
python3 length164/quarter_special.py --six .fold-run/quarter-lift/special > .fold-run/quarter-lift/replay-six.json
cmp length164/quarter_special_six.json .fold-run/quarter-lift/replay-six.json
~~~

## The maximum distance

At each nonlinear factor one selector has order at least three while its partner has order at most one. Consequently the valuation in their sum, and also in its remainder $C$ modulo $K$, equals the smaller order. The all-one defect $C=J_{82}=(1+z)f^2g^2$ is therefore impossible. Complementing the defect exchanges odd and even numbers of mismatching mirror pairs: $82-|C|$ is zero modulo four. It does not identify admissible upper-distance cases with the lower-distance ones.

For distance 78 there are $\binom{41}{2}=820$ defects. The 800 unit defects yield 960 consistent systems with 1,595 affine assignments, all rejected by the ordinary equation. Direct polynomial division gives order one at each factor in the other 20 defects. The exceptional solver covers 20,971,520 coset pairs in each scalar order. In orders one and two, respectively, the 8,615,296 and 9,618,096 consistent systems yield 20,963,328 and 20,972,544 assignments. None satisfies the first 64 ordinary coefficients. [All 20 receipts](quarter_special_78.json)

~~~sh
python3 length164/defect_lift.py 39
python3 length164/quarter_special.py --seventy-eight .fold-run/quarter-lift/special > .fold-run/quarter-lift/replay-78.json
cmp length164/quarter_special_78.json .fold-run/quarter-lift/replay-78.json
~~~

## Formal parity theorem at every multiple of four

For any binary aperiodic Golay pair of length $4q$, the antipodal reversal distance of either row is $2q$ modulo four. Group the signs of a row in quadruples at $i,2q-1-i,2q+i,4q-1-i$ for $0\le i<q$. The four signs sum to two modulo four precisely when their product is minus one, which corresponds to two mismatching antipodal products. Thus the distance equals the row sum modulo four. If the row sums are $a,b$, cancellation at every positive lag gives $a^2+b^2=8q$. Squaring the residues modulo 16 now implies $a\equiv b\equiv 2q\pmod4$.

Lean 4.19 verifies `AntipodalDistance.both_distance_mod_four` from the binary row and ordinary aperiodic correlation definitions. It proves the spectral identity, the quadruple count, and the modulo-16 calculation. Its kernel axioms are `propext`, `Classical.choice`, and `Quot.sound`. The length-164 lower and upper exclusions are verified by the separate programs above. [Formal proof](../lean/AntipodalDistance.lean)

~~~sh
cd lean
LEAN_PATH=. lean -DwarningAsError=true -o Golay.olean Golay.lean
LEAN_PATH=. lean -DwarningAsError=true AntipodalDistance.lean
~~~
