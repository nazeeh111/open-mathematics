# Every residue modulo three contains both kinds of columns

**Theorem.** In every binary aperiodic Golay pair of length $n>10$, each residue class of indices modulo three contains a column where the signs agree and a column where they disagree. The same statement applies after reversing either row. Among even lengths $n\ge4$, a pair can omit agreements from an entire residue class exactly at lengths **4 and 10**.

Negating one row exchanges agreement and disagreement, and reversal preserves the autocorrelations. It suffices to study the agreement support $S$. By the [mirror rule and signed-row reduction](paper.pdf), $n$ is even, $S$ contains one index in each pair $i,n-1-i$, and two complementary signed rows have common support $S$.

## Two residue classes

Reflection acts on the three residues with one fixed class and two classes that are exchanged. At $n\ge4$ the fixed class is nonempty and supplies exactly half its indices to $S$. If some class misses $S$, it is one of the exchanged classes; the other exchanged class is entirely in $S$.

Group the two signed rows by their two occupied residues, using $y=z^3$. Call the polynomials in the fixed class $A,C$ and those in the full class $B,D$. Translate each class to start at zero, using the same translation in both rows. Their supports are respectively $I,I$ and $J,J$, with $J$ a full interval. The two nonzero differences between distinct classes are distinct modulo three. Thus the cross identity $AB^\dagger+CD^\dagger=0$ must hold, as must $AA^\dagger+CC^\dagger+BB^\dagger+DD^\dagger=2(|I|+|J|)$. Translations only multiply the cross identity by a Laurent monomial.

Factor $A=gU,C=gV$ with coprime $U,V$ over the rationals. These factors can be taken in $\mathbb Z[y]$ with unit endpoints by Gauss's lemma since $A,C$ have unit endpoints. The polynomials $U,V$ have equal degree. Reversing $B,D$ in their common width, the cross identity implies $B^*=hV,D^*=-hU$ with $h$ likewise integral with unit endpoints. It follows that
$$
 (gg^\dagger+hh^\dagger)(UU^\dagger+VV^\dagger)=2(|I|+|J|).
$$
Both inversion-invariant factors must be constants, since the only Laurent units over the rationals are monomials. If $g,h$ had different degrees, the larger degree would produce a nonzero endpoint correlation in the first factor. Thus they have equal degrees and the two index sets $I,J$ have equal diameters.

For $n\equiv0\pmod3$ the three full classes have equal sizes. The fixed class cannot contribute both its endpoints, whereas $J$ does, so the required diameters differ. For $n\equiv2\pmod3$ the fixed class, residue two, is smaller than either exchanged class, again impossible. It remains that $n=3N-2$ for even $N$. The fixed class now contains $N$ indices before selection and the exchanged classes each contain $N-1$. Thus $|I|=N/2$, $|J|=N-1$ are coprime.

Write $r,s,t$ for the numbers of odd coefficients in $g,h,U$ respectively. The reductions of $U,V$ modulo two agree since $A,C$ have equal supports and the reduction of $g$ is nonzero. By the coefficient convolution, $|I|\le rt$ and $|J|\le st$. The zero-lag energies of the two constant factors in the display are at least $r+s$ and $2t$. Consequently
$$
 2(|I|+|J|)\le 2(r+s)t\le (gg^\dagger+hh^\dagger)(UU^\dagger+VV^\dagger)
 =2(|I|+|J|).
$$
Equality forces $|I|=rt$, $|J|=st$ and hence $t=1$. The zero-lag energy of $U,V$ is then two, so they are unit monomials, in fact constants because their constant coefficients are units. Thus after separate reversals if needed, there are two signed complementary polynomials with supports $I$ and the full interval $[0,N-2]$.

## The mirror constraint in the fixed class

In the original fixed class, $I$ selects one position from each mirror pair in $[0,N-1]$. Its diameter is $N-2$ by the preceding argument. By reversing it if necessary take its endpoints to be $0,N-2$. In $\mathbb F_2[y]$ let $v$ be its indicator, $v^*$ the reversal in width $N-1$, and $J_k=1+\cdots+y^{k-1}$. The mirror rule and the signed norm reduced modulo two give
$$
 v+yv^*=J_N,\qquad vv^*=J_{N-1}^2+\epsilon y^{N-2},
 \qquad \epsilon=(N/2+1)\bmod2 .
$$
Indeed the norm target is $|I|+|J|=3N/2-1$. Multiplying the mirror equation by $v$ and using $y^N\equiv1\pmod{J_N}$ gives
$$
                    v^2\equiv (1+\epsilon)y^{N-1}\pmod{J_N}.
$$
If the right side is $y^{N-1}$, this is impossible for even $N>2$. Indeed $J_N=(1+y)J_{N/2}^2$ and $J_{N/2}$ is nonconstant with constant coefficient one. Differentiating $v^2+y^{N-1}$ shows that its derivative $y^{N-2}$ cannot be divisible by $J_{N/2}$, as it must be if the polynomial is divisible by $J_{N/2}^2$.

In the other case $M=N/2$ is even and $J_N\mid v^2$. Hence $(1+y)J_M=1+y^M$ divides $v$: first $J_M\mid v$, then $1+y$ divides $v/J_M$ by squaring. Put $v=(1+y^M)u$. The degree of $u$ is $M-2$. Cancelling the common factors in the two displayed identities gives
$$
 u+yu^*=J_M,\qquad uu^*=J_{M-1}^2,
$$
where the second equality uses $J_{N-1}+y^{M-1}=(1+y^M)J_{M-1}$. This time $u^2\equiv y^{M-1}\pmod{J_M}$, which by the same derivative argument requires $M=2$. We conclude $N=2$ or 4, giving $n=4$ or 10.

At length four the rows `+++-`, `+-++` have agreement positions $0,2$. At length ten the [centered alternating example](near-alternating.md) has agreement positions $0,2,5,6,8$. Both omit residue one. Their positive-lag autocorrelations cancel. The theorem does not decide the full length conjecture.

Earlier work gives the length-ten example by interleaving two ternary sequences in different residues modulo three. Jedwab and Parker describe the polynomials and attribute the construction to Eliahou, Kervaire and Saffari. [Jedwab and Parker, pp. 6–7](https://www.sfu.ca/~jed/Papers/Jedwab%20Parker.%20Golay%20Barker.%202009.pdf) · [Eliahou, Kervaire and Saffari](https://doi.org/10.1016/0196-8858(91)90014-A).

An alternative to formal differentiation uses the cyclic coefficients modulo $1+y^{2m}$. A square has zero coefficients at every odd index because exponents double and reduction wraps by an even integer. The two possible representatives of $y^{2m-1}$ modulo $J_{2m}$ in the cyclic ring are the last monomial and its bitwise complement, since $yJ_{2m}=J_{2m}$ there. Both have an odd-index coefficient when $m>1$. Likewise a zero cyclic square implies that the two halves of its input agree: its coefficient at $2i$ is $v_i+v_{i+m}$. [ResidueThree.lean](lean/ResidueThree.lean) verifies these two cyclic-square facts by convolution over the two-element field. The extraction of the smaller mask from the original rows and the factorization over the rationals remain in the written proof.
