# Classification for the near-interval agreement set

**Theorem.** Let $p\ge2$. A binary aperiodic Golay pair of length $2p$ whose agreement set is $S=\{0,1,\ldots,p-2\}\cup\{p\}$ exists exactly for $p=2,5,13$. Thus the only lengths are **4, 10 and 26**. Reversing one row interchanges the two agreement selectors, so the same conclusion holds for the second selector.

Eliahou, Kervaire and Saffari's gap-number-one theorem already identifies 10 and 26 as the nontrivial lengths in this setting. The common support here has a single internal zero; at length four it is the regular dilation of a two-entry support. We give an independent proof for the stated index set and direct witnesses, without a priority claim. [Eliahou, Kervaire and Saffari, Theorem 4.8](https://doi.org/10.1016/0196-8858(91)90014-A) · [Jedwab and Parker, §5](https://www.sfu.ca/~jed/Papers/Jedwab%20Parker.%20Golay%20Barker.%202009.pdf)

Borwein and Ferguson identified this near-interval pattern and its partition for the length-10 and length-26 seeds. They reported computational tests on prime half-lengths congruent to one modulo four up to 500. The proof below works for arbitrary half-length. [Borwein and Ferguson, §§6, 8](https://www.norbertwiener.umd.edu/crowds/documents/borwein_ferguson.pdf)

## The sign partition has period four

Apply the signed-row reduction from [the paper](paper.pdf). The two rows $P=(X+Y)/2$ and $R=((X-Y)/2)^*$ have common support $S$ and are complementary; star reverses in width $2p$. At an occupied position let $h_i$ be zero when their signs agree and one otherwise. Negate $R$ if necessary to set $h_0=0$. For the edges $(i,i+k)$ lying in $S$, exactly those with equal $h$ can contribute to the sum of the two autocorrelations. Each contributes $\pm2$, so their number is even. In particular the sum of $h_i+h_{i+k}$ over the edges equals the number of edges modulo two.

Assume $p\ge4$, and set $m=p-2$. The single edges at lags $p,p-1$ give $h_p=1,h_1=0$. At lag one the interval $[0,m]$ gives $h_m=m\bmod2$. At lag $p-2$ there are two edges, giving $h_2=1+h_m$ modulo two. At lags $2\le k\le m+1$ the edges come from the interval $[0,m]$ and the one additional edge $(p-k,p)$. Subtracting the equations at $k$ and $k+1$ gives
$$
 h_{m-j}=1+h_j+h_{j+1}+h_{j+2}\quad(0\le j\le m-2),\qquad j=m-k.
$$
Insert this expression for the reflected terms at $j,j+1,j+2$ into its reflected version at $m-j-2$. The result is $h_{j+4}=h_j$ for $0\le j\le m-4$.

For $p\equiv0\pmod4$, $h_m=h_2$ contradicts $h_2=1+h_m$. For $p\equiv3\pmod4$, $h_m=h_1=0$ contradicts $h_m=1$; at $p=3$ the single-edge equations likewise give $h_0=h_1$ while the edge at lag one gives $h_0\ne h_1$. If $p=4q+1$, the repeating low block is $0001$ since $h_m=h_3=1$ (at $p=5$ use $m=3$ directly). If $p=4q+2\ge6$, it is $0011$: use the displayed equation at $j=2$, where $h_{m-2}=h_2=1$, $h_4=h_0=0$.

The disjoint signed rows $(P+R)/2$ and $(P-R)/2$ occupy the zero and one positions of $h$ respectively. The sum of their polynomial norms is $p$, where the norm of $F$ means $FF^\dagger$ with $F^\dagger(z)=F(z^{-1})$.

## Half-length congruent to two modulo four

For $p=4q+2$, $q\ge1$, the rows have the form $A(y)+zB(y)$ and $z^2(C(y)+zD(y))$ with $y=z^4$. The binary polynomials $A,C$ have length $q+1$, and $B,D$ have length $q$. The powers congruent to one modulo four give $BA^\dagger+DC^\dagger=0$. Factor $A=gU,C=gV$ with relatively prime $U,V$ over the rationals. They have the same degree and nonzero endpoints. Reversing $B,D$ in their common width gives $B^*U+D^*V=0$, hence $B^*=hV,D^*=-hU$ for a polynomial $h$. In particular $\deg g=1+\deg h$. Both have nonzero constant coefficients.

The residue-zero norm factors as $(gg^\dagger+hh^\dagger)(UU^\dagger+VV^\dagger)=p$. A product equal to a nonzero constant in the Laurent polynomial ring has monomial factors, and invariance under inversion forces each factor to be constant. But the coefficient at lag $\deg g>0$ in the first factor is the nonzero endpoint product of $g$. This excludes the case.

## Half-length congruent to one modulo four

For $p=4q+1$ the rows, in the opposite order, are
$$
 z^3D(y)+z^{4q+1},\qquad A(y)+zB(y)+z^2 C(y).
$$
The sign at the singleton was normalized to $+1$ by negating its row. All four polynomials are binary of length $q$. In the remaining proof star denotes reversal in width $q$, and $J=1+y+\cdots+y^{q-1}$. The residue classes one, zero and two of the norm identity give, respectively,
$$
 BA^*+CB^*=0,\qquad AA^*+BB^*+CC^*+DD^*=4q y^{q-1},\qquad
 A C^*+y C A^*=-(D+y^qD^*).
$$

Write $A=J-2a$, and similarly for the other three polynomials. Reducing the first identity modulo four, cancelling $2J$, and working over $\mathbb F_2$ gives $c=J+a^*+b+b^*$. The second identity in the same manner gives $d+d^*=b+b^*$. The left side of the third is consequently congruent modulo four to
$$
 -(1+y)J^2-2(1+y)J(b+b^*).
$$
For $0\le i<q$, the coefficient of $(1+y)J^2$ is $2i+1$, and $(1+y)J\equiv1+y^q\pmod2$. The third identity thus forces $D_i=(-1)^i B_i B_{q-1-i}$. In particular $D_iD_{q-1-i}=(-1)^{q-1}$. By the bit relation $d+d^*=b+b^*$, also $B_iB_{q-1-i}=(-1)^{q-1}$. Therefore $D$ alternates and $|D(-1)|=q$. At $y=-1$ the residue-zero norm gives $q^2\le4q$, hence $q\le4$.

If $q$ is even, $B$ is antisymmetric and $D$ alternates, so $B(1)=D(1)=0$. The third identity at one gives $A(1)C(1)=0$. From the first identity, taking norms and cancelling $BB^\dagger$ gives $AA^\dagger=CC^\dagger$, so both sums vanish. This contradicts the residue-zero norm at one. Thus $q$ is 1 or 3.

## Witnesses and exact check

The following binary rows use signs in increasing index order. The verifier checks the agreement set and every positive lag directly.

- 4: `+++-` and `+-++`.
- 10: `--++-+-+--` and `--+++++-++`.
- 26: `---++---+-++-+-+-++--+----` and `---++---+-+++++-+--++-++++`.

[Reproduce the witness checks](near_interval.py).

For a swap at any odd distance $d$, the [period bound for the sign partition](single-swap.md) applies to the unchanged prefix.

[NearInterval.lean](lean/NearInterval.lean) proves the period-four partition directly from the binary and aperiodic-complementarity predicates on the specified agreement set. It also verifies the $p=3$ exclusion, the odd-case conclusion from the displayed scalar identities and coefficient congruence, and all three binary witnesses. Extracting the residue-class polynomial identities and the unequal-degree factorization in the even case remain parts of the written proof. After building FromGolay as in the problem README, run `LEAN_PATH=. lean -DwarningAsError=true NearInterval.lean` from the Lean directory.
