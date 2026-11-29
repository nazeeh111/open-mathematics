# When a quaternary Golay pair survives binary Gray interleaving

**Theorem.** Let two length-$m$ sequences with entries in $\{1,-1,i,-i\}$ form an aperiodic complementary pair. Replace each entry $q$ of each row, in order, by the two binary entries

$$
(\Re q+\Im q,\ \Re q-\Im q).
$$

If the two resulting length-$2m$ binary rows are complementary, one can construct a binary complementary pair of length $m$. Conversely, a binary pair of length $m$ yields a quaternary pair for which this interleaving succeeds. In particular, the interleaving fails for every odd $m>1$. If it succeeds at a length $2m$ outside the known length family, its input already yields a binary pair at the smaller outside length $m$.

Here the same ordered replacement is applied to both rows. The conclusion concerns this specific conversion, including any inputs that already satisfy the quaternary Golay condition. Choosing a different ordering in just one row changes the hypotheses of the argument.

## Proof of descent

Represent sequences by their coefficient polynomials in ascending order. For real coefficients write $L^\dagger(z)=L(z^{-1})$. For complex coefficients the autocorrelation uses conjugation as well as inversion. A full-width reversal of a real row of length $k$ is $L^*(z)=z^{k-1}L^\dagger(z)$.

Let $A,B$ be the two binary coordinate polynomials from the first quaternary row, and $C,D$ those from the second. The original first row is $((A+B)+i(A-B))/2$, with the corresponding formula for the second. The real and imaginary parts of the quaternary complementarity identity give

$$
AA^\dagger+BB^\dagger+CC^\dagger+DD^\dagger=4m,\qquad
H=H^\dagger,\qquad H=AB^\dagger+CD^\dagger.
$$

The proposed binary output is $A(z^2)+zB(z^2),\ C(z^2)+zD(z^2)$. Its even lags already cancel. Its odd-lag terms vanish exactly when $H(z^2)+z^2 H^\dagger(z^2)=0$. Together these two conditions on $H$ give $H=0$ in the integral domain of Laurent polynomials.

Factor $A=aU, C=aV$ in $\mathbb Z[z]$ with $U,V$ coprime over $\mathbb Q[z]$. Because the leading and constant coefficients of $A,C$ are units, the gcd can be chosen monic and all the factors have unit endpoints. $H=0$ says $U B^*+V D^*=0$, using reversal in the original length $m$. Thus $B^*=bV, D^*=-bU$ with $b\in\mathbb Z[z]$ by coprimality and monic division up to sign. In particular $a,b$ have equal degrees, as do $U,V$. The energy now factors as

$$
(aa^\dagger+bb^\dagger)(UU^\dagger+VV^\dagger)=4m .
$$

Over $\mathbb Q[z,z^{-1}]$ both factors are units, and their invariance under inversion makes them constants. These constants are positive integers by their zero-lag coefficients. Reducing the four full binary rows modulo 2 gives $\bar a\bar U=\bar a\bar V=\bar b\bar V=\bar b\bar U=J_m$, where $J_m=1+\cdots+z^{m-1}$ and bars denote coefficient reduction. Hence $\bar a=\bar b$ and $\bar U=\bar V$. Each energy constant is even. Denote them by $2w,2v$, respectively, so $wv=m$.

Let $R,S$ be the supports of $\bar a,\bar U$, of sizes $r,s$. Every index from $0$ through $m-1$ has an odd number of representations as a sum from $R+S$, since $\bar a\bar U=J_m$. All sums lie inside that interval by the degree of $aU$. Thus $rs\ge m$. On the other hand each of $a,b$ has at least $r$ odd coefficients, and each of $U,V$ at least $s$. Their sums of squared coefficients imply $w\ge r, v\ge s$. Since $wv=m$, equality holds everywhere. Each factor is consequently signed on its indicated support and zero elsewhere, and every index has exactly one representation.

The ordinary integer indicator polynomials of $R,S$ therefore multiply to $J_m$. Both are monic with constant coefficient 1. As $J_m=\prod_{d\mid m,\ d>1}\Phi_d(z)$, every one of its monic integer factors is reciprocal. In particular reversing $U,V$ in width $1+\deg U$ preserves their common support $S$.

Set $P=(a+b)/2, Q=(a-b)/2$. They partition $R$ into two disjoint signed supports. Form the real rows

$$
E=PU+QV,\qquad F=QU^*-PV^*,
$$

where both stars now use width $1+\deg U$. Unique representation by $R+S$ supplies exactly one sign at every index $0,\ldots,m-1$ of each output. On expanding the norms, the mixed terms cancel and the two-row norm is $(PP^\dagger+QQ^\dagger)(UU^\dagger+VV^\dagger)=w(2v)=2m$. This constructs the claimed binary pair.

## Binary array formulation

**Corollary.** A binary aperiodic complementary pair of rectangular arrays of size $2 \times m$ exists if and only if a binary complementary sequence pair of length $m$ exists.

Write the two array polynomials as $A(z)+yB(z)$ and $C(z)+yD(z)$, with $y$ marking the two rows. Vanishing of their combined aperiodic correlations at every nonzero two-dimensional displacement is exactly the pair of conditions $H=0$ and $AA^\dagger+BB^\dagger+CC^\dagger+DD^\dagger=4m$. The descent above applies from this point without introducing complex phases. For the reverse implication, a binary pair $X,Y$ gives the two arrays with successive rows $(X,Y)$ and $(X,-Y)$. Their cross-row correlations cancel and their axis-zero sum is twice the complementary norm of $X,Y$.

For comparison, Jedwab and Parker's Corollary 12 projects an arbitrary binary array pair to a sequence pair of length equal to the **product** of its dimensions. Their Proposition 13 classifies binary arrays of volume below 100, including the $2 \times m$ case in that range. Kalashnikov's Theorem 2.3.2 states a broader converse for individual dimensions in an expository account. Du and Jiang describe the known construction pattern in terms of Golay dimensions. The proof here establishes the $2 \times m$ equivalence directly for arbitrary $m$. [Jedwab and Parker](https://www.sfu.ca/~jed/Papers/Jedwab%20Parker.%20Golay%20Complementary%20Arrays.%202007.pdf), [Kalashnikov](https://journals.library.ualberta.ca/eureka/index.php/eureka/article/download/22829/17013/0), [Du and Jiang](https://arxiv.org/abs/2204.09372).

## Converse and two controls

From a binary Golay pair $U,V$ of length $m$, take $A=U, C=V, B=V^*, D=-U^*$ with width $m$ stars. The energy above is $4m$, and $H=z^{1-m}(UV-VU)=0$. Inverting the coordinate map gives quaternary entries because both coordinates are signs. The quaternary norm and the binary interleaved norm now have the required constant values.

- At $m=2$, quaternary rows $(i,1),(i,-1)$ produce binary rows $(1,-1,1,1),(1,-1,-1,-1)$. Their positive-lag autocorrelations are $(-1,0,1)$ and $(1,0,-1)$.
- At $m=3$, quaternary rows $(1,1,-1),(1,i,1)$ have combined positive-lag autocorrelations $(0,0)$. After replacement the combined binary lag-one autocorrelation is $4$.

The classical binary mirror condition excludes odd length above one. Thus the descent excludes the entire odd input class even though quaternary complementary pairs exist at several odd lengths. For the binary mirror theorem see [Borwein and Ferguson, Proposition 2.1](https://www.norbertwiener.umd.edu/crowds/documents/borwein_ferguson.pdf). For the quaternary definition, data and exhaustive classification through length 28 see [Bright, Kotsireas, Heinle and Ganesh](https://arxiv.org/abs/1907.11981). The descent proved here uses the ordinary aperiodic correlation identities. No novelty claim is made.
