# Reciprocal factors at every length divisible by four

For $4\mid n$, the entire selector parity test reduces to factorizations of $J_n=1+z+\cdots+z^{n-1}$ over $\mathbb F_2$. For each unordered reciprocal factorization there are at most $2^{\lfloor(n-1)/4\rfloor}$ short strings to try. For each such string the other unknowns satisfy only linear equations. Emitting all their solutions can take additional time. Signs on the resulting partitions must still satisfy the integer autocorrelations.

## From a partition to factors

Write $U,V$ for the two disjoint parts of the agreement selector $S$ in [the signed-row reduction](paper.pdf). The four supports $U,V,U^*,V^*$ partition the full index interval; these stars use width $n$. Work over $\mathbb F_2$ throughout. The reduced norm equation is $UU^\dagger=VV^\dagger$ because $n/2$ is even. Neither part is empty. Normalize $S$ to contain zero and order the two parts so $U$ contains zero. Write $V=z^s V_0$ with $s>0$ and $V_0(0)=1$. The outer lags of the norm equality force $U,V_0$ to have the same degree. Remove their monic gcd $g$ and write $U=ga$, $V_0=gb$. The coprime polynomials $a,b$ have equal degrees and unit endpoints. They satisfy $aa^*=bb^*$ with the common unpadded reversal, so $a\mid b^*$ and $a=b^*$.

Now pad $a$ with $s$ trailing zeros, and pad $g$ with $n-1-\deg S>0$ trailing zeros. From here on, every reversal retains the selected padded width. The four disjoint supports become
$$
                ga,\quad ga^*,\quad g^*a,\quad g^*a^* .
$$
Consequently $J_n=PQ$ with $P=a+a^*$ and $Q=g+g^*$. These are reciprocal polynomial factors with even weight and unit endpoints. Each padded input has constant coefficient one and highest coefficient zero.

## From factors to all parity partitions

Conversely, take any such factorization with $d=\deg P$, $e=\deg Q$. For fixed $a$ in width $d+1$ satisfying $a+a^*=P$, let $T=a^*Q$. Since $T+T^*=J_n$, this is a mirror selector. Find $g$ of width $e+1$ satisfying $g(0)=1$, $g+g^*=Q$ and
$$
 (ga)_i=0\text{ if }T_i=1,\qquad
 (ga^*)_i=0\text{ if }T_i=0 .
$$
These are binary linear equations. They are necessary because $ga$ and $ga^*$ must be on opposite sides of $T$. They are sufficient: reversing gives $g^*a^*$ supported on $T$ and $g^*a$ on its complement. The two terms on $T$ sum to $a^*(g+g^*)=T$, and the two terms on its complement sum to $a(g+g^*)=T^*$. Thus exactly one term is one at each position. The first two terms have equal Laurent norms, as required. These products are binary polynomial products; no assumption about uniqueness of representations as ordinary index sums is made.

The normalized selector pair is $S=gP$, $T'=aQ$ (complement $T$ to set its constant bit). Interchanging $a,g$ transposes the four products and exchanges $S,T'$. It therefore suffices to put the shorter factor first, restoring both orders and removing duplicates. Its degree is at most $\lfloor(n-1)/2\rfloor$, and fixing the constant bit leaves $\lfloor d/2\rfloor$ free bits in $a$. This proves the assignment bound.

[The reference implementation](even_factors.py) factors the squarefree odd part by Berlekamp's method, enumerates reciprocal factor pairs and solves the linear systems for the longer factor. Direct comparison of every ordered normalized selector pair at lengths 4, 8, 12, 16 and 20 gives 2, 6, 26, 52 and 126 parity pairs respectively. At length 136 there are 243 factor pairs and 240,976,298,421 short assignments before further filtering; this is a count of the search space.

~~~sh
python3 even_factors.py 16 --direct-check
python3 even_factors.py 136 --estimate
~~~

The two signed subpartitions come from the classical penultimate and antepenultimate reductions of Eliahou, Kervaire and Saffari. The reciprocal step uses polynomial gcds over the binary field. This note supplies the assignment bound and executable enumeration without claiming priority for the algebraic factorization. [Eliahou, Kervaire and Saffari](https://doi.org/10.1016/0196-8858(91)90014-A) · [Jedwab and Parker](https://www.sfu.ca/~jed/Papers/Jedwab%20Parker.%20Golay%20Barker.%202009.pdf).

At lengths $8k$ with $k$ odd, a selector of period eight gives [descent to half the length](period-eight.md). This excludes that class at length 136.

## A bounded result at length 136

At length 136 both factors in any candidate must have degree **at least 25**. To check this, the [bounded search](short_factors_136.py) visits each reciprocal factorization with shorter degree at most 24. For every short assignment it forms the normalized agreement mask $aQ$. A regular mask would descend to length 68; a period-eight mask does so by the preceding result. The published classification excludes 68. For every other fixed mask the program directly solves all lag-parity equations for the partition of its support, fixing the sign-part label at index zero. This includes every partner allowed by the original factorization. The same descent tests apply to the recovered second selector. All remaining sign spaces are checked by the [modulo-eight sign test](quadratic-signs.md).

There are 36 factor choices and 16,821 short assignments in the stated range. The first selector descends in 132 cases and 7,515 have no parity partition. The other 9,174 assignments give 145,403 ordered partitions counted with possible repetitions across factorizations. In 13,743 the partner descends, 129,560 fail sign parity, and the remaining 2,100 fail the second-bit equations. No case in this range remains undecided. The subsequent [full enumeration](length136/README.md) excludes the remaining cases at 136. The complete factor method before this bounded search has 240,976,298,421 short assignments.

Run `python3 short_factors_136.py` from the problem folder to reproduce the counts.

The [primitive-factor search through degree 56](length136/README.md) strengthens this bounded result.
