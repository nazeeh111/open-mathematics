# Signed weight constraints for a right-hand interior tap at five

Normalize the four-tap filter by its endpoints and let $0<r<t<d/2$. For this shape the [first-coefficient lift](sparse-filters.md) gives
$$W=1+2h z^r-2\lambda\ell z^{d-t}+\lambda z^d,\qquad h=\pm1,\quad |\ell|\in\{1,2\},\quad\lambda^2=-1\pmod5.$$
Suppose a binary Golay pair of length $n\ge d$ satisfies $AW^*=\lambda BW$. This degree hypothesis holds for the two factor orientations obtained from a length-$n$ pair. Then
$$
t-r\le 2n/5,\quad d-r-t\le 3n/5\quad (|\ell|=1),\qquad
d-r-t\le 2n/5\quad (|\ell|=2).
$$
The argument yields an exact weight for a second pair of integer rows.

For each nonzero coefficient of $W$ take its unique lift in $\{1,-1,i,-i\}$ under $i\mapsto\lambda$. Denote the resulting Gaussian polynomial by $H=P+iQ$, with integer polynomials $P,Q$. Stars on $P,Q,H$ reverse in the common width $d+1$, without conjugating coefficients. Let
$$R=AH^*-iBH=(AP^*+BQ)+i(AQ^*-BP).$$
Each coefficient lies in the Gaussian prime ideal that sends $i$ to $\lambda$ and has norm five. Fix its generator $\pi$. For an integer polynomial $S$ write $S^\dagger=S(z^{-1})$. The two-column matrix taking $(A,B)$ to the two coordinate rows of $R$ has orthogonal columns with the same Laurent squared norm $PP^\dagger+QQ^\dagger$: the cross term is $z^{-d}(PQ-QP)=0$. Consequently the sum of the ordinary squared energies of the coefficients of $R$ is $8n$, from the constant coefficient of $2n(PP^\dagger+QQ^\dagger)$.

The local squared energies at the beginning of $R$ are determined up to one binary choice as follows. A bracket $[a,b)$ refers to coefficient indices.

| Range | Possible squared energies |
| --- | --- |
| $[0,r)$ | 0 |
| $[r,t)$ | 5 |
| $[t,d-t)$ | 0 if $|\ell|=1$, or 10 if $|\ell|=2$ |
| $[d-t,d-r)$ | 5 |
| $[d-r,d)$ | 0 or 20 |
| $[d,n)$ | 0 or 20 |

For a direct finite check of each line, let $H_k=u_k+iv_k$ with zero at every missing tap. At a delay $k$ that has entered the coefficient sum, add the coordinate pair
$$(u_{d-k}a+v_k b,\ v_{d-k}a-u_k b),\qquad (a,b)\in\{1,-1\}^2.$$
The entering delays, in order, are $0,r,t,d-t,d-r,d$. Sum over precisely the active initial segment and retain only pairs $(x,y)$ with $x+\lambda y=0\pmod5$. The [integer verifier](unpaired_right.py) computes the displayed norm sets for every coefficient and root choice. The suffix follows by using $(B^*,-A^*)$ in place of $(A,B)$: its residual is $iR^*$, so the energy list is reflected.

Inside $[d-r,n+r)$ the coefficients of $R/\pi$ are zero or twice a Gaussian unit. Outside it the two boundary lists contribute $20(t-r)$ to the squared energy of $R$, plus $20(d-2t)$ when $|\ell|=2$. Hence the number of doubled Gaussian units is exactly
$$2n/5-(t-r)\quad(|\ell|=1),\qquad
2n/5-(d-r-t)\quad(|\ell|=2).$$
Nonnegativity and the available length $n-d+2r$ give the inequalities above.

## Reciprocal common factors

Let $\overline f=f(z^{-1})$ over the field of five. Write $W=L+z^dM$ with $L=1+2hz^r$ and $M=\lambda(1-2\ell z^{-t})$. Then $W^*=\overline M+z^d\overline L$, and
$$ W\overline L - M W^*=L\overline L-M\overline M
 =1+4\ell^2+2h(z^r+z^{-r})-2\ell(z^t+z^{-t}).$$
Thus the common divisor of $W,W^*$ has degree at most $2t$ for every $d$, after clearing the negative exponents. When $|\ell|=1$, the right side is a Laurent monomial times a scalar times
$$(z^{t-r}-h\ell)(z^{t+r}-h\ell).$$
Every shared irreducible factor, with its multiplicity, is therefore constrained by these two explicit binomials independently of $d$. The verifier checks this divisibility on 1,744 coprime-spacing control cases. These weight and degree restrictions leave the general right-tap existence question open.

For an independent bounded exclusion, the flag below tests all 3,488 right-tap coefficient, root and spacing choices with compressed degree at most 20. None admits a nonempty binary word. The program cancels the reciprocal common divisor, including its possible change of root sign (negating one word interchanges roots), then explores every reachable state of the exact coefficient automaton and checks terminal zero padding. It places no bound on word length. Splitting an arbitrary dilation into residue classes preserves this obstruction.

~~~sh
python3 unpaired_right.py --through-20
~~~

## Bounds from correlations of the six delayed sites

There is a stronger gap bound at either root, for both signs of $h$ and both signs of $\ell$:
$$
 n\ \ge\ \begin{cases}10(d-2t),&|\ell|=2,\\
 (5/2)(d-2t),&|\ell|=1.\end{cases}
$$
The dual certificates use only the six letters entering one coefficient equation, the translation invariance of sums of products of zero-padded letters, and vanishing aperiodic Golay correlations. Additional coincidences among differences at special spacing ratios preserve all the identities used in the certificates.

Index the delays $D_a=(0,r,t,d-t,d-r,d)$ by $a=0,\ldots,5$. At output index $j$ put $S_a=(A_{j-D_a},B_{j-D_a})$, with zeros outside the input interval. Partition the output into eleven consecutive phases. Phases 1 through 6 have their first one through six sites active. Phases 7 through 11 have their last five through one sites active. The central phase may have length zero. The phase lengths are the five initial lengths $r,t-r,d-2t,t-r,r$, followed by $n-d$ and the reflected five lengths. At every output index the six-site tuple obeys the modular equation, which can be checked directly on the sign letters and padded zeros.

The following features of the padded tuple all have sum zero over the output interval:

* the dot product of $S_a,S_b$ for any distinct $a,b$, by complementarity at their positive lag;
* the product of one coordinate from each of $S_a,S_b$ minus the corresponding product at another pair with the same oriented delay difference, by translation;
* the product of the two coordinates of $S_a$ minus that product at $S_0$;
* the difference between the indicators of two mirrored phases, and the difference between the indicators of phases 2 and 4.

The indicator $N$ of phases 1 through 6 has sum $n$. The indicator $L$ of phases 3 and 9 has sum $2(d-2t)$. For each coefficient choice the [integer table](certificates/right-tap-weights.json) supplies a positive denominator $K$ and integer weights for the zero-sum features and $N$. Their linear combination is at most $-KL$ on each possible tuple. The coefficient of $N$ is $-K/5$ when $|\ell|=2$, or $-4K/5$ when $|\ell|=1$. Summing the pointwise inequality proves the two claimed bounds. The [verifier](unpaired_moments.py) checks all 22,592 local inequalities using integer arithmetic. Equal lag differences in the certificate are checked in the three formal coordinates of $r,t,d$; the proof covers all allowed spacings at once.

~~~sh
python3 unpaired_moments.py
~~~
