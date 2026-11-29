# Switching signs on subfield lines

Let $K=\mathbb F_{q^k}$ and $F=\mathbb F_q$, with $q=2^m\ge4$ and $k\ge2$. Write $T=\operatorname{Tr}_{K/F}$ and $t=\operatorname{Tr}_{F/\mathbb F_2}$. Take a primitive $\beta\in K$ and a unit $r$ modulo $q-1$. Start with the [Gordon–Mills–Welch sequence](../families/) $s_i=t(T(\beta^i)^r)$, including the m-sequence when $r=1$. A switch toggles every bit on each selected multiplicative coset $F^*x$. Let $S$ be the set of switched projective points in $P=K^*/F^*$. This operation preserves the required weight and ideal autocorrelation only for the empty switch when $k=2$. The argument gives an exact test at every $k$.

## Exact switch test

Write $H_a=\{Fx\in P:T(ax)=0\}$ for $a\ne0$. On the punctured $F$-line for $Fx$, the original sum of the signs of the bits is $q\mathbf 1_{H_1}(Fx)-1$. Indeed the sum over $c\in F^*$ is that of the additive character $(-1)^{t(c^r T(x)^r)}$, and $c\mapsto c^r$ permutes $F^*$. The switch changes the full sign sum by $-2(q|S\cap H_1|-|S|)$. The original has the required weight, so weight is preserved exactly when

$$
|S|=q|S\cap H_1|.
$$

For lag $z=\beta^j\ne1$, the original sign product on the same line is the additive character of $c^r(T(x)^r+T(zx)^r)$. The coefficient vanishes exactly when $T((1+z)x)=0$, because the $r$th power is injective on $F$. Thus the original sign product sums to $q\mathbf 1_{H_{1+z}}(Fx)-1$ there. The switch negates exactly the contributions from the symmetric difference $M_z=S\triangle z^{-1}S$. The original correlation is $-1$, so it remains $-1$ exactly when

$$
|M_z|=q|M_z\cap H_{1+z}|.
$$

Both conditions are independent of $r$. They suffice for ideal autocorrelation and weight together. In particular, a nonempty switch must involve at least $q$ lines.

## Quadratic extensions

For $k=2$, $P$ has $q+1$ points and $H_1$ has one point. The weight equation forces a nonempty $S$ to have $q$ points. Its complement is one point, which moves under every $z\notin F^*$. Such a shift gives $|M_z|=2$, contradicting the necessary divisibility by $q\ge4$. This excludes every nonempty switch in a quadratic extension before any window or feedback test.

## Higher relative degrees

The candidate switch can be assumed invariant under doubling in the given coordinates. To see this, let $D$ be the zero support of a switched sequence with the required weight and ideal autocorrelation. It is a cyclic difference set with parameters $(2^{mk}-1,2^{mk-1}-1,2^{mk-2}-1)$. As in the [order-eleven reduction](../sparse11/), the multiplier theorem gives $2D=D+a$. The absolute column sign sums equal $q-1$ on $H_1$ and $1$ elsewhere, since switching changes their signs. Doubling preserves $H_1$ because $T(x^2)=T(x)^2$. Consequently the translate of $H_1$ by the image of $a$ in $P$ must equal $H_1$.

A projective shift stabilizing $H_1$ is trivial. Equality of the two projective hyperplanes gives equality of the corresponding vector kernels over $F$, so their nonzero defining linear forms $T(x)$ and $T(zx)$ are proportional over $F$. By nondegeneracy of the trace pairing this forces $z\in F^*$. Therefore $a$ maps to zero in $P$. The resulting equality of the signed column sums under doubling makes $S$ invariant under doubling since the sign sums on each column before switching are doubling-invariant and nonzero.

Run `python3 check.py` from this directory and compare with [results.txt](results.txt). The checker constructs its own finite fields, computes each qualifying switch as a binary word and compares direct periodic autocorrelation with the projective formula. It checks all switches in the quadratic examples with $q=4,8$ and the necessary unions of doubling orbits in the higher-degree examples. For each switch that reaches the weight criterion, it matches the direct correlation and projected formula separately at every lag. The m-sequence with $r=1$ is sufficient for this check because the projected criterion has already been proved independent of $r$.

| $q$ | $k$ | Projective points | Switches tested | Weight-compatible switches | Ideal switches |
|---:|---:|---:|---:|---:|---:|
| 4 | 2 | 5 | 32 | 5 | 1 |
| 8 | 2 | 9 | 512 | 9 | 1 |
| 4 | 3 | 21 | 64 | 6 | 2 |
| 4 | 4 | 85 | 4096 | 141 | 1 |
| 8 | 3 | 73 | 512 | 2 | 1 |

The nonempty ideal switch at $(q,k)=(4,3)$ has mask `0x14996`, where bit $i$ selects $F\beta^i$, $0\le i<21$, and $\beta=X\bmod(X^6+X+1)$. The only other unit $r$ for $q=4$ is $2$, which gives the identical starting word by Frobenius invariance of the absolute trace. Each unit decimation of the switched word has 39, 40, or 41 distinct nonzero 6-windows out of the required 63. The switch gives the known GMW cube over the different subfield $\mathbb F_8$, decimated by 13. The checker verifies this from the two word formulas, with no rotation needed. Every primitive-generator choice is accounted for by unit decimation, which permutes the set of projective-line switches, and rotation preserves the window test.
