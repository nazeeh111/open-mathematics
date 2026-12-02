# A contiguous gap of three is impossible at every length

**Theorem.** No binary aperiodic Golay pair can have normalized agreement set $S=[0,m-3)\cup[m,m+3)$ at length $2m$, $m>3$. The conclusion also holds for the reversed-agreement selector by reversing one row. The agreement set has exactly two occupied intervals and three consecutive internal holes.

For even $m$, the [even-half partner classification](two-intervals.md) requires either even $\gcd(3,m)$, which is impossible, or $3\mid m$ in the exceptional case. The latter is excluded by the prime-divisor theorem for binary Golay lengths. For odd $m$ the parity classification forces $m=12k+1$ with $k\ge1$. We prove the result for every such $k$. [Eliahou, Kervaire and Saffari](https://doi.org/10.1016/0097-3165(90)90046-Y)

Let $M,N$ denote the canonical disjoint signed-row supports and let $e_i$ be their sign bits. For each lag $h>0$ impose the sign-parity equation from the [six-case proof](two-interval-rigidity.md). Difference the equations at $h$ and $h+12$, padding the missing equations by zero. This transformation is invertible by descending induction in $h$.

Put $J=4k+1$. For a lag $h=3a+t$ with $0\le t<3$, use level $q=\min(a,J-a)$. A physical site $i=3j+b$ likewise has level $q'=\min(j,J-j)$ and channel $3[j>2k]+b$. Every level in the interior has six occupied channels. In the difference equation the variable side only involves $|q'-q|\le8$. To see this, for a color $C$ define $\Gamma(i)=C_i-C_{i+12}$. This integer difference is supported in blocks $[-4,-1]$ and $[J-6,J]$, because the pattern repeats every four blocks except for the terminal exceptions and padding. A variable at a site $i$ in this color has coefficient
$$ \Gamma(i+h)-\Gamma(i-h-12)\pmod2. $$
The block index of $i+h$ is $j+a$ with a carry of zero or one. That of $i-h-12$ is $j-a-4$ with a carry of zero or minus one. The indicated ranges of $\Gamma$ therefore force $j$ within eight of $a$ or $J-a$, or both indices within eight of opposite endpoints. Each case gives the asserted folded band.

At $16\le q\le2k-16$ the difference equations, written at relative offsets $q'-q$, depend only on $q\bmod4$. For clarity the variable labels may be on either side of the fold: then each $j\pm a$ is a signed copy of $q'-q$ or $2q+(q'-q)$, plus a multiple of $J$. The terms $2q+(q'-q)$ and $J-2q-(q'-q)$ are at least 24. They cannot meet an endpoint band, leaving only the relative offset, channel, and block phases modulo four. For the affine constant use
$$ |E_h|-|E_{h+12}|=\sum_{C=M,N}\sum_i \Gamma(i)C_{i-h}. $$
The lower-end summands vanish since $h>0$ is an interior block lag and the lower support of $\Gamma$ is negative. At the other end the neighbor is in an ordinary full block, with phase determined by the offset, $J\equiv1\pmod4$ and $q\bmod4$. This also verifies periodicity of the constant after division by two. Both lag blocks at a level, $q$ and $J-q$, and all three lag residues are included.

## The large-$k$ obstruction

In a window of 80 levels take all difference equations centered at $8,\ldots,71$, using the four interior templates. The verifier expresses every one of the 480 sign bits as an affine function of independent free bits. At residues $12,13,14,15$ of this window there are 24 site channels. In exactly 14, the complete affine form equals that of the same channel 48 levels later. This verifies equality for every local solution. The sites have the same color because 48 is divisible by four, and their physical lag is $3\cdot48=144$ on either side of the fold.

Translate the window by each multiple of four $s$ with $8\le s\le2k-88$. Its center equations stay in the true interior and their templates are unchanged. Distinct translates use disjoint starting groups of four levels. Thus every signing has at least $14(2k-95)/4$ positive products at lag 144. There are at most $m=12k+1$ products there in total. For $k\ge334$ the lower bound exceeds $m/2$, so cancellation is impossible.

## The 333 remaining half-lengths

For $1\le k<334$ the verifier constructs the entire original lag system in physical indices, differences it at distance twelve, and eliminates the sign variables exactly. In 277 cases the sign-parity system is inconsistent. In the other 56, write each sign bit as an affine form $b_i+v_i\cdot s$ of the free binary vector $s$. At a fixed lag the signed sum is
$$ w_0+\sum_{v\ne0}w_v(-1)^{v\cdot s}, $$
where each edge $(i,j)$ adds $(-1)^{b_i+b_j}$ to the coefficient with label $v_i+v_j$. For each of the 56 cases a lag with $|w_0|>\sum_{v\ne0}|w_v|$ is found. This integer inequality excludes every sign assignment, including the cases with many free bits. The table in the receipt records the free dimensions and those lags.

Run `python3 two_interval_three.py` to regenerate the [exact receipt](certificates/two-interval-three.json), including the 14 window positions, affine dimensions and rejecting lags. The proof and executable checks are external to Lean. [Verifier](two_interval_three.py)
