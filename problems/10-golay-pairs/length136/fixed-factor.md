# Exact reciprocal-factor enumeration at length 136

This computation enumerates agreement selectors of binary aperiodic complementary pairs. A valid pair need only occur in one of its normalized orientations. The final sign test uses integer aperiodic autocorrelation constraints. The exact source and the binary used for the enumeration are identified in the run manifest.

## Coverage

Use ordinary polynomials over the binary field and let $J=1+z+\cdots+z^{135}$. The selectors $S,T$ record agreement with the second row and its reversal, respectively. The selector reduction gives $ST=J(S\cap T)$ and $S+S^*=T+T^*=J$, with reversal in width 136. Negating one row complements both selectors. Alternating both rows complements only $T$, since opposite ends of an even-length array have opposite index parity. These operations normalize both constant bits to one. Reversing the second row then interchanges the selectors. See the [two-selector proof](../paper.pdf).

Choose $T$ with greater degree of $\gcd(T,J)$, breaking ties by numerical order. Since $J\mid ST$, the two gcd degrees sum to at least 135. Put $Q=\gcd(T,J)$, $P=J/Q$, $T=aQ$. Thus $d=\deg P\le67$, $e=\deg Q=135-d$ and $\gcd(a,P)=1$. Both factors are reciprocal because all irreducible factors of $J$ are reciprocal. We have $a+a^*=P$ in width $d+1$, with $a_0=1$. There are $2^{\lfloor d/2\rfloor}$ such inputs, including inputs subsequently found nonprimitive. Gray order enumerates their free lower coefficients and their reflected positions. The middle coefficient at even degree is one free bit. Each primitive input gives one distinct first selector. The parent factor $P$ is recoverable from any such selector as $J/\gcd(T,J)$.

From $ST=J(S\cap T)$ we have $aS=P(S\cap T)$. Coprimality gives $S=Pg$, $S\cap T=ag$. Thus $g+g^*=Q$ in width $e+1$, with $g_0=1$. Conversely, for any such $g$, it suffices to impose that $ag$ vanishes at the 68 positions outside $T$. In fact $ag^*=aQ+ag=T+ag$ is then also supported on $T$. Reversing these facts places $a^*g^*$ and $a^*g$ outside $T$. It follows that $S=gP=ag+a^*g$ intersects $T$ exactly in $ag$. Thus the affine system recovers exactly all normalized partners. It has at most 39 free input bits for $57\le d\le67$. No limit on the number of affine solutions is part of the enumeration. The scanner emits every ordered pair for each scanned $T$ after the regular and period-eight descents. Its stored ordered records preserve both orientations when available. The final sign replay groups them by unordered pair.

Write $J=(1+z)^7 f^8h^8$ with reciprocal degree-eight polynomials $f=\mathtt{139}_{16}$ and $h=\mathtt{1d7}_{16}$. The orders at $1+z$ for both selectors must be 3, 5, or 6. Degrees $d\le56$ were independently audited by the [lag-parity solver](audit_short.py). For $57\le d\le67$, enumerating all allowed divisors gives degrees 57, 58, 60, 65, 66. The only omissions at these degrees are $P=\mathtt{33333333333333333}_{16}$ and $P=\mathtt{55555555555555555}_{16}$. Both have first-selector gcd exponents $(4,4)$ at $f,h$. If the opposite selector also has exact gcd exponents $(4,4)$, the [central-branch theorem](../eightfold.md) excludes the pair or implies a pair at length 68, excluded by the published length enumeration. Otherwise its two capped exponents must each be at least four, with one at least five, because $J\mid ST$. Its gcd degree is then at least $3+8(4+5)=75$, strictly greater than that of the omitted orientation. It is covered in degree $d\le60$. This reasoning includes saturated valuations of eight. No factor is removed for having nonlinear gcd exponents summing to more than eight. [Borwein and Ferguson, §7](https://www.norbertwiener.umd.edu/crowds/documents/borwein_ferguson.pdf)

## Implementation and replay

The program uses three 64-bit words for coefficients of width 136 and a 64-bit row for the affine system in the high-degree range. Every product has degree at most 135 in this computation. The coefficient matrix and its right side are linear in $a$ before choosing the zero positions of $T$. Cached changes in a single Gray bit therefore update all 136 potential equations by XOR. At an even $e$ the middle coefficient of $g$ occurs once. The selected rows are solved by binary Gaussian elimination with exhaustive Gray enumeration of the affine kernel. In the searched ranges no system can have 63 free variables. The quadratic identities of each emitted pair are also checked using arbitrary-precision arithmetic.

The 40 factors supply 118,111,600,640 raw inputs and 69,080,186,880 primitive inputs. They produce 3,520 non-overlapping half-open ranges of $2^{25}$ consecutive Gray indices. Each factor has its ranges visited in bit-reversed order. The receipt checker independently verifies contiguous coverage and the sum of the primitive counts per factor by inclusion–exclusion over the prime divisors of $P$. Each gzip log contains every non-descending record from its interval and a summary. Each atomic JSON receipt identifies the interval, counter totals and SHA-256 of that log. An interrupted run resumes completed receipts only after checking their hashes and that the manifest and binary are unchanged.

Run from this directory. The generated files are under `.run`. The command with `--legacy` includes the older degree-through-56 logs; see [their auditor](audit_short.py).

~~~sh
mkdir -p .run
c++ -std=c++17 -O3 -Wall -Wextra -Werror fixed_factor.cpp -o .run/fixed_factor
c++ -std=c++17 -O3 -Wall -Wextra -Werror -DFIXED_SOFTWARE_PRODUCT fixed_factor.cpp -o .run/fixed_software
c++ -std=c++17 -O3 short_factors.cpp -o .run/short_factors
python3 -Bu fixed_factor_test.py --software .run/fixed_software --old .run/short_factors
python3 -Bu run_fixed.py --plan
python3 -Bu run_fixed.py --workers 6
python3 -Bu audit_fixed.py --legacy-archive ../certificates/136-degree56.log.gz
~~~

For sign replay the two disjoint signed supports are $T\setminus S$ and $T\cap S$. Interchanging $S,T$ corresponds to reversing the original second row, so one orientation suffices. The [sign checker](../signs_mod8.py) first uses lag equations modulo four and eight, and then checks surviving assignments with exact integer correlations where needed. If the direct sign solver leaves a case undecided, the auditor applies exact Walsh-character search. A reported witness must reconstruct both length-136 rows, pass all 135 nonzero lags and reproduce both agreement selectors.

The release replay uses the published degree-through-56 transcript and the compact high-degree transcript. It regenerates the allowed factor set by computing the two nonlinear valuations independently, checks each factor's complete list of half-open intervals, and recreates the canonical sign table without starting a native search.

~~~sh
python3 pack_fixed.py ../certificates/136-high.log.gz
python3 verify_archive.py ../certificates/136-degree56.log.gz ../certificates/136-high.log.gz .run/replayed-signs.tsv
~~~
