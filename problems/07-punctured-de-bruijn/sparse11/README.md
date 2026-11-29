# Degree 11 and linear complexity at most 66

For period $2047$, every punctured de Bruijn sequence with ideal periodic autocorrelation and binary linear complexity at most $66$ is an m-sequence. The search found eight normalized nonlinear ideal supports in this range. None passed the window test under any unit decimation. Here linear complexity means the degree of the shortest binary linear recurrence for the whole periodic sequence.

## Reduction to trace supports

A punctured de Bruijn sequence of degree 11 has exactly 1024 ones. Its ideal autocorrelation says that each nontrivial cyclic shift differs in 1024 positions. The support of its zeros is consequently a cyclic $(2047,1023,511)$ difference set. The order of this difference set is $1023-511=512$. Hall's multiplier theorem gives a numerical multiplier of 2 because the order is a power of 2, the period is odd, and the order exceeds 511. Therefore $2D=D+a$ for some cyclic index $a$, and translating $D$ by $-a$ makes it invariant under doubling. The same translation normalizes the binary sequence. [Turyn, The Multiplier Theorem for Difference Sets](https://doi.org/10.4153/CJM-1964-039-1).

Write the translated sequence as $s_i=f(\alpha^i)$ on $\mathbb F_{2^{11}}^*$, for a primitive $\alpha$. There is a unique field polynomial $f(x)=\sum_{e=0}^{2046}c_e x^e$ representing these values, by interpolation on the $2047$ distinct points. Since $f(x^2)=f(x)$ and $f(x)^2=f(x)$, comparing coefficients modulo $x^{2047}-1$ gives $c_{2e}=c_e$ and $c_{2e}=c_e^2$ with subscripts modulo $2047$. Thus the coefficients are binary and constant on doubling cosets. Summing all the values in the field gives $c_0$, since each nonconstant monomial sums to zero. The weight is even, so $c_0=0$.

Every nonzero doubling coset has size 11, since 11 is prime and the only fixed exponent for doubling is zero. Writing $S$ for the chosen coset representatives gives $f(x)=\sum_{e\in S}\operatorname{Tr}(x^e)$. Each monomial in a nonzero coset contributes one distinct exponential $\alpha^{ei}$ to the sequence. Vandermonde independence of these exponentials forces any annihilating shift polynomial to vanish at each associated $\alpha^e$. The product of these distinct linear factors is binary because its roots are closed under squaring, so it is itself an annihilator and the linear complexity equals $11|S|$. A unit decimation multiplies exponents modulo 2047, preserving the complexity.

The support must contain a unit exponent. Otherwise each exponent is divisible by either 23 or 89, since $2047=23\cdot89$. The sequence would be a sum of terms with periods dividing 23 and terms with periods dividing 89. The binary difference from the shift by 23 would then have period dividing 89 and weight divisible by 23. This conflicts with the required weight 1024. Multiplying exponents by the inverse of a unit exponent therefore makes the support contain coset 1. Unit decimation preserves the ideal autocorrelation but can change the window property, so the search restores all unit decimations of every ideal survivor.

The normalized sequence is constant on each doubling orbit of cyclic indices. The nonzero orbits have size 11, so the weight is congruent to $s_0$ modulo 11. As $1024\equiv1\pmod{11}$, it follows that $s_0=1$. Each selected trace term contributes $\operatorname{Tr}(1)=1$, so $|S|$ is odd. Six cosets are therefore impossible. The search through five cosets covers linear complexity up to 66.

## Exact search

The program constructs $\mathbb F_{2^{11}}$ with modulus $x^{11}+x^2+1$. It verifies at runtime that the powers of $x$ visit all nonzero residues and return to $1$ after 2047 steps. Among the 186 nonzero cosets, it enumerates the supports of size at most five containing coset 1. This gives $\binom{185}{j-1}$ subsets of size $j$. It packs each trace term into 32 machine words and adds terms by XOR. For weight-1024 candidates, each shift is checked by exact XOR and popcount through lag 1023. Every other nonzero lag is the negative of a checked lag and has the same autocorrelation.

The program checks all 1936 unit decimations of each ideal survivor for zero and duplicate length-11 windows. On a window pass it reads candidate linear feedback on the 11 unit states and checks it on all 2047 nonzero states. The one-term trace provides a positive control. The five-term WG trace from Gong and Youssef provides an ideal sequence whose decimation by 1 fails the window test. [Gong and Youssef, equation (2) and Proposition 1](https://users.encs.concordia.ca/~youssef/Publications/Papers/Cryptographic%20properties%20of%20the%20Welch-Gong%20transformation%20sequence%20generators.pdf).

| Cosets in support | Subsets | Weight 1024 | Ideal | Unit decimations tested | Punctured | Linear feedback |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 | 1936 | 1936 | 1936 |
| 2 | 185 | 0 | 0 | 0 | 0 | 0 |
| 3 | 17,020 | 6266 | 3 | 5808 | 0 | 0 |
| 4 | 1,038,220 | 0 | 0 | 0 | 0 | 0 |
| 5 | 47,239,010 | 11,238,045 | 5 | 9680 | 0 | 0 |

```sh
c++ -std=c++20 -O3 -Wall -Wextra -pedantic search.cpp -o /tmp/punctured-sparse11
/tmp/punctured-sparse11 5 > search-results.txt
```

The ideal supports of sizes 1, 3, and 5 each form one unit-decimation class. An independent Python implementation using arbitrary-precision integers verified the autocorrelation of all nine survivors and reproduced the exhaustive search through three cosets. The remaining degree-11 search begins at seven trace cosets, with linear complexity 77.
